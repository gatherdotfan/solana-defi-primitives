//! Strange accounts, strange wallets, strange amounts, strange clocks and rents, and two mistakes at once.
//!
//! Every scene asks the owner's two questions: is money ever locked, and do only the right people get it?
//! Three judges look at every single loan call: the scene itself with exact balances and codes, the
//! independent answer key (`model.rs`), and `only_the_right_people` in the simplest words.
//!
//! `Net::real` checks signatures: what works there can really happen. `Net::forced` checks none and lets
//! the test write any account: what only works there cannot happen on the network, and the scene says so.
//! LOAN_PROGRAM, LOAN_TOKEN and LOAN_ATA name the program files.
use litesvm::LiteSVM;
use solana_account::Account;
use solana_instruction::{AccountMeta, Instruction as I};
use solana_keypair::Keypair;
use solana_signer::Signer;
use solana_transaction::{Message, Transaction, TransactionError};
use solo_loan_tests::model::{self, Acct, Call, Config, Data, Key, Slot, Source, World};
use solo_loan_tests::*;
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet, HashMap};

const SHAPES: [(u8, u8); 4] = [(0, 0), (0, 1), (1, 0), (1, 1)];
const REPAID: u8 = 3;
const DEFAULTED: u8 = 4;
const CANCELLED: u8 = 5;
const ENDS: [u8; 3] = [CANCELLED, REPAID, DEFAULTED];
/// The rent minimum of L, of U and of an empty wallet at the present price of 2575 per byte.
const DEPOSIT: u64 = 661_775;
const U_DEPOSIT: u64 = 754_475;
const WALLET: u64 = 329_600;
const TOKEN_2022: K = K::from_str_const("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb");
const WSOL: K = K::from_str_const("So11111111111111111111111111111111111111112");
const LOADER: K = K::from_str_const("BPFLoaderUpgradeab1e11111111111111111111111");
const STAKE: K = K::from_str_const("Stake11111111111111111111111111111111111111");
const RENT: K = K::from_str_const("SysvarRent111111111111111111111111111111111");
const CLOCK: K = K::from_str_const("SysvarC1ock11111111111111111111111111111111");
const HASHES: K = K::from_str_const("SysvarRecentB1ockHashes11111111111111111111");
const HISTORY: K = K::from_str_const("SysvarStakeHistory1111111111111111111111111");
const INCINERATOR: K = K::from_str_const("1nc1nerator11111111111111111111111111111111");
/// SIMD-0392, the present rent rule: an account below the minimum may stay there if it loses nothing.
const PRESENT_RENT_RULE: K = K::from_str_const("BY4JhHLahVzS9ynfDz4exzGPbVXhFmJvEyMWsXbDBqME");

// ---------------------------------------------------------------- the network and its judges

thread_local! {
    static ATAS: RefCell<HashMap<Key, Key>> = RefCell::default();
    static LOANS: RefCell<HashMap<(Key, u64), (Key, u8)>> = RefCell::default();
    /// Loan calls put to the answer key by this test: accepted, refused.
    static JUDGED: Cell<(u64, u64)> = Cell::default();
}
fn ata_of(k: &Key) -> Key {
    ATAS.with_borrow_mut(|m| *m.entry(*k).or_insert_with(|| at(K::new_from_array(*k)).to_bytes()))
}
fn loan_of(k: &Key, id: u64) -> (Key, u8) {
    let find = || K::find_program_address(&[b"loan", k, &id.to_le_bytes()], &PROGRAM);
    LOANS.with_borrow_mut(|m| *m.entry((*k, id)).or_insert_with(|| (find().0.to_bytes(), find().1)))
}
/// `at`, remembered.
fn a(k: K) -> K {
    K::new_from_array(ata_of(&k.to_bytes()))
}
fn config() -> Config {
    let [program, system, token, mint, treasury] = [PROGRAM, SYSTEM, TOKEN, MINT, TREASURY].map(|k| k.to_bytes());
    Config { program, system, token, mint, treasury, ata: ata_of, loan: loan_of }
}
fn num(d: &[u8], i: usize) -> u64 {
    u64::from_le_bytes(d[i..i + 8].try_into().unwrap())
}
fn key_in(d: &[u8], i: usize) -> Key {
    d[i..i + 32].try_into().unwrap()
}
/// A token account as the Token program writes it.
fn token(holder: K, amount: u64) -> Account {
    let mut data = vec![0; 165];
    data[..32].copy_from_slice(MINT.as_ref());
    data[32..64].copy_from_slice(holder.as_ref());
    data[64..72].copy_from_slice(&amount.to_le_bytes());
    data[108] = 1;
    Account { lamports: U_DEPOSIT, owner: TOKEN, data, ..Default::default() }
}
fn is_token(x: &Account) -> bool {
    x.owner == TOKEN && x.data.len() == 165 && x.data[108] != 0
}
fn wallet(lamports: u64) -> Account {
    Account { lamports, ..Default::default() }
}
fn view(x: Account) -> Acct {
    let data = if x.data.is_empty() {
        Data::Empty
    } else if is_token(&x) {
        let d = &x.data;
        Data::Token(model::Token {
            mint: key_in(d, 0),
            holder: key_in(d, 32),
            amount: num(d, 64),
            frozen: d[108] == 2,
            delegate: (d[72] == 1).then(|| (key_in(d, 76), num(d, 121))),
            close_authority: (d[129] == 1).then(|| key_in(d, 133)),
        })
    } else {
        Data::Raw(x.data)
    };
    Acct { lamports: x.lamports, owner: x.owner.to_bytes(), executable: x.executable, data }
}
fn other(why: &str) -> No {
    No::Other(why.into())
}
/// The network's refusal to leave less in `k` than an account of its size needs.
fn poor(k: K) -> No {
    No::Other(format!("rent of {k}"))
}
fn u64s(first: &[u8], x: u64) -> Vec<u8> {
    [first, &x.to_le_bytes()].concat()
}

/// The code of some valid program: the loan program itself.
fn code() -> Vec<u8> {
    let path = std::env::var("LOAN_PROGRAM").unwrap_or("../program/target/deploy/solo_loan.so".into());
    std::fs::read(path).unwrap()
}

struct Net {
    e: Env,
    /// Keys that the scene made itself.
    more: Vec<Keypair>,
    /// Whether the rent rule from before SIMD-0392 is in force.
    older: bool,
    /// Whether signatures are checked.
    real: bool,
}
fn copy_keys(v: &[Keypair]) -> Vec<Keypair> {
    v.iter().map(|k| k.insecure_clone()).collect()
}
impl Clone for Net {
    fn clone(&self) -> Self {
        Self { e: Env { vm: self.e.vm.clone(), keys: copy_keys(&self.e.keys) }, more: copy_keys(&self.more), ..*self }
    }
}
impl Net {
    fn real() -> Self {
        thread_local!(static BASE: Net = Net::of(Env::new(), true));
        BASE.with(|n| n.clone())
    }
    fn forced() -> Self {
        thread_local!(static BASE: Net = Net::of(Env::new(), false));
        BASE.with(|n| n.clone())
    }
    fn of(mut e: Env, real: bool) -> Self {
        // The treasury has some USDC, as in real life.
        e.ok(&[usdc(e.issuer(), TREASURY, 50_000_000_000)]);
        let vm = e.vm.with_transaction_history(0);
        let vm = if real { vm } else { vm.with_sigverify(false).with_blockhash_check(false) };
        Self { e: Env { vm, keys: e.keys }, more: vec![], older: false, real }
    }
    /// A new key that can sign.
    fn new_key(&mut self) -> K {
        self.more.push(Keypair::new());
        self.more.last().unwrap().pubkey()
    }
    fn set(&mut self, k: K, x: Account) {
        self.e.vm.set_account(k, x).unwrap()
    }
    fn get(&self, k: K) -> Account {
        self.e.vm.get_account(&k).unwrap_or_default()
    }
    fn now(&self) -> i64 {
        self.e.vm.get_sysvar::<solana_clock::Clock>().unix_timestamp
    }
    fn world(&self, keys: &[K]) -> World {
        let look = |k: &K| Some((k.to_bytes(), view(self.e.vm.get_account(k)?)));
        let accts = keys.iter().filter_map(look).filter(|(_, x)| x.lamports > 0).collect();
        World { now: self.now(), rent_per_byte: self.e.minimum(0) / 128, accts }
    }
    /// `k` is a program from now on, by force. `deploy` does the same with real calls.
    fn make_program(&mut self, k: K, lamports: u64) {
        self.e.vm.add_program(k, &code()).unwrap();
        let x = self.get(k);
        assert!(x.executable);
        self.set(k, Account { lamports, ..x })
    }
    /// Sends one transaction with every signature that somebody can really give. The issuer pays the
    /// network's fee. A loan call that is sent alone is also judged.
    #[track_caller]
    fn send(&mut self, list: &[I]) -> Result<(), No> {
        self.e.vm.expire_blockhash();
        let hash = self.e.vm.latest_blockhash();
        let mut tx = Transaction::new_unsigned(Message::new_with_blockhash(list, Some(&self.e.issuer()), &hash));
        let keys = tx.message.account_keys.clone();
        if self.real {
            let need = &keys[..tx.message.header.num_required_signatures as usize];
            let able: Vec<&Keypair> = self.e.keys.iter().chain(&self.more).filter(|k| need.contains(&k.pubkey())).collect();
            tx.partial_sign(&able, hash);
        }
        let before = self.world(&keys[1..]);
        let (got, logs) = match self.e.vm.send_transaction(tx) {
            Ok(_) => (Ok(()), vec![]),
            Err(x) => (Err(x.err), x.meta.logs),
        };
        let after = self.world(&keys[1..]);
        if got.is_err() {
            assert!(before == after, "a refused call changed an account")
        }
        if let ([i], true) = (list, list[0].program_id == PROGRAM && got != Err(TransactionError::SignatureFailure)) {
            if let Err(why) = judge(&before, &after, i, &got, !self.older) {
                panic!("{why}\nprogram {got:?}\n{}\ndata {:?}\n{}", logs.join("\n"), i.data, slots(i, &before))
            }
            let (yes, no) = JUDGED.get();
            JUDGED.set(if got.is_ok() { (yes + 1, no) } else { (yes, no + 1) })
        }
        got.map_err(|e| match e {
            TransactionError::InsufficientFundsForRent { account_index } => poor(keys[account_index as usize]),
            TransactionError::InstructionError(_, x) => {
                let x = format!("{x:?}");
                match x.strip_prefix("Custom(") {
                    Some(c) => No::Code(c.trim_end_matches(')').parse().unwrap()),
                    None => No::Other(x),
                }
            }
            x => No::Other(format!("{x:?}")),
        })
    }
    #[track_caller]
    fn ok(&mut self, list: &[I]) {
        let r = self.send(list);
        assert!(r.is_ok(), "refused: {r:?}")
    }
    #[track_caller]
    fn no(&mut self, why: No, list: &[I]) {
        assert_eq!(self.send(list), Err(why))
    }
}
fn slots(i: &I, w: &World) -> String {
    let show = |m: &AccountMeta| format!("{} signer {} writable {}: {:?}", m.pubkey, m.is_signer, m.is_writable, w.accts.get(&m.pubkey.to_bytes()));
    i.accounts.iter().map(show).collect::<Vec<_>>().join("\n")
}

/// The answer key and the simple rules. Err = this result has no explanation in the design.
fn judge(before: &World, after: &World, i: &I, got: &Result<(), TransactionError>, relaxed: bool) -> Result<(), String> {
    // The network itself never lets these be written.
    let locked = [SYSTEM, PROGRAM, RENT, CLOCK];
    let slot = |m: &AccountMeta| Slot { key: m.pubkey.to_bytes(), signer: m.is_signer, writable: m.is_writable && !locked.contains(&m.pubkey) };
    let call = Call { slots: i.accounts.iter().map(slot).collect(), data: i.data.clone(), by_cpi: false };
    let v = model::verdict(&config(), before, &call, relaxed);
    let accepts = v.codes.is_empty() && v.outside.is_empty();
    let Err(e) = got else {
        only_the_right_people(before, after, &call)?;
        return match accepts {
            true if v.world == *after => Ok(()),
            true => Err(format!("another result\nwanted {:?}\ngot    {:?}", v.world.accts, after.accts)),
            false => Err(format!("accepted, but the answer key refuses: {:?} {:?}", v.codes, v.outside)),
        };
    };
    let text = format!("{e:?}");
    let code: u32 = text.split_once("Custom(").map_or(0, |x| x.1.trim_end_matches(')').parse().unwrap());
    let by = |from: Source| v.outside.iter().any(|(s, _)| *s == from);
    let cannot_exist = v.outside.iter().any(|(_, why)| matches!(*why, "not enough SOL" | "more SOL than can exist"));
    let fine = match e {
        _ if text.contains("ProgramFailedToComplete") || text.contains("ComputationalBudgetExceeded") => false,
        TransactionError::InsufficientFundsForRent { .. } => by(Source::Network),
        TransactionError::InstructionError(..) if (101..=109).contains(&code) => v.codes.contains(&code) || (code == 108 && cannot_exist),
        TransactionError::InstructionError(..) => !v.outside.is_empty() || (accepts && v.unmarked),
        _ => false,
    };
    if fine { Ok(()) } else { Err(format!("refused with {text}; the answer key says codes {:?}, outside {:?}, unmarked {}", v.codes, v.outside, v.unmarked)) }
}
/// The loan of a call comes second where somebody signs, and first in payouts and refunds.
fn loan_key(call: &Call) -> Key {
    call.slots[if call.data[0] < 5 { 1 } else { 0 }].key
}
fn record(w: &World, l: &Key) -> Option<Vec<u8>> {
    match w.accts.get(l)? {
        Acct { owner, data: Data::Raw(d), .. } if *owner == PROGRAM.to_bytes() && d.len() == LEN => Some(d.clone()),
        _ => None,
    }
}
/// Whoever has less signed this call or is this loan. Whoever has more is this loan, somebody in its
/// record, or the treasury. No money appears or vanishes.
fn only_the_right_people(before: &World, after: &World, call: &Call) -> Result<(), String> {
    let l = loan_key(call);
    let u = ata_of(&l);
    let s = record(after, &l).ok_or("accepted without a loan")?;
    let coins = |w: &World, k: &Key| match w.accts.get(k) {
        Some(Acct { data: Data::Token(t), lamports, .. }) => [*lamports as i128, t.amount as i128],
        x => [x.map_or(0, |x| x.lamports as i128), 0],
    };
    let signed = |k: &Key| call.slots.iter().any(|x| x.key == *k && x.signer);
    let may_get = [key_in(&s, 47), key_in(&s, 79), TREASURY.to_bytes()];
    let mut sums = [0, 0];
    for k in call.slots.iter().map(|x| x.key).collect::<BTreeSet<_>>() {
        let (old, new) = (coins(before, &k), coins(after, &k));
        let more = [new[0] - old[0], new[1] - old[1]];
        sums = [sums[0] + more[0], sums[1] + more[1]];
        let name = K::new_from_array(k);
        if k == l || k == u {
            continue;
        }
        if more[0] < 0 && !signed(&k) {
            return Err(format!("SOL left {name}, which did not sign"));
        }
        if more[0] > 0 && !may_get.contains(&k) {
            return Err(format!("SOL went to {name}"));
        }
        if more[1] != 0 {
            let Some(Acct { data: Data::Token(t), .. }) = before.accts.get(&k) else { return Err("not a token account".into()) };
            if more[1] < 0 && !signed(&t.holder) && !t.delegate.is_some_and(|d| signed(&d.0)) {
                return Err(format!("USDC left {name} without a signature"));
            }
            if more[1] > 0 && !may_get.iter().any(|x| ata_of(x) == k && t.holder == *x) {
                return Err(format!("USDC went to {name}"));
            }
        }
    }
    if sums == [0, 0] { Ok(()) } else { Err(format!("money appeared or vanished: {sums:?}")) }
}

// ---------------------------------------------------------------- one loan with exact books

/// One loan, and what everybody must own after every step, from the sentences of the design.
struct Story {
    n: Net,
    d: Deal,
    end: u8,
    payer: K,
    stranger: K,
    /// Whose USDC account is used where the signer brings USDC, if it is not the signer's own.
    purse: Option<K>,
    want: BTreeMap<K, [i128; 2]>,
    /// Money of the parties inside, per coin; SOL of U; all other SOL of L; the most L must hold besides.
    inside: [u64; 2],
    u: u64,
    rest: u64,
    at_create: u64,
    /// Lamports that somebody had to add after a rise of the rent.
    added: u64,
}
impl Story {
    fn new(n: Net, side: u8, kind: u8, end: u8) -> Self {
        let (d, p) = (n.e.deal(side, kind), n.e.people());
        Self::of(n, d, end, p[2])
    }
    fn of(n: Net, d: Deal, end: u8, payer: K) -> Self {
        let stranger = n.e.people()[3];
        let mut s = Self { n, d, end, payer, stranger, purse: None, want: BTreeMap::new(), inside: [0; 2], u: 0, rest: 0, at_create: 0, added: 0 };
        for k in [d.maker, d.taker, payer, stranger, TREASURY] {
            s.watch(k)
        }
        s
    }
    /// From now on `k` is in the books, with what it owns now.
    fn watch(&mut self, k: K) {
        self.want.insert(k, [self.n.e.bal(k, SOL), self.n.e.bal(k, USDC)]);
    }
    fn book(&mut self, k: K, coin: u8, x: i128) {
        self.want.get_mut(&k).expect("a person outside the books")[coin as usize] += x
    }
    fn steps(&self, sol_first: bool) -> Vec<&'static str> {
        let mut v = vec!["prepare", "create"];
        v.extend(match self.end {
            CANCELLED => &["cancel"][..],
            REPAID => &["accept", "repay"],
            _ => &["accept", "claim"],
        });
        v.extend(if sol_first { ["pay SOL", "pay USDC"] } else { ["pay USDC", "pay SOL"] });
        v.push("refund");
        v
    }
    /// Who receives a coin at the end.
    fn to(&self, coin: u8) -> K {
        match (self.end, coin == self.d.kind) {
            (CANCELLED, _) => self.d.maker,
            (REPAID, true) | (DEFAULTED, false) => self.d.lender(),
            _ => self.d.borrower(),
        }
    }
    fn call(&self, name: &str) -> I {
        let d = &self.d;
        let mut i = match name {
            "prepare" => prepare(self.n.e.issuer(), d.l()),
            "create" => d.create(),
            "cancel" => d.cancel(),
            "accept" => d.accept(),
            "repay" => d.repay(self.payer),
            "claim" => d.claim(),
            "pay SOL" => d.pay(SOL, self.to(SOL)),
            "pay USDC" => d.pay(USDC, self.to(USDC)),
            "refund" => d.refund(),
            _ => panic!("{name}"),
        };
        if let (Some(k), true) = (self.purse, ["create", "accept", "repay"].contains(&name)) {
            i.accounts[3].pubkey = a(k)
        }
        i
    }
    /// Who signs a call, and the coin and amount this person brings in.
    fn brings(&self, name: &str) -> Option<(K, u8, u64)> {
        let d = &self.d;
        let stake = |side| if side == BORROWER { (1 - d.kind, d.c) } else { (d.kind, d.p + d.fee()) };
        let (k, (coin, x)) = match name {
            "create" => (d.maker, stake(d.side)),
            "accept" => (d.taker, stake(1 - d.side)),
            "repay" => (self.payer, (d.kind, d.r)),
            _ => return None,
        };
        Some((k, coin, x))
    }
    /// How the SOL of L changes in a call.
    fn sol_change(&self, name: &str) -> i128 {
        let sol_in = self.brings(name).filter(|x| x.1 == SOL).map_or(0, |x| x.2 as i128);
        let out = match name {
            "accept" if self.d.kind == SOL => (self.d.p + self.d.fee()) as i128,
            "pay SOL" => self.inside[0] as i128,
            "pay USDC" => -(self.u as i128),
            _ => 0,
        };
        sol_in - out
    }
    fn entry(&mut self, name: &str) {
        let (d, min) = (self.d, self.n.e.minimum(LEN));
        if let Some((k, coin, x)) = self.brings(name) {
            let from = if coin == USDC { self.purse.unwrap_or(k) } else { k };
            self.book(from, coin, -(x as i128));
            self.inside[coin as usize] += x
        }
        match name {
            "prepare" => self.u = self.n.e.minimum(165),
            "create" => {
                let missing = min.saturating_sub(self.rest);
                self.book(d.maker, SOL, -(missing as i128));
                self.rest += missing;
                self.at_create = min
            }
            "accept" => {
                self.book(d.borrower(), d.kind, d.p as i128);
                self.book(TREASURY, d.kind, d.fee() as i128);
                self.inside[d.kind as usize] -= d.p + d.fee()
            }
            "pay SOL" | "pay USDC" => {
                let coin = if name == "pay SOL" { SOL } else { USDC };
                self.book(self.to(coin), coin, self.inside[coin as usize] as i128);
                self.inside[coin as usize] = 0;
                if coin == USDC {
                    self.rest += self.u;
                    self.u = 0
                }
            }
            "refund" => {
                let extra = self.rest.saturating_sub(min);
                self.book(d.maker, SOL, extra as i128);
                self.rest -= extra;
                self.at_create = self.at_create.min(min)
            }
            _ => (),
        }
    }
    #[track_caller]
    fn check(&self, name: &str) {
        let about = || format!("after {name}: {:?} end {}", self.d, self.end);
        for (k, want) in &self.want {
            assert_eq!([self.n.e.bal(*k, SOL), self.n.e.bal(*k, USDC)], *want, "{k} {}", about());
        }
        let l = self.d.l();
        assert_eq!(self.n.e.lamports(l), self.rest + self.inside[0], "SOL in L {}", about());
        assert_eq!((self.n.e.lamports(a(l)), self.n.e.usdc(l)), (self.u, self.inside[1]), "U {}", about());
        assert!(self.rest >= self.at_create, "L holds less than its deposit {}", about())
    }
    /// The deadline is waited for before a claim. Lenders' offers are repaid late, borrowers' in time.
    fn wait(&mut self, name: &str) {
        if name == "claim" || (name == "repay" && self.d.side == LENDER) {
            self.n.e.time(NOW + self.d.t as i64)
        }
    }
    #[track_caller]
    fn run(&mut self, name: &str) {
        self.wait(name);
        let call = self.call(name);
        self.entry(name);
        self.n.ok(&[call]);
        self.check(name)
    }
    #[track_caller]
    fn run_all(&mut self, names: &[&str]) {
        for n in names {
            self.run(n)
        }
    }
    #[track_caller]
    fn no(&mut self, name: &str, why: No) {
        self.wait(name);
        let call = self.call(name);
        self.n.no(why, &[call]);
    }
    /// Runs a step at a new price of the rent. If the network's own rule stops it, anybody adds exactly the
    /// missing lamports; one less is not enough.
    #[track_caller]
    fn run_at(&mut self, name: &str, rate: u64) {
        self.n.e.rent(rate);
        self.wait(name);
        let (l, min) = (self.d.l(), self.n.e.minimum(LEN));
        let has = self.rest + self.inside[0];
        let after = (has as i128 + self.sol_change(name)) as u64;
        let excused = if self.n.older { has < min && after <= has } else { after >= has };
        if ["prepare", "create", "refund"].contains(&name) || after >= min || excused {
            return self.run(name);
        }
        // Under the present rule an account that was already below the minimum needs only what it had before.
        let least = if self.n.older { min } else { min.min(has) };
        let (call, from, missing) = (self.call(name), self.stranger, least - after);
        self.no(name, poor(l));
        self.n.no(poor(l), &[sol(from, l, missing - 1), call.clone()]);
        self.book(from, SOL, -(missing as i128));
        self.rest += missing;
        self.added += missing;
        self.entry(name);
        self.n.ok(&[sol(from, l, missing), call]);
        self.check(name)
    }
    /// Nothing but the receipt is left.
    #[track_caller]
    fn done(&self) {
        self.check("the end");
        let s = self.n.e.state(&self.d);
        assert_eq!((self.inside, self.u, s[0], &s[120..]), ([0; 2], 0, self.end, &[0, 0, 0, 0, 0, 0, 0, 0, 1][..]));
        assert!(self.rest <= self.n.e.minimum(LEN))
    }
}
fn every_scene() -> impl Iterator<Item = (u8, u8, u8)> {
    SHAPES.into_iter().flat_map(|(s, k)| ENDS.map(|e| (s, k, e)))
}
/// Says how many loan calls were put to the answer key since the last report; too few prove nothing.
fn report(name: &str, least: (u64, u64)) {
    let got = JUDGED.take();
    println!("{name}: {} loan calls accepted, {} refused, all explained", got.0, got.1);
    assert!(got.0 >= least.0 && got.1 >= least.1, "{name}: too few calls: {got:?}")
}

// ================================================================ (a) strange token accounts

/// System: a new account of `space` bytes at `k`, which belongs to `owner`.
fn new_account(n: &mut Net, k: K, space: usize, owner: K) {
    let lamports = n.e.minimum(space);
    let data = [&[0, 0, 0, 0], &lamports.to_le_bytes()[..], &(space as u64).to_le_bytes(), owner.as_ref()].concat();
    n.ok(&[ix(SYSTEM, vec![s(n.e.issuer()), s(k)], data)])
}
/// A new mint with 6 decimals and the same issuer as the real one, of the classic or the 2022 program.
fn look_alike(n: &mut Net, program: K) -> K {
    let (k, issuer) = (n.new_key(), n.e.issuer());
    new_account(n, k, 82, program);
    n.ok(&[ix(program, vec![w(k)], [&[20, 6], issuer.as_ref(), &[1], issuer.as_ref()].concat())]);
    k
}
/// A new token account at an address of its own.
fn token_account(n: &mut Net, program: K, mint: K, holder: K) -> K {
    let k = n.new_key();
    new_account(n, k, 165, program);
    n.ok(&[ix(program, vec![w(k), ro(mint)], [&[18], holder.as_ref()].concat())]);
    k
}
fn mint_to(n: &mut Net, program: K, mint: K, to: K, x: u64) {
    n.ok(&[ix(program, vec![w(mint), w(to), s(n.e.issuer())], u64s(&[7], x))])
}
fn ata_with(k: K, program: K, mint: K) -> K {
    K::find_program_address(&[k.as_ref(), program.as_ref(), mint.as_ref()], &ATA).0
}
fn prepare_with(payer: K, k: K, program: K, mint: K) -> I {
    ix(ATA, vec![s(payer), w(ata_with(k, program, mint)), ro(k), ro(mint), ro(SYSTEM), ro(program)], vec![1])
}
/// Token: `holder` lets `to` spend `x` from its USDC account.
fn approve(holder: K, to: K, x: u64) -> I {
    ix(TOKEN, vec![w(a(holder)), ro(to), sr(holder)], u64s(&[4], x))
}
/// The mint account of wrapped SOL, as the network has it.
fn wrapped_sol(n: &mut Net) {
    let mut data = vec![0; 82];
    (data[44], data[45]) = (9, 1);
    n.set(WSOL, Account { lamports: 2_000_000, owner: TOKEN, data, ..Default::default() })
}

/// Somebody offers other money instead of USDC: a coin with the same decimals and issuer, the same of the
/// 2022 program, wrapped SOL, an empty shell, the mint, the loan's own account. Always refused; and
/// where no USDC is needed, the same accounts in the same place change nothing.
#[test]
fn other_money_is_never_taken_for_usdc() {
    let mut codes: BTreeMap<&str, BTreeSet<String>> = BTreeMap::new();
    let mut harmless = 0;
    for (side, kind, end) in every_scene() {
        let mut s = Story::new(Net::real(), side, kind, end);
        let n = &mut s.n;
        wrapped_sol(n);
        let mints = [look_alike(n, TOKEN), look_alike(n, TOKEN_2022)];
        for name in s.steps(true) {
            let Some((who, coin, x)) = s.brings(name) else {
                s.run(name);
                continue;
            };
            let n = &mut s.n;
            let same_decimals = token_account(n, TOKEN, mints[0], who);
            mint_to(n, TOKEN, mints[0], same_decimals, 2 * x);
            let of_2022 = token_account(n, TOKEN_2022, mints[1], who);
            mint_to(n, TOKEN_2022, mints[1], of_2022, 2 * x);
            let wrapped = token_account(n, TOKEN, WSOL, who);
            n.ok(&[sol(s.stranger, wrapped, 2 * x), ix(TOKEN, vec![w(wrapped)], vec![17])]);
            s.book(s.stranger, SOL, -(2 * x as i128));
            let n = &mut s.n;
            assert_eq!(num(&n.get(wrapped).data, 64), 2 * x);
            let shell = n.new_key();
            new_account(n, shell, 165, TOKEN);
            let nobody = n.new_key();
            let list = [
                ("same decimals", same_decimals),
                ("Token-2022", of_2022),
                ("wrapped SOL", wrapped),
                ("not initialised", shell),
                ("the mint", MINT),
                ("the loan's own account", a(s.d.l())),
                ("the signer's wallet", who),
                ("nothing there", nobody),
            ];
            for (what, k) in list {
                let mut call = s.call(name);
                call.accounts[3].pubkey = k;
                if coin == USDC {
                    let mut copy = s.n.clone();
                    if what == "the loan's own account" {
                        copy.no(No::Code(1), std::slice::from_ref(&call)); // it is empty
                        copy.ok(&[usdc(s.stranger, s.d.l(), 2 * x)]) // coins sent to it by mistake
                    }
                    let why = copy.send(&[call]).expect_err(what);
                    codes.entry(what).or_default().insert(format!("{why:?}"));
                } else {
                    // The step works as usual with it, on a copy of the network.
                    let keep = s.n.clone();
                    let (want, inside, rest, at_create) = (s.want.clone(), s.inside, s.rest, s.at_create);
                    s.wait(name);
                    s.entry(name);
                    s.n.ok(&[call]);
                    s.check(name);
                    (s.n, s.want, s.inside, s.rest, s.at_create) = (keep, want, inside, rest, at_create);
                    harmless += 1
                }
            }
            s.run(name)
        }
        s.done()
    }
    println!("{codes:#?}\n{harmless} times harmless");
    let is = |what: &str, why: No| assert_eq!(codes[what], [format!("{why:?}")].into(), "{what}");
    for what in ["same decimals", "Token-2022", "wrapped SOL"] {
        is(what, No::Code(3)) // the Token program: another mint
    }
    is("not initialised", other("UninitializedAccount"));
    is("the loan's own account", No::Code(4)); // not its owner
    for what in ["the mint", "the signer's wallet", "nothing there"] {
        is(what, other("InvalidAccountData"))
    }
    assert_eq!((codes.len(), harmless), (8, 96));
    report("other money", (164, 108))
}

/// The person who is paid also has other accounts: of other coins, a second USDC account, the wallet.
/// Money goes to none of them, only to the one USDC account that belongs to the wallet's address.
#[test]
fn a_payout_goes_to_no_other_account_of_the_same_person() {
    let mut tried = 0;
    for (side, kind, end) in every_scene() {
        let mut s = Story::new(Net::real(), side, kind, end);
        wrapped_sol(&mut s.n);
        let mints = [(TOKEN, look_alike(&mut s.n, TOKEN)), (TOKEN_2022, look_alike(&mut s.n, TOKEN_2022)), (TOKEN, WSOL)];
        for name in s.steps(false) {
            let places: &[(usize, K)] = match name {
                "accept" if kind == USDC => &[(4, s.d.borrower()), (5, TREASURY)],
                "pay USDC" if s.inside[1] > 0 => &[(1, s.to(USDC))],
                _ => &[],
            };
            for (place, k) in places {
                let mut list = vec![*k, token_account(&mut s.n, TOKEN, MINT, *k)];
                for (program, mint) in mints {
                    s.n.ok(&[prepare_with(s.n.e.issuer(), *k, program, mint)]);
                    list.push(ata_with(*k, program, mint))
                }
                for wrong in list {
                    let mut call = s.call(name);
                    call.accounts[*place].pubkey = wrong;
                    s.n.no(No::Code(102), &[call]);
                    tried += 1
                }
            }
            s.run(name)
        }
        s.done()
    }
    assert_eq!(tried, 5 * (2 * 4 + 8));
    report("other accounts of the same person", (68, 80))
}

/// Another program in the place of the Token or the System program: only the fixed ones are ever called, so a
/// call that needs one is refused, and a call that needs none works as usual.
#[test]
fn another_program_in_the_program_slots() {
    let mut seen = BTreeMap::new();
    for (side, kind, end) in every_scene() {
        for other_program in [TOKEN_2022, ATA, LOADER, MINT] {
            let mut s = Story::new(Net::real(), side, kind, end);
            for name in s.steps(true) {
                let usdc_moves = s.brings(name).is_some_and(|x| x.1 == USDC) || (name == "accept" && kind == USDC);
                let sol_comes = name == "create" || s.brings(name).is_some_and(|x| x.1 == SOL);
                let places: &[(usize, bool)] = match name {
                    "create" | "repay" => &[(4, sol_comes), (5, usdc_moves)],
                    "accept" => &[(6, sol_comes), (7, usdc_moves)],
                    "pay USDC" => &[(3, true)],
                    _ => &[],
                };
                let mut call = s.call(name);
                for (place, needed) in places {
                    let mut wrong = call.clone();
                    wrong.accounts[*place].pubkey = other_program;
                    if *needed {
                        s.wait(name);
                        s.n.no(other("MissingAccount"), &[wrong])
                    } else {
                        call = wrong
                    }
                    *seen.entry(*needed).or_insert(0) += 1
                }
                s.wait(name);
                s.entry(name);
                s.n.ok(&[call]);
                s.check(name)
            }
            s.done()
        }
    }
    assert_eq!(seen, [(false, 64), (true, 176)].into());
    report("another program", (272, 176))
}

/// A 2-of-3 multisig of the Token program owns a USDC account. The loan program never passes the members'
/// signatures on, so it cannot pay from it directly, also when they all sign. It can approve a spender, and
/// then exactly the approved amount comes in. A person whose account was given to it waits for its payout.
#[test]
fn usdc_of_a_token_multisig() {
    let mut paid = 0;
    for (side, kind, end) in every_scene() {
        let mut s = Story::new(Net::real(), side, kind, end);
        let members = [s.n.new_key(), s.n.new_key(), s.n.new_key()];
        let m = s.n.new_key();
        new_account(&mut s.n, m, 355, TOKEN);
        let list = [vec![w(m)], members.map(ro).to_vec()].concat();
        s.n.ok(&[ix(TOKEN, list, vec![19, 2]), prepare(s.n.e.issuer(), m)]);
        s.n.ok(&[usdc(s.stranger, m, 20_000_000_000)]);
        s.watch(s.stranger);
        s.watch(m);
        // What two members sign, and what one member signs.
        let by = |accounts: Vec<AccountMeta>, count: usize, data| ix(TOKEN, [accounts, vec![ro(m)], members[..count].iter().map(|k| sr(*k)).collect()].concat(), data);
        for name in s.steps(true) {
            if let Some((who, USDC, x)) = s.brings(name) {
                s.purse = Some(m);
                s.no(name, No::Code(4)); // the signer is no owner
                let allow = |x, count| by(vec![w(a(m)), ro(who)], count, u64s(&[4], x));
                s.n.no(other("MissingRequiredSignature"), &[allow(x, 1)]);
                s.n.ok(&[allow(x - 1, 2)]);
                s.no(name, No::Code(1));
                s.n.ok(&[allow(x, 2)]);
                s.run(name);
                s.purse = None;
                paid += 1;
                continue;
            }
            let k = s.to(USDC);
            if name == "pay USDC" && s.inside[1] > 0 {
                s.n.ok(&[give_account(k, k, m)]);
                s.no(name, No::Code(109));
                let back = |count| by(vec![w(a(k))], count, [&[6, 2, 1], k.as_ref()].concat());
                s.n.no(other("MissingRequiredSignature"), &[back(1)]);
                s.n.ok(&[back(2)])
            }
            s.run(name)
        }
        s.done()
    }
    assert_eq!(paid, 6 + 4 + 2);
    report("a multisig of the Token program", (68, 32))
}

/// Everybody tries to get at the loan's own USDC account with the Token program itself, in every phase:
/// approve, take it over, close, burn, send. Only the loan could sign, and it never does that.
#[test]
fn nobody_can_touch_the_loans_usdc_account() {
    let mut tried = 0;
    for (side, kind, end) in every_scene() {
        let mut s = Story::new(Net::real(), side, kind, end);
        for name in s.steps(true) {
            s.run(name);
            if s.u == 0 {
                continue;
            }
            let u = a(s.d.l());
            for k in [s.d.maker, s.d.taker, s.stranger] {
                let on_u = |accounts, data: Vec<u8>| ix(TOKEN, [vec![w(u)], accounts, vec![sr(k)]].concat(), data);
                let take = |kind: u8| on_u(vec![], [&[6, kind, 1], k.as_ref()].concat());
                let full = s.inside[1] > 0;
                // 4 is "not the owner". What the Token program looks at first in some calls: 1 no coins to
                // send, 11 coins in an account to be closed, 13 nothing to thaw.
                let calls = [
                    (on_u(vec![ro(k)], u64s(&[4], 1)), 4),
                    (take(2), 4),
                    (take(3), 4),
                    (on_u(vec![w(k)], vec![9]), if full { 11 } else { 4 }),
                    (on_u(vec![w(MINT)], u64s(&[8], 0)), 4),
                    (on_u(vec![w(a(k))], u64s(&[3], 1)), if full { 4 } else { 1 }),
                    (on_u(vec![ro(MINT)], vec![10]), 4),
                    (on_u(vec![ro(MINT)], vec![11]), 13),
                ];
                for (call, why) in calls {
                    s.n.no(No::Code(why), &[call]);
                    tried += 1
                }
            }
            s.check("the attempts")
        }
        s.done()
    }
    assert!(tried > 1000, "{tried}");
    report("the attempts", (60, 0))
}

/// Written by force, because nobody could do it (see above): a spender or a closer in the loan's USDC account.
/// A spender does not disturb the loan. A closer other than the loan would lock the USDC payout and the
/// refund, but never the SOL payout. This is why U must be the associated account, whose owner is fixed.
#[test]
fn a_spender_or_a_closer_in_the_loans_usdc_account_by_force() {
    for (side, kind, end) in every_scene() {
        for how in ["spender", "the loan closes", "a stranger closes"] {
            let mut s = Story::new(Net::forced(), side, kind, end);
            s.run("prepare");
            let (l, mut x) = (s.d.l(), s.n.get(a(s.d.l())));
            let (at, key) = match how {
                "spender" => (72, s.stranger),
                "the loan closes" => (129, l),
                _ => (129, s.stranger),
            };
            x.data[at] = 1;
            x.data[at + 4..at + 36].copy_from_slice(key.as_ref());
            if at == 72 {
                x.data[121..129].fill(255)
            }
            s.n.set(a(l), x.clone());
            for name in &s.steps(false)[1..] {
                if how == "a stranger closes" && *name == "pay USDC" {
                    s.no(name, No::Code(4));
                    s.run("pay SOL");
                    s.no("refund", No::Code(105));
                    let mut x = s.n.get(a(l));
                    x.data[129] = 0;
                    s.n.set(a(l), x);
                    s.run("pay USDC")
                } else {
                    s.run(name) // the SOL is already paid in one case; then this does nothing
                }
            }
            s.done()
        }
    }
    report("by force", (200, 24))
}

/// The issuer gives up its rights: no more new coins and no more freezes. Loans do not notice. An account
/// that is frozen at that moment stays so for ever: then exactly the USDC inside it is lost, and a USDC
/// loan still ends with the SOL collateral at the lender.
#[test]
fn a_mint_without_an_issuer() {
    let mut lost = 0;
    for (side, kind, end) in every_scene() {
        for frozen in [false, true] {
            let mut s = Story::new(Net::real(), side, kind, end);
            let (steps, issuer, l) = (s.steps(false), s.n.e.issuer(), s.d.l());
            let started = if end == CANCELLED { 2 } else { 3 };
            s.run_all(&steps[..started]);
            if frozen {
                s.n.ok(&[stop(issuer, l, 10)])
            }
            let give_up = |right| ix(TOKEN, vec![w(MINT), sr(issuer)], vec![6, right, 0]);
            s.n.ok(&[give_up(0), give_up(1)]);
            s.n.no(No::Code(16), &[stop(issuer, l, if frozen { 11 } else { 10 })]);
            if frozen && kind == USDC && end == REPAID {
                s.no("repay", No::Code(17));
                s.end = DEFAULTED;
                s.run("claim")
            } else {
                s.run(steps[started])
            }
            if frozen && s.inside[1] > 0 {
                s.no("pay USDC", No::Code(17));
                s.run("pay SOL");
                s.no("refund", No::Code(105));
                assert_eq!(s.inside[0], 0);
                lost += 1;
                continue; // lost for ever: an accepted risk of the design
            }
            s.run_all(&["pay USDC", "pay SOL", "refund"]);
            s.done()
        }
    }
    assert_eq!(lost, 6); // of 12: a cancelled offer of USDC, and USDC as collateral
    report("no issuer", (124, 14))
}

/// The account that pays is also the account that is paid, in the same call: the lender's money comes out of
/// the borrower's or the treasury's account, a repayment out of the lender's. Every sum stays exact.
#[test]
fn the_source_is_also_the_receiver() {
    let mut both = 0;
    for (side, kind, end) in every_scene() {
        for step in ["create", "accept", "repay"] {
            for who in 0..4 {
                // By force, only because the treasury has no key here; the others could all sign this.
                let mut s = Story::new(Net::forced(), side, kind, end);
                let purse = [s.d.maker, s.d.taker, TREASURY, s.stranger][who];
                for name in s.steps(true) {
                    if let (true, Some((signer, USDC, x))) = (name == step, s.brings(name)) {
                        s.purse = Some(purse);
                        s.n.ok(&[approve(purse, signer, x)]);
                        // It holds exactly enough, not one more.
                        let mut t = s.n.get(a(purse));
                        t.data[64..72].copy_from_slice(&x.to_le_bytes());
                        s.n.set(a(purse), t);
                        s.watch(purse);
                        s.run(name);
                        s.purse = None;
                        both += 1
                    } else {
                        s.run(name)
                    }
                }
                s.done()
            }
        }
    }
    assert_eq!(both, 4 * (6 + 4 + 2));
    report("source and receiver", (816, 0))
}

/// The treasury's account is closed, frozen, given away or only a prefunded address, or its wallet is a
/// program, has data or is empty. Only one call ever fails: the accept of a USDC loan with an unusable
/// USDC account. The offer can then be cancelled in full, and every other loan goes on.
#[test]
fn a_treasury_that_does_not_work() {
    let mut stopped = BTreeMap::new();
    for (side, kind, end) in every_scene() {
        for how in ["closed", "frozen", "given away", "not made yet", "a closer", "wallet with data", "wallet of a program", "empty wallet"] {
            for early in [true, false] {
                let mut s = Story::new(Net::forced(), side, kind, end);
                let steps = s.steps(true);
                // Broken before the offer, or only after the loan has begun.
                let when = if early { 0 } else { 3 };
                for (i, name) in steps.iter().enumerate() {
                    if i == when {
                        let (k, u) = (TREASURY, a(TREASURY));
                        let mut x = s.n.get(u);
                        match how {
                            "closed" => s.n.set(u, wallet(0)),
                            "not made yet" => s.n.set(u, wallet(WALLET)),
                            "frozen" => {
                                x.data[108] = 2;
                                s.n.set(u, x)
                            }
                            "given away" => {
                                x.data[32..64].copy_from_slice(s.stranger.as_ref());
                                s.n.set(u, x)
                            }
                            "a closer" => {
                                x.data[129] = 1;
                                x.data[133..165].copy_from_slice(s.stranger.as_ref());
                                s.n.set(u, x)
                            }
                            "wallet with data" => s.n.set(k, Account { lamports: 10_000_000, owner: STAKE, data: vec![1; 200], ..Default::default() }),
                            "wallet of a program" => s.n.make_program(k, 10_000_000),
                            _ => s.n.set(k, wallet(0)),
                        }
                        s.watch(TREASURY)
                    }
                    let bad = match how {
                        "closed" | "given away" | "not made yet" => Some(No::Code(109)),
                        "frozen" => Some(No::Code(17)),
                        _ => None,
                    };
                    if let (true, "accept", USDC, Some(why)) = (early, *name, kind, bad) {
                        s.no(name, why);
                        *stopped.entry(how).or_insert(0) += 1;
                        s.end = CANCELLED;
                        s.run_all(&["cancel", "pay SOL", "pay USDC", "refund"]);
                        break;
                    }
                    s.run(name)
                }
                s.done()
            }
        }
    }
    assert_eq!(stopped, [("closed", 4), ("frozen", 4), ("given away", 4), ("not made yet", 4)].into());
    report("the treasury", (1000, 16))
}

/// Somebody sends SOL to USDC addresses that do not exist yet: the loan's own, the borrower's, the lender's.
/// This stops nobody: CreateIdempotent still makes the account, and that SOL goes to the maker or stays there.
#[test]
fn sol_at_a_usdc_address_that_does_not_exist_yet() {
    for (side, kind, end) in every_scene() {
        for early in [WALLET, U_DEPOSIT - 1, U_DEPOSIT, 5_000_000] {
            let mut s = Story::new(Net::real(), side, kind, end);
            let (issuer, stranger, l) = (s.n.e.issuer(), s.stranger, s.d.l());
            s.n.ok(&[sol(stranger, a(l), early)]);
            s.book(stranger, SOL, -(early as i128));
            s.no("create", No::Code(109));
            for name in s.steps(true) {
                let k = if name == "accept" { s.d.borrower() } else { s.to(USDC) };
                let pays = (name == "accept" && kind == USDC) || (name == "pay USDC" && s.inside[1] > 0);
                if !pays || s.brings(name).is_some_and(|x| x.0 == k && x.1 == USDC) {
                    if name == "prepare" {
                        s.n.ok(&[prepare(issuer, l)]);
                        s.u = early.max(U_DEPOSIT);
                        s.check(name)
                    } else {
                        s.run(name)
                    }
                    continue;
                }
                // The receiver has closed its account, and somebody sends SOL to the empty address.
                let all = s.n.e.usdc(k);
                s.n.ok(&[usdc(k, stranger, all), ix(TOKEN, vec![w(a(k)), w(stranger), sr(k)], vec![9]), sol(stranger, a(k), early)]);
                s.watch(k);
                s.watch(stranger);
                s.no(name, No::Code(109));
                s.wait(name);
                let call = s.call(name);
                s.entry(name);
                s.n.ok(&[prepare(issuer, k), call]);
                s.check(name)
            }
            s.done()
        }
    }
    report("early SOL", (224, 96))
}

/// By force: an account of the 2022 program with the right mint, owner and address. The real one refuses to
/// make it, because the mint belongs to the classic program. It is no USDC account for this program.
#[test]
fn an_account_of_the_2022_program_at_the_right_address_by_force() {
    let swap = |n: &mut Net, k: K, owner: K| {
        let x = n.get(a(k));
        n.set(a(k), Account { owner, ..x })
    };
    let mut refused = 0;
    for (side, kind, end) in every_scene() {
        let mut s = Story::new(Net::forced(), side, kind, end);
        let made = ix(TOKEN_2022, vec![w(a(s.stranger)), ro(MINT)], [&[18], s.stranger.as_ref()].concat());
        assert!(s.n.send(&[made]).is_err());
        for name in s.steps(true) {
            let mut places = vec![];
            if name == "create" || name == "pay USDC" {
                places.push((s.d.l(), No::Code(109)))
            }
            if let Some((k, USDC, _)) = s.brings(name) {
                places.push((k, other("ExternalAccountDataModified")))
            }
            if name == "accept" && kind == USDC {
                places.extend([(TREASURY, No::Code(109)), (s.d.borrower(), No::Code(109))])
            }
            if name == "pay USDC" && s.inside[1] > 0 {
                places.push((s.to(USDC), No::Code(109)))
            }
            for (k, why) in places {
                swap(&mut s.n, k, TOKEN_2022);
                s.no(name, why);
                swap(&mut s.n, k, TOKEN);
                refused += 1
            }
            s.run(name)
        }
        s.done()
    }
    assert_eq!(refused, 24 + 12 + 8 + 8);
    report("a false 2022 account", (68, 52))
}

/// Coins of other kinds sent to the loan stay there for ever, and the loan does not notice them. USDC that comes
/// long after the end is different: it goes to the one who also got the USDC payout.
#[test]
fn other_coins_sent_to_the_loan() {
    for (side, kind, end) in every_scene() {
        let mut s = Story::new(Net::real(), side, kind, end);
        wrapped_sol(&mut s.n);
        let mut boxes = vec![];
        for program in [TOKEN, TOKEN_2022] {
            let (n, l) = (&mut s.n, s.d.l());
            let mint = look_alike(n, program);
            n.ok(&[prepare_with(n.e.issuer(), l, program, mint)]);
            boxes.push(ata_with(l, program, mint));
            mint_to(n, program, mint, *boxes.last().unwrap(), 777)
        }
        let names = s.steps(true);
        s.run_all(&names);
        for k in boxes {
            assert_eq!(num(&s.n.get(k).data, 64), 777)
        }
        s.done();
        s.run("prepare");
        s.n.ok(&[usdc(s.stranger, s.d.l(), 5)]);
        s.book(s.stranger, USDC, -5);
        s.inside[1] = 5;
        s.run_all(&["pay USDC", "refund"]);
        s.done()
    }
    report("other coins", (92, 0))
}

// ================================================================ (b) strange wallets

/// What the owner of a key can make of its wallet with real calls that it signs itself.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Kind {
    Nonce,
    Multisig,
    UsdcAccount,
    /// A token account of wrapped SOL.
    WrappedSol,
    Mint,
    Stake,
    Program,
    /// 129 zero bytes that belong to the loan program itself, like a loan that never began.
    Zeros,
}
use Kind::*;
const KINDS: [Kind; 8] = [Nonce, Multisig, UsdcAccount, WrappedSol, Mint, Stake, Program, Zeros];
/// The members of every multisig here, and the buffer for the code of a program.
fn helper(n: u8) -> Keypair {
    Keypair::new_from_array([n; 32])
}

/// A network on which somebody has uploaded the code of a program with real calls, 900 bytes at a time.
fn with_code() -> Net {
    thread_local!(static BASE: Net = {
        let mut n = Net::real();
        wrapped_sol(&mut n);
        for i in 1..5 {
            n.more.push(helper(i))
        }
        let (buffer, issuer, code) = (helper(4).pubkey(), n.e.issuer(), code());
        new_account(&mut n, buffer, 37 + code.len(), LOADER);
        n.ok(&[ix(LOADER, vec![w(buffer), ro(issuer)], vec![0, 0, 0, 0])]);
        for (i, part) in code.chunks(900).enumerate() {
            let data = [&[1, 0, 0, 0], &(i as u32 * 900).to_le_bytes()[..], &(part.len() as u64).to_le_bytes(), part].concat();
            n.ok(&[ix(LOADER, vec![w(buffer), sr(issuer)], data)])
        }
        n
    });
    BASE.with(|n| n.clone())
}
/// `k` signs that its wallet becomes something else. Its SOL and its USDC account stay as they are.
fn become_(n: &mut Net, k: K, kind: Kind) {
    let has = n.e.lamports(k);
    let allocate = |space: u64| ix(SYSTEM, vec![s(k)], u64s(&[8, 0, 0, 0], space));
    let assign = |owner: K| ix(SYSTEM, vec![s(k)], [&[1, 0, 0, 0], owner.as_ref()].concat());
    let members: Vec<K> = (1..4).map(|i| helper(i).pubkey()).collect();
    let list = match kind {
        Nonce => vec![allocate(80), ix(SYSTEM, vec![w(k), ro(HASHES), ro(RENT)], [&[6, 0, 0, 0], k.as_ref()].concat())],
        Multisig => vec![allocate(355), assign(TOKEN), ix(TOKEN, vec![w(k), ro(members[0]), ro(members[1]), ro(members[2])], vec![19, 2])],
        UsdcAccount => vec![allocate(165), assign(TOKEN), ix(TOKEN, vec![w(k), ro(MINT)], [&[18], k.as_ref()].concat())],
        WrappedSol => vec![allocate(165), assign(TOKEN), ix(TOKEN, vec![w(k), ro(WSOL)], [&[18], k.as_ref()].concat())],
        Mint => vec![allocate(82), assign(TOKEN), ix(TOKEN, vec![w(k)], [&[20, 6], k.as_ref(), &[0]].concat())],
        Stake => vec![allocate(200), assign(STAKE), ix(STAKE, vec![w(k), ro(RENT)], [&[0, 0, 0, 0], k.as_ref(), k.as_ref(), &[0; 48]].concat())],
        Zeros => vec![allocate(LEN as u64), assign(PROGRAM)],
        Program => {
            let store = K::find_program_address(&[k.as_ref()], &LOADER).0;
            let issuer = n.e.issuer();
            let accounts = vec![s(issuer), w(store), w(k), w(helper(4).pubkey()), ro(RENT), ro(CLOCK), ro(SYSTEM), sr(issuer)];
            vec![allocate(36), assign(LOADER), ix(LOADER, accounts, u64s(&[2, 0, 0, 0], code().len() as u64))]
        }
    };
    n.ok(&list);
    let x = n.get(k);
    assert_eq!((x.lamports, x.executable, x.data.is_empty()), (has, kind == Program, false), "{kind:?}")
}
/// Takes `x` lamports out of such a wallet again, with the signatures of its owner. None = no program lets
/// anybody do that.
fn take_out(n: &mut Net, k: K, to: K, x: u64, kind: Kind) -> Option<()> {
    let call = match kind {
        Nonce => ix(SYSTEM, vec![w(k), w(to), ro(HASHES), ro(RENT), sr(k)], u64s(&[5, 0, 0, 0], x)),
        Stake => ix(STAKE, vec![w(k), w(to), ro(CLOCK), ro(HISTORY), sr(k)], u64s(&[4, 0, 0, 0], x)),
        // All of it at once.
        UsdcAccount | WrappedSol => ix(TOKEN, vec![w(k), w(to), sr(k)], vec![9]),
        // WithdrawExcessLamports, which only the newer Token programs have.
        Multisig => ix(TOKEN, vec![w(k), w(to), ro(k), sr(helper(1).pubkey()), sr(helper(2).pubkey())], vec![38]),
        Mint => ix(TOKEN, vec![w(k), w(to), sr(k)], vec![38]),
        Program | Zeros => sol(k, to, x),
    };
    let before = n.e.lamports(to);
    n.send(&[call]).ok()?;
    assert!(n.e.lamports(to) - before >= x);
    Some(())
}

/// The maker or the taker turns its own wallet into a nonce account, a multisig, a token account, a mint, a
/// stake account, wrapped SOL or a program, with real calls, while its offer is open or its loan runs. It still cancels
/// and claims, it still gets every coin, the other side notices nothing, and its USDC can be moved on.
#[test]
fn a_wallet_that_becomes_something_else() {
    let (mut lives, mut out) = (0, BTreeMap::new());
    for (side, kind, end) in every_scene() {
        for into in KINDS {
            for (after, maker) in [("create", true), ("accept", true), ("accept", false)] {
                if after == "accept" && end == CANCELLED {
                    continue;
                }
                let mut s = Story::new(with_code(), side, kind, end);
                let k = if maker { s.d.maker } else { s.d.taker };
                for name in s.steps(true) {
                    if name == "repay" {
                        // It cannot repay SOL any more; a multisig cannot repay USDC either. Others can.
                        let other_payer = std::mem::replace(&mut s.payer, k);
                        let why = match (kind, into) {
                            (SOL, _) => Some("InvalidArgument"),
                            (USDC, Multisig) => Some("MissingRequiredSignature"),
                            _ => None,
                        };
                        if let Some(why) = why {
                            s.no(name, other(why));
                            s.payer = other_payer
                        }
                    }
                    s.run(name);
                    if name == after {
                        become_(&mut s.n, k, into);
                        s.check("the change")
                    }
                }
                s.done();
                // And the money can be used afterwards.
                let (sols, coins) = (s.n.e.lamports(k), s.n.e.usdc(k));
                let far = K::new_from_array([7; 32]);
                s.n.ok(&[prepare(s.n.e.issuer(), far)]);
                if into == Multisig {
                    let members = [helper(1), helper(2)].map(|m| sr(m.pubkey()));
                    let accounts = [&[w(a(k)), w(a(far)), ro(k)], &members[..]].concat();
                    s.n.ok(&[ix(TOKEN, accounts, u64s(&[3], coins))])
                } else {
                    s.n.ok(&[usdc(k, far, coins)])
                }
                assert_eq!(s.n.e.usdc(far), coins);
                let free = take_out(&mut s.n, k, far, sols - 5_000_000, into).is_some();
                *out.entry((into, free)).or_insert(0) += 1;
                lives += 1
            }
        }
    }
    for k in [Nonce, UsdcAccount, WrappedSol, Stake] {
        assert!(!out.contains_key(&(k, false)), "{k:?}")
    }
    // The SOL of these two stays where it is for ever. No loan is needed for that mistake.
    for k in [Program, Zeros] {
        assert!(!out.contains_key(&(k, true)), "{k:?}")
    }
    println!("{lives} lives. Can the SOL of such a wallet be taken out by a plain call of its owner? {out:?}");
    assert_eq!(lives, 8 * (4 + 8 * 3));
    report("wallets that change", (980, 20))
}

/// A key that is such an account from the start. It can sign, so it can be maker, taker and payer. It never
/// pays SOL, and a multisig pays nothing; those calls are refused and change nothing. All others work, and
/// each loan that begins also ends, with every coin at its place.
#[test]
fn a_party_that_was_never_a_plain_wallet() {
    let mut seen: BTreeMap<(Kind, &str), [u32; 2]> = BTreeMap::new();
    for (side, kind, end) in every_scene() {
        for into in KINDS {
            for role in ["create", "accept", "repay"] {
                for zero in [false, true] {
                    let mut s = Story::new(with_code(), side, kind, end);
                    if zero {
                        (s.d.p, s.d.c, s.d.r) = (0, 0, 0)
                    }
                    let k = [s.d.maker, s.d.taker, s.payer][["create", "accept", "repay"].iter().position(|x| *x == role).unwrap()];
                    become_(&mut s.n, k, into);
                    if role == "create" {
                        // It cannot pay the deposit, so somebody else sends it before.
                        s.run("prepare");
                        s.no("create", other("InvalidArgument"));
                        s.n.ok(&[sol(s.stranger, s.d.l(), DEPOSIT)]);
                        s.book(s.stranger, SOL, -(DEPOSIT as i128));
                        s.rest = DEPOSIT
                    }
                    let mut steps = s.steps(true);
                    if role == "create" {
                        steps.remove(0);
                    }
                    let mut i = 0;
                    while i < steps.len() {
                        let name = steps[i];
                        i += 1;
                        let (_, coin, x) = s.brings(name).unwrap_or((k, USDC, 0));
                        let able = x == 0 || (coin == USDC && into != Multisig);
                        if name == role {
                            seen.entry((into, role)).or_default()[able as usize] += 1
                        }
                        if name != role || able {
                            s.run(name);
                            continue;
                        }
                        s.no(name, other(if coin == USDC { "MissingRequiredSignature" } else { "InvalidArgument" }));
                        match role {
                            "create" => break, // there is no loan
                            "accept" => {
                                s.end = CANCELLED;
                                (steps, i) = (vec!["cancel", "pay SOL", "pay USDC", "refund"], 0)
                            }
                            _ => {
                                s.payer = s.stranger;
                                s.run(name)
                            }
                        }
                    }
                    if s.inside != [0; 2] || !s.n.e.state(&s.d).is_empty() {
                        s.done()
                    }
                }
            }
        }
    }
    println!("refused and accepted, by what it is and what it tried: {seen:?}");
    assert_eq!(seen.len(), 24);
    assert!(seen.iter().all(|(k, [no, yes])| *yes > 0 && (*no > 0 || k.0 != Multisig)));
    report("never a plain wallet", (2000, 150))
}

/// A stranger lets somebody else act who did not sign: a program, the mint, the treasury, a sysvar, somebody's
/// USDC account, a loan, its USDC account. Refused with 103 in every phase, so nobody is made a party by others.
#[test]
fn nobody_acts_without_a_signature() {
    let mut tried = 0;
    for (side, kind) in SHAPES {
        for phase in [0, 1, 2] {
            let mut s = Story::new(Net::real(), side, kind, REPAID);
            let second = Deal { id: 8, ..s.d };
            s.n.ok(&[prepare(s.n.e.issuer(), second.l()), second.create()]);
            s.watch(s.d.maker);
            s.run("prepare");
            s.run_all(&["create", "accept"][..phase]);
            let l = s.d.l();
            for k in [SYSTEM, TOKEN, TOKEN_2022, ATA, LOADER, MINT, PROGRAM, TREASURY, RENT, INCINERATOR, a(s.d.taker), l, a(l), second.l(), a(second.l())] {
                let calls = match phase {
                    0 => vec![s.d.create(), Deal { maker: k, ..s.d }.create()],
                    1 => vec![s.d.cancel(), s.d.accept(), Deal { taker: k, ..s.d }.accept()],
                    _ => vec![s.d.claim(), s.d.repay(s.payer), s.d.repay(k)],
                };
                for mut call in calls {
                    (call.accounts[0].pubkey, call.accounts[0].is_signer) = (k, false);
                    s.n.no(No::Code(103), &[call]);
                    tried += 1
                }
            }
            s.check("the attempts")
        }
    }
    assert_eq!(tried, 4 * 15 * 8);
    report("no signature", (12, 480))
}

/// By force: such addresses as maker or taker, as if they could sign. Even then the other side gets all its
/// money. The network never lets anybody write the System program or a sysvar, so SOL for these would be stuck,
/// but nobody can sign for them. Whoever deployed the loan program does have the key of its address: SOL for it
/// arrives only in a transaction that also names the loader, because the network then lets a called program be written.
#[test]
fn parties_that_cannot_exist_by_force() {
    let mut table: BTreeMap<String, BTreeSet<&str>> = BTreeMap::new();
    let (mut lives, mut with_loader) = (0, BTreeMap::new());
    for (side, kind, end) in every_scene() {
        for zero in [false, true] {
            for as_maker in [true, false] {
                if !as_maker && end == CANCELLED {
                    continue;
                }
                let base = Story::new(Net::forced(), side, kind, end);
                let second = Deal { maker: base.stranger, id: 9, ..base.d };
                let l = base.d.l();
                let mut list = vec![
                    ("System program", SYSTEM), ("Token program", TOKEN), ("mint", MINT), ("this program", PROGRAM),
                    ("ATA program", ATA), ("treasury", TREASURY), ("a sysvar", RENT), ("incinerator", INCINERATOR),
                    ("a USDC account", a(base.stranger)), ("another loan", second.l()), ("USDC account of another loan", a(second.l())),
                ];
                if !as_maker {
                    list.extend([("the loan itself", l), ("the loan's own USDC account", a(l))])
                }
                for (what, k) in list {
                    let mut n = base.n.clone();
                    n.ok(&[prepare(n.e.issuer(), second.l()), second.create()]);
                    let mut d = if as_maker { Deal { maker: k, ..base.d } } else { Deal { taker: k, ..base.d } };
                    if zero {
                        (d.p, d.c, d.r) = (0, 0, 0)
                    }
                    if k != a(l) && k != l {
                        n.set(a(k), token(k, 20_000_000_000))
                    }
                    let mut s = Story::of(n, d, end, base.payer);
                    s.want.remove(&l);
                    s.want.remove(&a(l));
                    s.run("prepare");
                    s.n.ok(&[sol(s.stranger, s.d.l(), DEPOSIT)]);
                    s.book(s.stranger, SOL, -(DEPOSIT as i128));
                    s.rest = DEPOSIT;
                    s.want.remove(&l);
                    s.want.remove(&a(l));
                    let mut stuck = vec![];
                    for name in &s.steps(true)[1..] {
                        s.wait(name);
                        // Books only for the others: some of these addresses are inside the loan.
                        if s.n.send(&[s.call(name)]).is_ok() {
                            continue;
                        }
                        // The one address here whose key somebody has.
                        let mut names_loader = sol(s.stranger, s.stranger, 0);
                        names_loader.accounts.push(ro(LOADER));
                        let (had, owed) = (s.n.e.lamports(k), s.n.e.state(&s.d).get(120..128).map_or(0, |x| num(x, 0)));
                        if k == PROGRAM && s.n.send(&[s.call(name), names_loader]).is_ok() {
                            let x = match *name {
                                "accept" => s.d.p,
                                "pay SOL" => owed,
                                "refund" => U_DEPOSIT,
                                x => panic!("{x}"),
                            };
                            assert_eq!(s.n.e.lamports(k), had + x, "{name}");
                            *with_loader.entry(*name).or_insert(0) += 1;
                            continue;
                        }
                        stuck.push(*name)
                    }
                    let started = !s.n.e.state(&s.d).is_empty() && (end == CANCELLED || !stuck.contains(&"accept"));
                    if started && stuck.contains(&"repay") {
                        panic!("a stranger could not repay")
                    }
                    if started {
                        for name in &stuck {
                            let who = match *name {
                                "pay SOL" => s.to(SOL),
                                "pay USDC" => s.to(USDC),
                                // Its own payout is stuck, so the deposit of the maker waits too: an accepted risk.
                                "refund" if stuck.len() > 1 => k,
                                "refund" => s.d.maker,
                                x => panic!("{x}"),
                            };
                            assert_eq!(who, k, "{what}: {name} of somebody else is stuck");
                            table.entry(what.into()).or_default().insert(name);
                        }
                    }
                    lives += started as u32
                }
            }
        }
    }
    println!("{lives} lives. Stuck only for the strange address itself: {table:?}. To the program only with the loader: {with_loader:?}");
    let sol_waits: BTreeSet<&str> = ["pay SOL", "refund"].into();
    assert_eq!(table, [("System program".into(), sol_waits.clone()), ("a sysvar".into(), sol_waits)].into());
    assert_eq!((lives, with_loader), (348, [("accept", 4), ("pay SOL", 2), ("refund", 18)].into()));
    report("parties by force", (2000, 200))
}

/// A wallet that is itself a USDC account, and its own owner, pays from itself: signer and source are one
/// account in one call. It also is paid at its proper address, and its SOL side works too.
#[test]
fn a_wallet_that_is_its_own_usdc_account() {
    let mut paid = 0;
    for (side, kind, end) in every_scene() {
        for step in ["accept", "repay"] {
            let mut s = Story::new(with_code(), side, kind, end);
            let k = if step == "accept" { s.d.taker } else { s.payer };
            become_(&mut s.n, k, UsdcAccount);
            for name in s.steps(true) {
                let Some((_, USDC, x)) = s.brings(name).filter(|_| name == step) else {
                    if name == "accept" && s.brings(name).unwrap().0 == k {
                        break; // such a wallet cannot bring SOL, see above
                    }
                    s.payer = if name == "repay" && kind == SOL { s.stranger } else { s.payer };
                    s.run(name);
                    continue;
                };
                s.n.ok(&[ix(TOKEN, vec![w(a(k)), w(k), AccountMeta::new_readonly(k, true)], u64s(&[3], x))]);
                s.watch(k);
                let mut call = s.call(name);
                call.accounts[3].pubkey = k;
                s.wait(name);
                s.entry(name);
                s.book(k, USDC, x as i128); // the books look only at its proper account
                s.n.ok(&[call]);
                s.check(name);
                assert_eq!(num(&s.n.get(k).data, 64), 0);
                paid += 1
            }
            if s.inside == [0; 2] {
                s.done()
            }
        }
    }
    assert_eq!(paid, 4 + 2);
    report("its own USDC account", (100, 0))
}

/// The wallet of the receiver has data, and the rent rises above what it holds. Today a payout of any size
/// still arrives. Under the older rule the network refuses a small one until somebody adds what is missing.
#[test]
fn a_receiver_with_data_after_a_rent_rise() {
    let mut waited = 0;
    for older in [false, true] {
        for (side, kind, end) in every_scene() {
            let mut n = Net::forced();
            if older {
                let mut f = LiteSVM::mainnet_feature_set();
                f.deactivate(&PRESENT_RENT_RULE);
                n.e.vm = n.e.vm.with_feature_set(f);
                n.older = true
            }
            let mut s = Story::new(n, side, kind, end);
            (s.d.p, s.d.c, s.d.r) = (1000, 2000, 3000);
            let steps = s.steps(false);
            s.run_all(&steps[..steps.len() - 2]);
            let to = s.to(SOL);
            let least = s.n.e.minimum(80);
            s.n.set(to, Account { lamports: least, data: vec![1; 80], ..Default::default() });
            s.watch(to);
            // The loan itself has enough, so that only the receiver matters.
            s.n.e.rent(6960);
            let l = s.d.l();
            let (more, x) = (257 * 6960, s.inside[0]);
            s.n.ok(&[sol(s.stranger, l, more)]);
            s.book(s.stranger, SOL, -(more as i128));
            s.rest += more;
            if older && x > 0 {
                s.no("pay SOL", poor(to));
                let missing = 208 * 6960 - least - x;
                s.n.no(poor(to), &[sol(s.stranger, to, missing - 1), s.call("pay SOL")]);
                let call = s.call("pay SOL");
                s.book(s.stranger, SOL, -(missing as i128));
                s.book(to, SOL, missing as i128);
                s.entry("pay SOL");
                s.n.ok(&[sol(s.stranger, to, missing), call]);
                s.check("pay SOL");
                waited += 1
            } else {
                s.run("pay SOL")
            }
            s.run("refund");
            s.done()
        }
    }
    assert_eq!(waited, 2 + 2 + 2 + 2); // SOL is owed in 8 of the 12 scenes
    report("a receiver with data", (120, 8))
}

// ================================================================ (c) strange amounts and clocks

/// The largest principal whose fee still fits: together they are exactly 2^64 - 1.
const MOST: u64 = 18_264_103_043_276_783_777;
const AMOUNTS: [u64; 11] = [0, 1, 99, 100, 101, 1 << 32, 1 << 53, (1 << 63) - 1, 1 << 63, u64::MAX, MOST];
const SECONDS: [u32; 4] = [0, 1, 1 << 31, u32::MAX];

/// Everybody owns exactly what the next call needs, never a coin more, and every result is exact.
struct Exact {
    n: Net,
    d: Deal,
    l: K,
    u: K,
    /// create, cancel, accept, repay, claim, refund: only the terms in them change.
    calls: BTreeMap<&'static str, I>,
    keys: Vec<K>,
}
impl Exact {
    fn new(side: u8, kind: u8) -> Self {
        let n = Net::forced();
        let d = n.e.deal(side, kind);
        let (l, payer) = (d.l(), n.e.people()[2]);
        let calls = [("create", d.create()), ("cancel", d.cancel()), ("accept", d.accept()), ("repay", d.repay(payer)), ("claim", d.claim()), ("refund", d.refund())].into();
        let people = [d.maker, d.taker, payer, TREASURY];
        let keys = [vec![l, a(l)], people.to_vec(), people.map(a).to_vec()].concat();
        Self { n, d, l, u: a(l), calls, keys }
    }
    fn call(&self, name: &str) -> I {
        let (mut i, terms) = (self.calls[name].clone(), self.d.terms());
        let at = match name {
            "create" => 9,
            "accept" | "repay" => 1,
            _ => return i,
        };
        i.data[at..at + 30].copy_from_slice(&terms);
        i
    }
    fn save(&self) -> Vec<Account> {
        self.keys.iter().map(|k| self.n.get(*k)).collect()
    }
    fn back(&mut self, saved: &[Account]) {
        for (k, x) in self.keys.clone().into_iter().zip(saved) {
            self.n.set(k, x.clone())
        }
    }
    /// `k` owns exactly `x` of this coin and `plus` lamports. False = so much SOL does not fit in a number,
    /// then it owns the most there is.
    fn give(&mut self, k: K, coin: u8, x: u64, plus: u64) -> bool {
        self.n.set(a(k), token(k, if coin == USDC { x } else { 0 }));
        let sum = if coin == SOL { x.checked_add(plus) } else { Some(plus) };
        self.n.set(k, wallet(sum.unwrap_or(u64::MAX)));
        sum.is_some()
    }
    /// `k` waits for money. An empty wallet is enough, except for less SOL than an empty wallet needs.
    fn waits(&mut self, k: K, x: u64) -> u64 {
        let has = if x < WALLET { 1_000_000_000 } else { 0 };
        self.give(k, USDC, 0, has);
        has
    }
    /// SOL and USDC of `k`.
    fn has(&self, k: K) -> [u64; 2] {
        [self.n.e.lamports(k), num(&self.n.get(a(k)).data, 64)]
    }
    /// SOL of L besides its deposit, and USDC in U.
    fn inside(&self) -> [u64; 2] {
        [self.n.e.lamports(self.l) - DEPOSIT, num(&self.n.get(self.u).data, 64)]
    }
    /// Both payouts and the refund, all exact, and nothing is left.
    #[track_caller]
    fn settle(&mut self, sol_to: K, sol: u64, usdc_to: K, usdc: u64, sol_first: bool) {
        let pay = |s: &mut Self, coin: u8| {
            let (to, x) = if coin == SOL { (sol_to, sol) } else { (usdc_to, usdc) };
            let had = s.waits(to, if coin == SOL { x } else { 0 });
            let accounts = if coin == SOL { vec![w(s.l), w(to)] } else { vec![w(s.l), w(a(to)), w(s.u), ro(TOKEN)] };
            s.n.ok(&[ix(PROGRAM, accounts, vec![5, coin])]);
            assert_eq!(s.has(to), if coin == SOL { [had + x, 0] } else { [had, x] }, "{:?}", s.d)
        };
        pay(self, if sol_first { SOL } else { USDC });
        pay(self, if sol_first { USDC } else { SOL });
        self.n.set(self.d.maker, wallet(0));
        self.n.ok(&[self.call("refund")]);
        assert_eq!((self.has(self.d.maker)[0], self.n.e.lamports(self.l), self.n.e.lamports(self.u)), (U_DEPOSIT, DEPOSIT, 0))
    }
}

/// Every combination of eleven principals, collaterals and repayments and four durations. An offer that can be
/// made can be cancelled in full. A loan that can begin ends in full, repaid or not. What nobody could ever
/// pay, because so much SOL does not exist, is refused, and the way back stays open.
fn all_amounts(side: u8, kind: u8) {
    let mut s = Exact::new(side, kind);
    let empty = s.save();
    let (maker, taker, payer) = (s.d.maker, s.d.taker, s.n.e.people()[2]);
    let (borrower, lender) = (s.d.borrower(), s.d.lender());
    let mut seen: BTreeMap<&str, u32> = BTreeMap::new();
    let mut hit = |what| *seen.entry(what).or_default() += 1;
    let mut turn = 0u64;
    for p in AMOUNTS {
        for c in AMOUNTS {
            for r in AMOUNTS {
                for t in SECONDS {
                    turn += 1;
                    s.back(&empty);
                    s.n.set(s.l, wallet(0));
                    s.n.set(s.u, token(s.l, 0));
                    s.n.e.time(NOW);
                    (s.d.p, s.d.c, s.d.r, s.d.t) = (p, c, r, t);
                    let Some(total) = p.checked_add(p.div_ceil(100)) else {
                        s.give(maker, SOL, u64::MAX, 0);
                        s.n.no(No::Code(108), &[s.call("create")]);
                        hit("refused: the fee does not fit");
                        continue;
                    };
                    let stake = |of: u8| if of == BORROWER { (1 - kind, c) } else { (kind, total) };
                    let one = |coin: u8, x: u64| if coin == SOL { [x, 0] } else { [0, x] };
                    // The offer.
                    let (coin, x) = stake(side);
                    if !s.give(maker, coin, x, DEPOSIT) {
                        s.n.no(No::Code(1), &[s.call("create")]);
                        hit("the maker cannot have so much SOL");
                        continue;
                    }
                    s.n.ok(&[s.call("create")]);
                    assert_eq!((s.has(maker), s.inside()), ([0, 0], one(coin, x)));
                    let open = s.save();
                    s.n.ok(&[s.call("cancel")]);
                    let [sols, coins] = one(coin, x);
                    s.settle(maker, sols, maker, coins, turn % 2 == 0);
                    hit("cancelled in full");
                    s.back(&open);
                    // The loan.
                    let (coin, x) = stake(1 - side);
                    s.give(taker, coin, x, 0);
                    if coin == SOL && x > u64::MAX - DEPOSIT {
                        s.n.send(&[s.call("accept")]).unwrap_err();
                        hit("the taker cannot have so much SOL");
                        continue; // it was cancelled above
                    }
                    // The borrower may be the taker, who then owns its collateral now.
                    let other_coin = one(coin, x);
                    let had = if borrower == taker { 0 } else { s.waits(borrower, if kind == SOL { p } else { 0 }) };
                    let least = s.has(taker);
                    assert_eq!(least, other_coin);
                    if borrower == taker && kind == SOL && p < WALLET {
                        s.n.set(taker, wallet(least[0] + 1_000_000_000))
                    }
                    let had = if borrower == taker { s.has(taker)[0] - other_coin[0] } else { had };
                    let fee = total - p;
                    let treasury_had = s.waits(TREASURY, if kind == SOL { fee } else { 0 });
                    s.n.ok(&[s.call("accept")]);
                    let [sols, coins] = one(kind, p);
                    assert_eq!(s.has(borrower), [had + sols, coins], "the principal {:?}", s.d);
                    let [sols, coins] = one(kind, fee);
                    assert_eq!(s.has(TREASURY), [treasury_had + sols, coins], "the fee {:?}", s.d);
                    if lender == taker {
                        assert_eq!(s.has(taker), [0, 0])
                    }
                    assert_eq!(s.inside(), one(1 - kind, c), "only the collateral stays {:?}", s.d);
                    let running = s.save();
                    // Not repaid.
                    let end = NOW + t as i64;
                    s.n.e.time(end - 1);
                    s.n.no(No::Code(107), &[s.call("claim")]);
                    s.n.e.time(end);
                    s.n.ok(&[s.call("claim")]);
                    let [sols, coins] = one(1 - kind, c);
                    // The SOL side of an unpaid loan and its USDC side, each to its receiver.
                    let (sol_to, usdc_to) = if kind == USDC { (lender, borrower) } else { (borrower, lender) };
                    s.settle(sol_to, sols, usdc_to, coins, turn % 2 == 1);
                    hit("not repaid, the lender has all of the collateral");
                    s.back(&running);
                    // Repaid, in time or late.
                    s.n.e.time(if turn % 3 == 0 { end + 1 } else { NOW });
                    s.give(payer, kind, r, 0);
                    if kind == SOL && r > u64::MAX - DEPOSIT {
                        s.n.send(&[s.call("repay")]).unwrap_err();
                        hit("nobody can have so much SOL to repay");
                        continue; // the lender could claim, as above
                    }
                    s.n.ok(&[s.call("repay")]);
                    assert_eq!(s.has(payer), [0, 0]);
                    let (sols, coins) = if kind == SOL { (r, c) } else { (c, r) };
                    let (sol_to, usdc_to) = if kind == SOL { (lender, borrower) } else { (borrower, lender) };
                    s.settle(sol_to, sols, usdc_to, coins, turn % 2 == 0);
                    hit("repaid, both have all of it")
                }
            }
        }
    }
    println!("side {side} kind {kind}: {seen:?}");
    // What must be impossible, counted by hand: P = 2^64 - 1 always; the largest P in SOL; C or R = 2^64 - 1 in SOL.
    let count = |what: &str| seen.get(what).copied().unwrap_or(0);
    let all = 11 * 11 * 11 * 4;
    assert_eq!(count("refused: the fee does not fit"), 484);
    let (no_maker, no_taker) = match (side, kind) {
        (0, 0) => (0, 484),
        (0, 1) => (440, 0),
        (1, 0) => (484, 0),
        _ => (0, 440),
    };
    assert_eq!((count("the maker cannot have so much SOL"), count("the taker cannot have so much SOL")), (no_maker, no_taker));
    assert_eq!(count("cancelled in full"), all - 484 - no_maker);
    let begun = all - 484 - no_maker - no_taker;
    assert_eq!(count("not repaid, the lender has all of the collateral"), begun);
    assert_eq!(count("nobody can have so much SOL to repay"), if kind == SOL { begun / 11 } else { 0 });
    assert_eq!(count("repaid, both have all of it"), begun - count("nobody can have so much SOL to repay"));
    report("all amounts", (59_000, 5_300))
}
#[test]
fn all_amounts_borrower_asks_for_sol() {
    all_amounts(BORROWER, SOL)
}
#[test]
fn all_amounts_borrower_asks_for_usdc() {
    all_amounts(BORROWER, USDC)
}
#[test]
fn all_amounts_lender_offers_sol() {
    all_amounts(LENDER, SOL)
}
#[test]
fn all_amounts_lender_offers_usdc() {
    all_amounts(LENDER, USDC)
}

/// By force, at the very last lamport that a number can hold (thirty times all the SOL there is): what fits goes
/// through and comes out exactly, one more is refused, and a loan that cannot be repaid is claimed.
#[test]
fn the_last_lamport_that_fits() {
    let most = u64::MAX - DEPOSIT;
    // SOL as collateral, as principal with its fee, as repayment, with and without stray SOL inside.
    for stray in [0, 1, 5_000_000_000] {
        for more in [0, 1] {
            let mut s = Exact::new(BORROWER, USDC);
            let (maker, taker, payer) = (s.d.maker, s.d.taker, s.n.e.people()[2]);
            s.n.set(s.u, token(s.l, 0));
            s.n.set(s.l, wallet(DEPOSIT + stray));
            s.d.c = most - stray + more;
            s.give(maker, SOL, s.d.c, 0);
            if more == 1 {
                s.n.send(&[s.call("create")]).unwrap_err();
            } else {
                s.n.ok(&[s.call("create")]);
                assert_eq!(s.n.e.lamports(s.l), u64::MAX);
                s.give(taker, USDC, s.d.p + s.d.fee(), 0);
                s.n.ok(&[s.call("accept")]);
                s.give(payer, USDC, s.d.r, 0);
                s.n.ok(&[s.call("repay")]);
                // The receiver can own at most what still fits; one lamport more and the payout waits.
                let room = u64::MAX - s.d.c;
                s.n.set(maker, wallet(room + 1));
                s.n.no(No::Code(108), &[s.d.pay(SOL, maker)]);
                s.n.set(maker, wallet(room));
                s.n.ok(&[s.d.pay(SOL, maker)]);
                assert_eq!(s.n.e.lamports(maker), u64::MAX)
            }
            // A repayment of SOL, into a loan with stray SOL.
            let mut s = Exact::new(BORROWER, SOL);
            s.n.set(s.u, token(s.l, 0));
            s.d.r = most - stray + more;
            s.give(maker, USDC, s.d.c, DEPOSIT);
            s.n.ok(&[s.call("create")]);
            s.give(taker, SOL, s.d.p + s.d.fee(), 0);
            s.n.ok(&[s.call("accept")]);
            s.n.set(s.l, Account { lamports: DEPOSIT + stray, ..s.n.get(s.l) });
            s.give(payer, SOL, s.d.r, 0);
            if more == 0 {
                s.n.ok(&[s.call("repay")]);
                s.n.set(taker, wallet(0));
                s.n.ok(&[s.d.pay(SOL, taker)]);
                assert_eq!(s.n.e.lamports(taker), s.d.r)
            } else {
                s.n.send(&[s.call("repay")]).unwrap_err();
                s.n.e.time(NOW + s.d.t as i64);
                s.n.ok(&[s.call("claim"), s.d.pay(USDC, taker)]);
                assert_eq!(s.has(taker)[1], s.d.c)
            }
            // The principal and its fee.
            let mut s = Exact::new(LENDER, SOL);
            s.n.set(s.u, token(s.l, 0));
            s.n.set(s.l, wallet(DEPOSIT + stray));
            let room = most - stray;
            s.d.p = (room - room / 101 - 2..=room).find(|p| (p + 1).checked_add((p + 1).div_ceil(100)).is_none_or(|x| x > room)).unwrap() + more;
            let total = s.d.p.checked_add(s.d.fee()).unwrap();
            assert_eq!(total > room, more == 1);
            s.give(maker, SOL, total, 0);
            if more == 0 {
                s.n.ok(&[s.call("create")]);
                assert!(u64::MAX - s.n.e.lamports(s.l) <= 1);
                s.n.ok(&[s.call("cancel")]);
                s.n.ok(&[s.d.pay(SOL, maker)]);
                assert_eq!(s.n.e.lamports(maker), total)
            } else {
                s.n.send(&[s.call("create")]).unwrap_err();
            }
        }
    }
    report("the last lamport", (36, 12))
}

/// The clock says something absurd: the smallest and the largest number, zero, negative. The deadline is always
/// that time plus T; if it does not fit, the accept is refused and the offer can be cancelled. The lender can
/// claim from exactly the deadline on, and the receipt shows the exact times.
#[test]
fn absurd_clocks() {
    const TIMES: [i64; 12] = [i64::MIN, i64::MIN + 1, -(1 << 40), -(1 << 31), -1, 0, 1, 1 << 31, 1 << 33, i64::MAX - u32::MAX as i64, i64::MAX - 1, i64::MAX];
    let (mut lives, mut late) = (0, 0);
    for (side, kind, end) in every_scene() {
        let mut s = Exact::new(side, kind);
        let start = s.save();
        for (i, began) in TIMES.into_iter().enumerate() {
            for t in SECONDS {
                for ended in TIMES {
                    s.back(&start);
                    s.n.set(s.u, token(s.l, 0));
                    s.d.t = t;
                    s.n.e.time(TIMES[(i + 5) % 12]); // the time of create means nothing
                    s.n.ok(&[s.call("create")]);
                    s.n.e.time(began);
                    let deadline = began.checked_add(t as i64);
                    if end != CANCELLED && deadline.is_none() {
                        s.n.no(No::Code(108), &[s.call("accept")]);
                        late += 1
                    }
                    let cancelled = end == CANCELLED || deadline.is_none();
                    if !cancelled {
                        s.n.ok(&[s.call("accept")])
                    }
                    let mut when = ended;
                    s.n.e.time(when);
                    let phase = if cancelled {
                        s.n.ok(&[s.call("cancel")]);
                        CANCELLED
                    } else if end == REPAID {
                        s.n.ok(&[s.call("repay")]);
                        REPAID
                    } else {
                        let deadline = deadline.unwrap();
                        if when < deadline {
                            s.n.no(No::Code(107), &[s.call("claim")]);
                            if let Some(before) = deadline.checked_sub(1) {
                                s.n.e.time(before);
                                s.n.no(No::Code(107), &[s.call("claim")])
                            }
                            when = deadline;
                            s.n.e.time(when)
                        }
                        s.n.ok(&[s.call("claim")]);
                        DEFAULTED
                    };
                    let is = s.n.e.state(&s.d);
                    let want = if cancelled { 0 } else { deadline.unwrap() };
                    assert_eq!((is[0], num(&is, 31) as i64, num(&is, 39) as i64), (phase, want, when));
                    let to = |coin: u8| match phase {
                        CANCELLED => s.d.maker,
                        REPAID if coin == kind => s.d.lender(),
                        REPAID => s.d.borrower(),
                        _ if coin == kind => s.d.borrower(),
                        _ => s.d.lender(),
                    };
                    let calls = [s.d.pay(SOL, to(SOL)), s.d.pay(USDC, to(USDC)), s.call("refund")];
                    for i in calls {
                        s.n.ok(&[i])
                    }
                    assert_eq!((s.n.e.lamports(s.l), s.n.e.lamports(s.u)), (DEPOSIT, 0));
                    lives += 1
                }
            }
        }
    }
    println!("{lives} lives, {late} accepts with a deadline that does not fit");
    assert_eq!((lives, late), (12 * 12 * 4 * 12, 8 * 12 * 5));
    report("absurd clocks", (38_688, 2500))
}

// ================================================================ (d) strange rents

/// The steps of a life at these prices of the rent, one price per step; afterwards three more refunds at the
/// first prices. Returns how many lamports somebody had to add.
#[track_caller]
fn rent_life(mut s: Story, sol_first: bool, rates: &[u64]) -> u64 {
    let steps = s.steps(sol_first);
    for (name, rate) in steps.iter().zip(rates) {
        s.run_at(name, *rate)
    }
    s.done();
    for rate in &rates[..3] {
        s.run_at("refund", *rate); // a lower price frees more for the maker, a higher one takes nothing
        s.done()
    }
    s.added
}
/// Every way in which the price can go up and down between three levels during one life, before every single
/// step. With large and with tiny amounts. Only the network's own rule ever stops a call, and then anybody
/// can add exactly the missing lamports.
fn every_way_of_the_rent(older: bool) {
    const LEVELS: [u64; 3] = [696, 2575, 6960];
    let (mut lives, mut helped, mut most) = (0, 0, 0);
    let mut base = Net::forced();
    if older {
        let mut f = LiteSVM::mainnet_feature_set();
        f.deactivate(&PRESENT_RENT_RULE);
        base.e.vm = base.e.vm.with_feature_set(f);
        base.older = true
    }
    for (side, kind, end) in every_scene() {
        let n = if end == CANCELLED { 6 } else { 7 };
        for way in 0..3usize.pow(n) {
            let rates: Vec<u64> = (0..n).map(|i| LEVELS[way / 3usize.pow(i) % 3]).collect();
            let mut s = Story::new(base.clone(), side, kind, end);
            if way % 5 == 0 {
                (s.d.p, s.d.c, s.d.r) = (100_000, 200_000, 300_000) // less than a deposit
            }
            let added = rent_life(s, way % 2 == 0, &rates);
            lives += 1;
            helped += (added > 0) as u32;
            most = most.max(added)
        }
    }
    println!("older rule {older}: {lives} lives, {helped} of them needed extra SOL for L, at most {most} lamports");
    assert_eq!(lives, 4 * 729 + 8 * 2187);
    assert!(helped > 1000);
    report("every way of the rent", (170_000, 1000))
}
#[test]
fn every_way_of_the_rent_under_the_present_rule() {
    every_way_of_the_rent(false)
}
#[test]
fn every_way_of_the_rent_under_the_older_rule() {
    every_way_of_the_rent(true)
}

/// Prices that no network has yet: almost nothing, and fifty times as much, changing before every step.
#[test]
fn wild_rents() {
    const LEVELS: [u64; 8] = [1, 696, 1322, 2575, 5080, 6333, 6960, 130_000];
    let mut x = 1u64;
    let mut helped = 0;
    for round in 0..250 {
        for (side, kind, end) in every_scene() {
            let rates: Vec<u64> = (0..7).map(|_| {
                x = x.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
                LEVELS[(x >> 60) as usize % 8]
            }).collect();
            let s = Story::new(Net::forced(), side, kind, end);
            helped += (rent_life(s, round % 2 == 0, &rates) > 0) as u32
        }
    }
    println!("3000 lives, {helped} needed extra SOL");
    assert!(helped > 300);
    report("wild rents", (25_000, 300))
}

/// Everything again on every network that the harness can be: the mainnet of today, the same with the older
/// rent rule, every future feature alone, and all of them together.
#[test]
fn every_set_of_network_features() {
    let env = |name: &str, default: &str| {
        let fixtures = "../artifacts/token-fixtures";
        std::fs::read(std::env::var(name).unwrap_or(format!("{fixtures}/{default}"))).unwrap()
    };
    let (token_code, ata_code) = (env("LOAN_TOKEN", "p-token-1.0.0.so"), env("LOAN_ATA", "spl_associated_token_account-1.1.1.so"));
    let base = Net::forced();
    let mut known = vec![MINT, TREASURY, a(TREASURY)];
    for k in [vec![base.e.issuer()], base.e.people()].concat() {
        known.extend([k, a(k)])
    }
    let future: Vec<K> = LiteSVM::mainnet_feature_set().inactive().iter().copied().collect();
    let sets = future.len() + 3;
    let (mut lives, mut no_token_program) = (0, vec![]);
    for set in 0..sets {
        let mut f = LiteSVM::mainnet_feature_set();
        match set {
            0 => (),
            1 => f.deactivate(&PRESENT_RENT_RULE),
            2 => future.iter().for_each(|k| f.activate(k, 0)),
            _ => f.activate(&future[set - 3], 0),
        }
        let mut vm = LiteSVM::default().with_feature_set(f).with_builtins().with_lamports(1_000_000_000_000_000);
        vm = vm.with_sysvars().with_feature_accounts();
        vm = vm.with_sigverify(false).with_blockhash_check(false).with_transaction_history(0);
        vm.add_program(PROGRAM, &code()).expect("the loan program itself must always load");
        if vm.add_program(TOKEN, &token_code).is_err() || vm.add_program(ATA, &ata_code).is_err() {
            // This network would run no program of the oldest format, so not even today's Token program.
            no_token_program.push(future[set - 3]);
            continue
        }
        for k in &known {
            vm.set_account(*k, base.get(*k)).unwrap()
        }
        let mut n = Net { e: Env { vm, keys: copy_keys(&base.e.keys) }, more: vec![], older: set == 1, real: false };
        n.e.time(NOW);
        for (side, kind, end) in every_scene() {
            for rates in [[2575; 7], [696, 6960, 2575, 696, 6960, 6960, 696], [6960, 696, 6960, 2575, 696, 6960, 2575]] {
                rent_life(Story::new(n.clone(), side, kind, end), lives % 2 == 0, &rates);
                lives += 1
            }
        }
    }
    println!("{sets} sets of features, {lives} lives. Not possible, because the Token program does not load: {no_token_program:?}");
    assert!(future.len() > 20 && no_token_program.len() <= 1 && lives == (sets - no_token_program.len()) * 36);
    report("features", (lives as u64 * 8, 90))
}

// ================================================================ (e) two mistakes at once

struct Mistake {
    /// The place in the account list; 100 and more: call data, clock, number of accounts.
    place: usize,
    what: String,
    /// The other address that stands there.
    other: Option<K>,
    change: Box<dyn Fn(&mut I)>,
    set: Option<(K, Account)>,
    now: Option<i64>,
}
/// Everything that is made wrong in one place of a call.
fn mistakes(n: &Net, d: &Deal, good: &I, pool: &[K]) -> Vec<Mistake> {
    let mut v = vec![];
    let mut add = |place, what: String, change: Box<dyn Fn(&mut I)>, set, now| {
        let other = what.strip_prefix("other ").map(K::from_str_const);
        v.push(Mistake { place, what, other, change, set, now })
    };
    let nothing = || -> Box<dyn Fn(&mut I)> { Box::new(|_| ()) };
    for j in 0..good.accounts.len() {
        let k = good.accounts[j].pubkey;
        for other in pool.iter().copied().filter(|o| *o != k) {
            add(j, format!("other {other}"), Box::new(move |i| i.accounts[j].pubkey = other), None, None)
        }
        add(j, "signer".into(), Box::new(move |i| i.accounts[j].is_signer ^= true), None, None);
        add(j, "writable".into(), Box::new(move |i| i.accounts[j].is_writable ^= true), None, None);
        let x = n.get(k);
        if x.executable {
            continue
        }
        let mut worlds = vec![("missing", wallet(0)), ("foreign", Account { owner: STAKE, ..x.clone() })];
        if is_token(&x) {
            let with = |at: usize, bytes: &[u8]| {
                let mut x = x.clone();
                x.data[at..at + bytes.len()].copy_from_slice(bytes);
                x
            };
            worlds.extend([("frozen", with(108, &[2])), ("given away", with(32, pool[0].as_ref())), ("another coin", with(0, pool[0].as_ref())), ("no coins", with(64, &[0; 8]))])
        } else {
            worlds.push(("poor", Account { lamports: 1_000_000, ..x.clone() }));
            worlds.push(("longer", Account { data: [&x.data[..], &[0]].concat(), ..x.clone() }))
        }
        for (what, x) in worlds {
            // A loan never holds less than it owes, and it is never shortened by half.
            if !(what == "poor" && x.owner == PROGRAM) {
                add(j, what.into(), nothing(), Some((k, x)), None)
            }
        }
    }
    let size = good.data.len();
    for (at, flip) in [(0, 1), (0, 2), (1, 1), (2, 1), (size / 2, 8), (size - 1, 1)] {
        if at < size {
            add(100, format!("data byte {at} xor {flip}"), Box::new(move |i| i.data[at] ^= flip), None, None)
        }
    }
    add(100, "data one longer".into(), Box::new(|i| i.data.push(0)), None, None);
    add(100, "data one shorter".into(), Box::new(move |i| i.data.truncate(size - 1)), None, None);
    for now in [NOW + d.t as i64 - 1, i64::MAX] {
        add(101, format!("clock {now}"), nothing(), None, Some(now))
    }
    let count = good.accounts.len();
    add(102, "one account less".into(), Box::new(move |i| i.accounts.truncate(count - 1)), None, None);
    let more = pool[0];
    add(102, "one account more".into(), Box::new(move |i| i.accounts.push(w(more))), None, None);
    v
}
/// A loan in this phase, and the calls that fit. Beside it: a loan of the same maker with the same terms in
/// another phase, one in the same phase, and a loan of two other people.
fn stage(side: u8, kind: u8, phase: u8, zero: bool) -> (Net, Deal, Vec<(&'static str, I)>, Vec<K>) {
    let mut n = Net::forced();
    let (mut d, p) = (n.e.deal(side, kind), n.e.people());
    if zero {
        (d.p, d.c, d.r) = (0, 0, 0)
    }
    let foreign = Deal { maker: p[2], taker: p[3], p: 700_000_001, ..d };
    let bring = |n: &mut Net, d: &Deal, phase: u8| {
        n.ok(&[prepare(n.e.issuer(), d.l())]);
        n.e.time(NOW);
        if phase > 0 {
            n.ok(&[d.create()])
        }
        if (2..5).contains(&phase) {
            n.ok(&[d.accept()])
        }
        n.e.time(NOW + d.t as i64);
        match phase {
            3 => n.ok(&[d.repay(d.borrower())]),
            4 => n.ok(&[d.claim()]),
            5 => n.ok(&[d.cancel()]),
            _ => (),
        }
    };
    let (same, elsewhere) = (Deal { id: 8, ..d }, Deal { id: 9, ..d });
    bring(&mut n, &same, phase);
    bring(&mut n, &elsewhere, if phase == 1 { 2 } else { 1 });
    bring(&mut n, &foreign, phase);
    bring(&mut n, &d, phase);
    let s = Story { end: phase, ..Story::of(n, d, phase, p[2]) };
    let names: &[&str] = match phase {
        0 => &["create"],
        1 => &["cancel", "accept"],
        2 => &["repay", "claim"],
        _ => &["pay SOL", "pay USDC", "refund"],
    };
    let calls = names.iter().map(|x| (*x, s.call(x))).collect();
    let mut pool = vec![p[3], d.maker, d.taker, TREASURY, same.l(), elsewhere.l(), foreign.l()];
    for i in 0..pool.len() {
        pool.push(a(pool[i]))
    }
    pool.extend([SYSTEM, TOKEN, MINT, K::new_from_array([3; 32])]);
    (s.n, d, calls, pool)
}
/// Why a call can work although one of its two mistakes alone is refused.
fn completes(good: &I, x: &Mistake, y: &Mistake) -> Option<&'static str> {
    let signed = good.data[0] < 5;
    let the_loan = if signed { 1 } else { 0 };
    let key = |m: &Mistake| good.accounts.get(m.place).map(|a| a.pubkey);
    Some(match (x.other, y.other) {
        _ if key(x) == key(y) => "the same account stands in both places",
        (Some(k), _) if Some(k) == key(y) => "the key that is wrong in one place stands in the other",
        (_, Some(k)) if Some(k) == key(x) => "the key that is wrong in one place stands in the other",
        (Some(_), Some(_)) if x.place == the_loan || y.place == the_loan => "another whole loan",
        (Some(_), Some(_)) if signed && x.place == 0 => "another person with its own account",
        (Some(_), None) if signed && x.place == 0 && y.what == "given away" => "the new owner of the account signs",
        _ if good.data[..] == [5, 1] && x.place == 1 && y.what == "no coins" => "nothing to pay, so nobody looks at the receiver",
        _ if good.data[0] == 0 && x.place == 0 && y.what == "poor" => "the deposit is already there, so the maker pays no SOL",
        (None, None) if x.what == "another coin" && y.what == "another coin" => "by force: both accounts hold the same other coin",
        _ => return None,
    })
}
/// Every pair of places of every call, each wrong in about 28 ways at the same time. The answer key explains
/// every single result, and the simple rules hold whenever a call goes through. If one of the two mistakes
/// alone is refused, both together are too, unless the second one completes the first: another whole loan,
/// or another person with its own account.
fn two_mistakes(side: u8, kind: u8, zero: bool) {
    let mut seen: BTreeMap<&str, [u64; 2]> = BTreeMap::new();
    let mut codes: BTreeMap<String, u64> = BTreeMap::new();
    let mut completed: BTreeMap<&str, u64> = BTreeMap::new();
    let (mut triples, mut random) = ([0u64; 2], 1u64);
    for phase in 0..=5 {
        let (mut n, d, calls, pool) = stage(side, kind, phase, zero);
        for (name, good) in calls {
            if name == "refund" {
                // Both payouts come first.
                let s = Story { end: phase, ..Story::of(n.clone(), d, phase, d.taker) };
                n.ok(&[s.call("pay SOL")]);
                n.ok(&[s.call("pay USDC")])
            }
            let list = mistakes(&n, &d, &good, &pool);
            let time = n.now();
            let go = |n: &mut Net, some: &[&Mistake]| {
                let mut call = good.clone();
                let mut old = vec![];
                for m in some {
                    (m.change)(&mut call);
                    if let Some((k, x)) = &m.set {
                        old.push((*k, n.get(*k)));
                        n.set(*k, x.clone())
                    }
                    if let Some(now) = m.now {
                        n.e.time(now)
                    }
                }
                // After an accepted call every account that it names is put back.
                let keys: BTreeSet<K> = call.accounts.iter().map(|m| m.pubkey).collect();
                let before: Vec<(K, Account)> = keys.iter().map(|k| (*k, n.get(*k))).collect();
                let r = n.send(&[call]);
                if r.is_ok() {
                    for (k, x) in before {
                        if n.get(k) != x {
                            n.set(k, x)
                        }
                    }
                }
                for (k, x) in old.into_iter().rev() {
                    n.set(k, x)
                }
                n.e.time(time);
                r
            };
            assert_eq!(go(&mut n, &[]), Ok(()), "{name} {phase}");
            let alone: Vec<bool> = list.iter().map(|m| go(&mut n, &[m]).is_ok()).collect();
            for (i, x) in list.iter().enumerate() {
                for (j, y) in list.iter().enumerate().skip(i + 1) {
                    if x.place == y.place {
                        continue
                    }
                    let r = go(&mut n, &[x, y]);
                    seen.entry(name).or_default()[r.is_err() as usize] += 1;
                    match r {
                        Ok(()) if !(alone[i] && alone[j]) => {
                            let why = completes(&good, x, y);
                            let why = why.unwrap_or_else(|| panic!("{name} phase {phase}: two mistakes work together: {} {}, {} {}", x.place, x.what, y.place, y.what));
                            *completed.entry(why).or_default() += 1
                        }
                        Ok(()) => (),
                        Err(No::Code(c)) if c > 100 => *codes.entry(c.to_string()).or_default() += 1,
                        Err(_) => *codes.entry("System, Token or network".into()).or_default() += 1,
                    }
                }
            }
            // Three at once, at random: only the answer key and the simple rules judge these.
            for _ in 0..10_000 {
                let mut pick = || {
                    random = random.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
                    &list[(random >> 33) as usize % list.len()]
                };
                let mut some = [pick(), pick(), pick()];
                some.sort_by_key(|m| m.place);
                if some[0].place != some[1].place && some[1].place != some[2].place {
                    triples[go(&mut n, &some).is_err() as usize] += 1
                }
            }
        }
    }
    println!("side {side} kind {kind}: pairs accepted and refused {seen:?}\nthree at once {triples:?}\nrefused with {codes:?}\nworked together {completed:#?}");
    assert_eq!(seen.len(), 8);
    assert!(seen.values().map(|x| x[0] + x[1]).sum::<u64>() > 50_000 && triples[0] > 200 && triples[1] > 30_000);
    for code in ["101", "102", "103", "104", "105", "106", "107", "108", "109", "System, Token or network"] {
        assert!(codes.contains_key(code), "never refused with {code}")
    }
    report("two mistakes", (1900, 85_000))
}
#[test]
fn two_mistakes_borrower_asks_for_sol() {
    two_mistakes(BORROWER, SOL, false);
    two_mistakes(BORROWER, SOL, true)
}
#[test]
fn two_mistakes_borrower_asks_for_usdc() {
    two_mistakes(BORROWER, USDC, false);
    two_mistakes(BORROWER, USDC, true)
}
#[test]
fn two_mistakes_lender_offers_sol() {
    two_mistakes(LENDER, SOL, false);
    two_mistakes(LENDER, SOL, true)
}
#[test]
fn two_mistakes_lender_offers_usdc() {
    two_mistakes(LENDER, USDC, false);
    two_mistakes(LENDER, USDC, true)
}
