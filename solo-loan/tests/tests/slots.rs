//! Every slot of every account list, exhaustive and always the same.
//!
//! In every state of a loan all eight calls are made. The ones that fit must work; then exactly one thing
//! is made wrong. The independent answer key (`model.rs`) decides every single result, and
//! `only_the_right_people` checks once more who has less and who has more. After each call the network is
//! put back, so every fault meets the same loan.
use litesvm::LiteSVM;
use solana_account::Account;
use solana_instruction::Instruction as I;
use solana_transaction::{Message, Transaction, TransactionError};
use solo_loan_tests::model::{self, Acct, Call, Config, Data, Key, Outcome, Slot, Source, World};
use solo_loan_tests::*;
use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap};

const fn key(n: u8) -> K {
    K::new_from_array([n; 32])
}
/// Two parties, the two of another loan, a stranger who repays, and the payer of the network fee.
const PEOPLE: [K; 5] = [key(101), key(102), key(103), key(104), key(105)];
const PAYER: K = key(106);
/// Nobody was ever here; and an account of an unknown program.
const MISSING: K = key(107);
const FOREIGN: K = key(108);
const START: u64 = 20_000_000_000;
/// The rent minimum of L.
const DEPOSIT: u64 = 661_775;
/// All USDC together always fits in u64, and p-token relies on it: it adds without a check.
const MOST_USDC: u64 = u64::MAX / 2;
const NAMES: [&str; 8] = ["create", "cancel", "accept", "repay", "claim", "pay SOL", "pay USDC", "refund"];
const SHAPES: [(u8, u8); 4] = [(0, 0), (0, 1), (1, 0), (1, 1)];

// ---------------------------------------------------------------- the answer key's view

thread_local! {
    static ATAS: RefCell<HashMap<Key, Key>> = RefCell::default();
    static LOANS: RefCell<HashMap<(Key, u64), (Key, u8)>> = RefCell::default();
}
fn ata_of(k: &Key) -> Key {
    ATAS.with_borrow_mut(|m| *m.entry(*k).or_insert_with(|| at(K::new_from_array(*k)).to_bytes()))
}
fn loan_of(k: &Key, id: u64) -> (Key, u8) {
    let find = || K::find_program_address(&[b"loan", k, &id.to_le_bytes()], &PROGRAM);
    LOANS.with_borrow_mut(|m| *m.entry((*k, id)).or_insert_with(|| (find().0.to_bytes(), find().1)))
}
/// The four keys that differ from `k` in one bit, each in another 8 bytes: programs compare keys in such pieces.
fn near_keys(k: K) -> [K; 4] {
    [0, 100, 150, 255].map(|bit| {
        let mut k = k.to_bytes();
        k[bit / 8] ^= 1 << (bit % 8);
        K::new_from_array(k)
    })
}
/// `at`, remembered.
fn a(k: K) -> K {
    K::new_from_array(ata_of(&k.to_bytes()))
}
fn num(d: &[u8], i: usize) -> u64 {
    u64::from_le_bytes(d[i..i + 8].try_into().unwrap())
}
fn key_in(d: &[u8], i: usize) -> K {
    K::new_from_array(d[i..i + 32].try_into().unwrap())
}
/// A token account as the Token program writes it.
fn token(holder: K, amount: u64) -> Account {
    let mut data = vec![0; 165];
    data[..32].copy_from_slice(MINT.as_ref());
    data[32..64].copy_from_slice(holder.as_ref());
    data[64..72].copy_from_slice(&amount.to_le_bytes());
    data[108] = 1;
    Account { lamports: 754_475, owner: TOKEN, data, ..Default::default() }
}
fn is_token(x: &Account) -> bool {
    x.owner == TOKEN && x.data.len() == 165 && x.data[108] != 0
}
fn view(x: Account) -> Acct {
    let data = if x.data.is_empty() {
        Data::Empty
    } else if is_token(&x) {
        let d = &x.data;
        Data::Token(model::Token {
            mint: key_in(d, 0).to_bytes(),
            holder: key_in(d, 32).to_bytes(),
            amount: num(d, 64),
            frozen: d[108] == 2,
            delegate: (d[72] == 1).then(|| (key_in(d, 76).to_bytes(), num(d, 121))),
            close_authority: (d[129] == 1).then(|| key_in(d, 133).to_bytes()),
        })
    } else {
        Data::Raw(x.data)
    };
    Acct { lamports: x.lamports, owner: x.owner.to_bytes(), executable: x.executable, data }
}

// ---------------------------------------------------------------- one state of a loan

#[derive(Clone, Copy, Debug, PartialEq)]
enum Twist {
    Plain,
    TakerIsMaker,
    MakerIsTreasury,
    TakerIsTreasury,
    LenderRepays,
    /// P, C, R and T are zero: U stays empty.
    Zero,
    /// Only one amount is zero.
    NoPrincipal,
    NoCollateral,
    NoRepayment,
    /// The wallets of the parties are programs, from the moment that they need no SOL of their own.
    Programs,
}
use Twist::*;
const TWISTS: [Twist; 10] =
    [Plain, TakerIsMaker, MakerIsTreasury, TakerIsTreasury, LenderRepays, Zero, NoPrincipal, NoCollateral, NoRepayment, Programs];

/// What was already paid when the call comes.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Paid {
    Nothing,
    Sol,
    Usdc,
    Both,
    /// Everything, and later somebody made U again and sent 5 USDC to it and SOL to L.
    Again,
}
use Paid::*;
const PAID: [Paid; 5] = [Nothing, Sol, Usdc, Both, Again];

#[derive(Default)]
struct Count {
    /// By action and kind of fault: accepted, refused.
    seen: BTreeMap<(&'static str, &'static str), (u64, u64)>,
    why: BTreeMap<String, u64>,
    /// Every result that the answer key does not explain.
    wrong: Vec<String>,
}

impl Count {
    fn add(&mut self, name: &'static str, kind: &'static str, r: Result<(), String>) {
        let x = self.seen.entry((name, kind)).or_default();
        match r {
            Ok(()) => x.0 += 1,
            Err(why) if why.starts_with("WRONG") => self.wrong.push(why),
            Err(why) => {
                x.1 += 1;
                *self.why.entry(why).or_default() += 1;
            }
        }
    }
    fn total(&self) -> u64 {
        self.seen.values().map(|x| x.0 + x.1).sum()
    }
    /// The table of results. Fails if one of them has no explanation.
    fn print(&self) {
        println!("\n{} faults (accepted, refused)", self.total());
        for (x, y) in &self.seen {
            println!("{:10} {:14} {:7} {:7}", x.0, x.1, y.0, y.1)
        }
        println!("refused {:#?}", self.why);
        for x in self.wrong.iter().take(5) {
            println!("{x}\n")
        }
        let titles: Vec<_> = self.wrong.iter().take(30).map(|x| x.lines().next().unwrap()).collect();
        assert!(self.wrong.is_empty(), "{} results without an explanation:\n{}", self.wrong.len(), titles.join("\n"))
    }
}

struct Scene {
    vm: LiteSVM,
    now: i64,
    c: Config,
    name: String,
    d: Deal,
    payer: K,
    phase: u8,
    paid: Paid,
    pool: Vec<K>,
}

fn base() -> LiteSVM {
    thread_local!(static BASE: LiteSVM = {
        // Signatures are not checked, so that the treasury and every other account can be a signer.
        let mut vm = Env::new().vm.with_sigverify(false).with_blockhash_check(false).with_transaction_history(0);
        vm.set_account(PAYER, Account { lamports: 1_000_000_000_000_000, ..Default::default() }).unwrap();
        for k in PEOPLE.into_iter().chain([TREASURY]) {
            vm.set_account(k, Account { lamports: START, ..Default::default() }).unwrap();
            vm.set_account(at(k), token(k, START)).unwrap();
        }
        vm.set_account(FOREIGN, Account { lamports: START, owner: key(109), data: vec![7; 40], ..Default::default() }).unwrap();
        vm
    });
    BASE.with(|b| b.clone())
}

fn receiver(d: &Deal, phase: u8, coin: u8) -> K {
    match (phase, coin == d.kind) {
        (3, true) | (4, false) => d.lender(),
        (3, false) | (4, true) => d.borrower(),
        _ => d.maker,
    }
}
/// The eight calls as an app makes them.
fn calls(d: &Deal, phase: u8, payer: K) -> [I; 8] {
    let pay = |coin| d.pay(coin, receiver(d, phase, coin));
    [d.create(), d.cancel(), d.accept(), d.repay(payer), d.claim(), pay(SOL), pay(USDC), d.refund()]
}

impl Scene {
    fn new(side: u8, kind: u8, twist: Twist, phase: u8, paid: Paid) -> Self {
        let [x, y, other_maker, other_taker, stranger] = PEOPLE;
        let maker = if twist == MakerIsTreasury { TREASURY } else { x };
        let taker = match twist {
            TakerIsMaker => maker,
            TakerIsTreasury => TREASURY,
            _ => y,
        };
        let mut d = Deal { maker, taker, side, kind, p: 1_000_000_001, c: 2_000_000_003, r: 1_100_000_007, t: 1000, id: 7 };
        match twist {
            Zero => (d.p, d.c, d.r, d.t) = (0, 0, 0, 0),
            NoPrincipal => d.p = 0,
            NoCollateral => (d.p, d.c) = (1_000_000_000, 0), // here the fee has nothing to round
            NoRepayment => d.r = 0,
            _ => {}
        }
        // A loan of two others with other terms, and one more loan of the same maker with the same terms.
        let foreign = Deal { maker: other_maker, taker: other_taker, p: 700_000_001, c: 900_000_000, r: 800_000_000, ..d };
        let deals = [d, foreign, Deal { id: 8, ..d }];
        let mut pool = PEOPLE.to_vec();
        pool.push(TREASURY);
        pool.extend(deals.map(|d| d.l()));
        for i in 0..pool.len() {
            pool.push(a(pool[i]))
        }
        pool.extend([MISSING, a(MISSING), FOREIGN, MINT, SYSTEM, TOKEN, ATA, PROGRAM]);
        let c = Config {
            program: PROGRAM.to_bytes(),
            system: SYSTEM.to_bytes(),
            token: TOKEN.to_bytes(),
            mint: MINT.to_bytes(),
            treasury: TREASURY.to_bytes(),
            ata: ata_of,
            loan: loan_of,
        };
        let payer = if twist == LenderRepays { d.lender() } else { stranger };
        let name = format!("{side}{kind} {twist:?} phase {phase} paid {paid:?}");
        let mut s = Self { vm: base(), now: NOW, c, name, d, payer, phase, paid, pool };
        s.clock(NOW);
        for d in deals {
            s.set(at(d.l()), token(d.l(), 0));
            if phase > 0 {
                s.must(&d.create())
            }
            if matches!(phase, 2..=4) {
                s.must(&d.accept())
            }
        }
        if phase > 1 {
            s.clock(NOW + d.t as i64)
        }
        for d in deals {
            match phase {
                3 => s.must(&d.repay(stranger)),
                4 => s.must(&d.claim()),
                5 => s.must(&d.cancel()),
                _ => {}
            }
            if matches!(paid, Sol | Both | Again) {
                s.must(&d.pay(SOL, receiver(&d, phase, SOL)))
            }
            if matches!(paid, Usdc | Both | Again) {
                s.must(&d.pay(USDC, receiver(&d, phase, USDC)))
            }
            if paid == Again {
                s.must(&d.refund());
                s.stray(&d)
            }
        }
        if twist == Programs {
            let code = std::fs::read(std::env::var("LOAN_PROGRAM").unwrap_or("../program/target/deploy/solo_loan.so".into())).unwrap();
            // The taker still has to pay while the offer is open.
            for k in if phase == 1 { vec![d.maker] } else { vec![d.maker, d.taker] } {
                let lamports = s.vm.get_balance(&k).unwrap();
                s.vm.add_program(k, &code).unwrap();
                let program = s.vm.get_account(&k).unwrap();
                s.set(k, Account { lamports, ..program });
            }
        }
        s
    }
    /// Money that was sent to the loan by mistake.
    fn stray(&mut self, d: &Deal) {
        let (l, u) = (d.l(), a(d.l()));
        let mut x = self.vm.get_account(&l).unwrap();
        x.lamports += 1_000_000;
        self.set(l, x);
        let inside = self.vm.get_account(&u).filter(is_token).map_or(0, |x| num(&x.data, 64));
        self.set(u, token(l, inside + 5));
    }
    fn clock(&mut self, now: i64) {
        self.now = now;
        let mut c = self.vm.get_sysvar::<solana_clock::Clock>();
        c.unix_timestamp = now;
        self.vm.set_sysvar(&c);
    }
    fn set(&mut self, k: K, x: Account) {
        self.vm.set_account(k, x).unwrap()
    }
    /// Sends one call; a refusal comes with its log.
    fn send(&mut self, i: &I) -> Result<(), (TransactionError, Vec<String>)> {
        self.vm.expire_blockhash();
        let tx = Transaction::new_unsigned(Message::new(std::slice::from_ref(i), Some(&PAYER)));
        self.vm.send_transaction(tx).map(|_| ()).map_err(|e| (e.err, e.meta.logs))
    }
    #[track_caller]
    fn must(&mut self, i: &I) {
        let r = self.send(i);
        assert!(r.is_ok(), "{}: the way to this state is refused: {r:?}", self.name)
    }
    fn calls(&self) -> [I; 8] {
        calls(&self.d, self.phase, self.payer)
    }
    /// Which of them fit the state, straight from the action table of the design.
    fn fits(&self, call: usize) -> bool {
        let d = &self.d;
        let end = self.phase > 2;
        let sol_was_owed = match self.phase {
            3 => if d.kind == SOL { d.r } else { d.c },
            4 => if d.kind == SOL { 0 } else { d.c },
            _ => match (d.side, d.kind) {
                (0, 1) => d.c,
                (1, 0) => d.p + d.fee(),
                _ => 0,
            },
        } > 0;
        match call {
            0 => self.phase == 0,
            1 | 2 => self.phase == 1,
            3 | 4 => self.phase == 2,
            5 => end,
            6 => end && matches!(self.paid, Nothing | Sol | Again),
            _ => end && (matches!(self.paid, Both | Again) || (self.paid == Usdc && !sol_was_owed)),
        }
    }

    /// The slots that a call which fits does not use, from the account lists of the design: any account may stand there.
    fn unused(&self, call: usize, slot: usize) -> bool {
        let d = &self.d;
        let (coin, amount) = match (call, d.side) {
            (0, 0) | (2, 1) => (1 - d.kind, d.c),
            (0, _) | (2, _) => (d.kind, d.p + d.fee()),
            _ => (d.kind, d.r),
        };
        let (sol_in, usdc_in) = (coin == SOL && amount > 0, coin == USDC && amount > 0);
        let inside = |k: K, at: usize| num(&self.vm.get_account(&k).unwrap().data, at);
        match (call, slot) {
            (0 | 2 | 3, 3) | (0 | 3, 5) => !usdc_in,
            (2, 4 | 5) => d.p == 0,
            (2, 6) | (3, 4) => !sol_in,
            (2, 7) => !usdc_in && (d.kind == SOL || d.p == 0),
            (5, 1) => inside(d.l(), 120) == 0,
            (6, 1) => inside(a(d.l()), 64) == 0,
            _ => false,
        }
    }
    /// Another account in a slot that is used works only where the design says so: anybody may accept or repay with SOL
    /// of its own; money may come from a second USDC account of the payer (the copy at a twin address); and the other
    /// loan of the same maker, or a perfect copy that only create could write, is as good as this one.
    fn as_good(&self, call: usize, slot: usize, other: K) -> bool {
        let copy = !self.pool.contains(&other);
        match (call, slot) {
            (2 | 3, 0) => self.unused(call, 3),
            (0 | 2 | 3, 3) => copy,
            (5, 0) if self.unused(5, 1) => true, // nothing to pay, here and in the other loans
            (1 | 4, 1) | (5 | 7, 0) => copy || other == Deal { id: 8, ..self.d }.l(),
            _ => false,
        }
    }

    // ------------------------------------------------------------ the judge

    fn world(&self, keys: &[K]) -> World {
        let accts = keys.iter().filter_map(|k| Some((k.to_bytes(), view(self.vm.get_account(k)?)))).filter(|(_, x)| x.lamports > 0).collect();
        World { now: self.now, rent_per_byte: 2575, accts }
    }
    /// Makes one call after `changes`, judges it and puts everything back. Returns whether it was accepted, and why not.
    fn judge(&mut self, label: &str, i: &I, changes: &[(K, Account)]) -> Result<(), String> {
        let mut keys: Vec<K> = i.accounts.iter().map(|m| m.pubkey).chain(changes.iter().map(|c| c.0)).collect();
        keys.sort();
        keys.dedup();
        let original: Vec<_> = keys.iter().map(|k| self.vm.get_account(k)).collect();
        for (k, x) in changes {
            self.set(*k, x.clone())
        }
        let before = self.world(&keys);
        // The network itself never lets these two be written.
        let slot = |m: &solana_instruction::AccountMeta| Slot { key: m.pubkey.to_bytes(), signer: m.is_signer, writable: m.is_writable && m.pubkey != SYSTEM && m.pubkey != PROGRAM };
        let call = Call { slots: i.accounts.iter().map(slot).collect(), data: i.data.clone(), by_cpi: false };
        let v = model::verdict(&self.c, &before, &call, true);
        let want = model::step(&self.c, &before, &call);
        let got = self.send(i);
        let after = self.world(&keys);
        for (k, x) in keys.iter().zip(original) {
            if self.vm.get_account(k) != x {
                self.set(*k, x.unwrap_or_default())
            }
        }
        let wrong = |why: &str| -> Result<(), String> {
            let said = match &want { Outcome::Accept(_) => "accept".into(), x => format!("{x:?}") };
            let slots: Vec<_> = i.accounts.iter().map(|m| format!("{} signer {} writable {}: {:?}", m.pubkey, m.is_signer, m.is_writable, before.accts.get(&m.pubkey.to_bytes()))).collect();
            Err(format!("WRONG {} / {label}: {why}\ndata {:?}\nprogram {got:?}\nanswer key {said}, outside {:?}, unmarked {}\n{}", self.name, i.data, v.outside, v.unmarked, slots.join("\n")))
        };
        let (e, log) = match &got {
            Ok(()) => {
                if let Err(e) = only_the_right_people(&before, &after, &call) {
                    return wrong(&e);
                }
                return match &want {
                    Outcome::Accept(w) if *w == after => Ok(()),
                    Outcome::Accept(w) => wrong(&format!("a different result\nwanted {:?}\ngot    {:?}", w.accts, after.accts)),
                    // The answer key gives no result for it, only the rules above count.
                    _ if impossible(&before, &call) => Ok(()),
                    _ => wrong("accepted, but the answer key refuses"),
                };
            }
            Err((e, log)) => (e, log),
        };
        if before != after {
            return wrong("refused, but something changed");
        }
        let code = match e {
            TransactionError::InstructionError(_, x) => format!("{x:?}").strip_prefix("Custom(").map_or(0, |c| c.trim_end_matches(')').parse().unwrap()),
            TransactionError::InsufficientFundsForRent { .. } => 0,
            _ => return wrong("the test itself sent a bad transaction"),
        };
        // With a changed bump the seeds may be no address at all; the network then stops the call. Every other stop is a panic.
        if format!("{e:?}").contains("ProgramFailedToComplete") && !log.iter().any(|x| x.contains("Could not create program address with signer seeds")) {
            return wrong("the program panicked");
        }
        let by = |from: Source| v.outside.iter().any(|(s, _)| *s == from);
        let cannot_exist = v.outside.iter().any(|(_, why)| matches!(*why, "not enough SOL" | "more SOL than can exist"));
        if impossible(&before, &call) {
            return Err("a record that the design does not explain".into());
        }
        // At ATA(L) the Token program never leaves anything but a complete token account.
        let u = call.slots.iter().find(|s| s.key == ata_of(&loan_key(&call))).and_then(|s| before.accts.get(&s.key));
        let odd_u = u.is_some_and(|x| x.owner == TOKEN.to_bytes() && !matches!(x.data, Data::Token(_)));
        match &want {
            Outcome::Refuse(codes) if codes.contains(&code) => Err(code.to_string()),
            // The program's own direct credit does its own arithmetic: L with less than it owes, or a receiver near 2^64.
            _ if code == 108 && cannot_exist => Err("108 for SOL that cannot exist".into()),
            // Create asks for more than the owner of U, and only the Token program sees that U is all zeros at a payout.
            _ if odd_u && (call.data[0] == 0 && code == 109 || call.data[..] == [5, 1] && code < 101) => Err("a U that cannot exist".into()),
            _ if (101..=109).contains(&code) => wrong("a code that the answer key does not know"),
            Outcome::Refuse(codes) if by(Source::Program) => Err(if codes.is_empty() { "System or Token program" } else { "System or Token program, before our own check" }.into()),
            Outcome::Refuse(_) | Outcome::Runtime(_) if by(Source::Network) => Err("network".into()),
            Outcome::Accept(_) if v.unmarked => Err("not marked writable, though nothing changes".into()),
            Outcome::Accept(_) if matches!(call.data[..], [2, ..] | [5, 1]) && !signs(&before, &call) => Err("the seeds of the record do not give L".into()),
            _ => wrong("refused for a reason that the answer key does not know"),
        }
    }
}

/// The loan of a call comes second where somebody signs, and first in payouts and refunds.
fn loan_key(call: &Call) -> Key {
    call.slots.get(if call.data.first().is_some_and(|x| *x < 5) { 1 } else { 0 }).map_or([0; 32], |s| s.key)
}
fn record(w: &World, call: &Call) -> Option<Vec<u8>> {
    match w.accts.get(&loan_key(call))? {
        Acct { owner, data: Data::Raw(d), .. } if *owner == PROGRAM.to_bytes() && d.len() == LEN => Some(d.clone()),
        _ => None,
    }
}
/// Side or kind above 1, or a cancelled offer with two different people. The design does not say what these mean.
fn impossible(w: &World, call: &Call) -> bool {
    call.data.first().is_some_and(|x| *x > 0) && record(w, call).is_some_and(|s| s[1] > 1 || s[2] > 1 || (s[0] == 5 && s[47..79] != s[79..111]))
}
/// Whether maker, id and bump of the record are the seeds of L, so that L can sign.
fn signs(w: &World, call: &Call) -> bool {
    let s = record(w, call).unwrap();
    let maker = key_in(&s, if s[1] == 0 { 47 } else { 79 });
    loan_of(&maker.to_bytes(), num(&s, 111)) == (loan_key(call), s[119])
}

/// The two questions in the simplest words, without the answer key. Whoever has less signed this call, or is
/// this loan. Whoever has more is this loan, somebody in its record, or the treasury. Nothing is lost
/// and no payout is made in part.
fn only_the_right_people(before: &World, after: &World, call: &Call) -> Result<(), String> {
    let l = loan_key(call);
    let u = ata_of(&l);
    let s = record(after, call).ok_or("accepted without a loan")?;
    let usdc = |w: &World, k: &Key| match w.accts.get(k) {
        Some(Acct { data: Data::Token(t), .. }) => t.amount as i128,
        _ => 0,
    };
    let sol = |w: &World, k: &Key| w.accts.get(k).map_or(0, |x| x.lamports as i128);
    let signed = |k: &Key| call.slots.iter().any(|x| x.key == *k && x.signer);
    let may_get = [key_in(&s, 47).to_bytes(), key_in(&s, 79).to_bytes(), TREASURY.to_bytes()];
    let mut sums = (0, 0);
    let mut gains = (vec![], vec![]);
    for k in call.slots.iter().map(|x| x.key).collect::<std::collections::BTreeSet<_>>() {
        let (more_sol, more_usdc) = (sol(after, &k) - sol(before, &k), usdc(after, &k) - usdc(before, &k));
        sums = (sums.0 + more_sol, sums.1 + more_usdc);
        let name = K::new_from_array(k);
        if more_sol < 0 && k != l && k != u && !signed(&k) {
            return Err(format!("SOL left {name}, which did not sign"));
        }
        if more_sol > 0 && k != l {
            if !may_get.contains(&k) {
                return Err(format!("SOL went to {name}"));
            }
            gains.0.push(more_sol)
        }
        if more_usdc != 0 && k != u {
            let Some(Acct { data: Data::Token(t), .. }) = before.accts.get(&k) else { return Err("not a token account".into()) };
            if more_usdc < 0 && !signed(&t.holder) && !t.delegate.is_some_and(|d| signed(&d.0)) {
                return Err(format!("USDC left {name} without a signature"));
            }
            if more_usdc > 0 {
                if !may_get.iter().any(|x| ata_of(x) == k && t.holder == *x) {
                    return Err(format!("USDC went to {name}"));
                }
                gains.1.push(more_usdc)
            }
        }
    }
    if sums != (0, 0) {
        return Err(format!("money appeared or vanished: {sums:?}"));
    }
    let old = record(before, call);
    let all = |x: u64| if x == 0 { vec![] } else { vec![x as i128] };
    match call.data[..] {
        [5, 0] if gains != (all(num(&old.unwrap(), 120)), vec![]) || num(&s, 120) != 0 => Err("not exactly the SOL that was owed".into()),
        [5, 1] if gains != (vec![], all(usdc(before, &u) as u64)) || s[128] != 1 || after.accts.contains_key(&u) => Err("not all USDC, or U is still there".into()),
        [2, ..] if !may_get[..2].contains(&may_get[2]) => {
            let (t, fee) = (may_get[2], num(&s, 3).div_ceil(100) as i128);
            let got = sol(after, &t) - sol(before, &t) + usdc(after, &ata_of(&t)) - usdc(before, &ata_of(&t));
            if got == fee { Ok(()) } else { Err(format!("the treasury got {got}, not {fee}")) }
        }
        [1] | [4] if !gains.0.is_empty() || !gains.1.is_empty() => Err("cancel or claim moved money".into()),
        _ => Ok(()),
    }
}

// ---------------------------------------------------------------- one thing wrong

struct Fault {
    kind: &'static str,
    slot: usize,
    what: String,
    call: I,
    changes: Vec<(K, Account)>,
    now: i64,
}

/// Other contents for the same address: owner, length, SOL, and all that a token account can say.
fn contents(x: Option<Account>, d: &Deal, signer: K) -> Vec<(String, Account)> {
    let mut v = vec![];
    if x.is_some() {
        v.push(("missing".into(), Account::default()))
    }
    let x = x.unwrap_or(Account { lamports: 5_000_000, ..Default::default() });
    let n = x.data.len();
    for owner in [SYSTEM, TOKEN, PROGRAM, FOREIGN].into_iter().chain(near_keys(x.owner)) {
        if owner != x.owner {
            v.push((format!("owner {owner}"), Account { owner, ..x.clone() }))
        }
    }
    let mut lens = vec![0, 1, n.saturating_sub(1), n + 1, LEN, 165];
    lens.sort();
    lens.dedup();
    for len in lens.into_iter().filter(|len| *len != n) {
        let mut data = x.data.clone();
        data.resize(len, 0);
        v.push((format!("length {len}"), Account { data, ..x.clone() }))
    }
    if n > 0 {
        v.push(("all zeros".into(), Account { data: vec![0; n], ..x.clone() }))
    }
    // A loan never holds less than its deposit and what it owes.
    let least = if x.owner == PROGRAM && n == LEN { DEPOSIT + num(&x.data, 120) - 1 } else { 0 };
    // Exactly enough, one less and one more, for every amount of this loan, with and without the deposit of L.
    let sums = [d.p, d.c, d.r, d.p + d.fee()];
    let near = |v: Vec<u64>, most: u64| {
        let mut v: Vec<u64> = v.into_iter().flat_map(|x| [x.saturating_sub(1), x, x + 1]).chain([most]).collect();
        v.sort();
        v.dedup();
        v
    };
    for lamports in near(sums.into_iter().flat_map(|x| [x, x + DEPOSIT]).collect(), u64::MAX).into_iter().filter(|x| *x > least) {
        v.push((format!("{lamports} lamports"), Account { lamports, ..x.clone() }))
    }
    if is_token(&x) {
        let holder = key_in(&x.data, 32);
        let mut change = |what: String, at: usize, bytes: &[u8], more: &[(usize, &[u8])]| {
            let mut data = x.data.clone();
            for (at, bytes) in [(at, bytes)].iter().chain(more) {
                data[*at..*at + bytes.len()].copy_from_slice(bytes)
            }
            v.push((what, Account { data, ..x.clone() }))
        };
        change("frozen".into(), 108, &[2], &[]);
        change("frozen and empty".into(), 108, &[2], &[(64, &[0; 8])]);
        change("another mint".into(), 0, FOREIGN.as_ref(), &[]);
        for other in [PEOPLE[3]].into_iter().chain(near_keys(holder)) {
            change(format!("holder {other}"), 32, other.as_ref(), &[]);
        }
        change("a stranger may close it".into(), 129, &[1, 0, 0, 0], &[(133, PEOPLE[3].as_ref())]);
        for amount in near(sums.to_vec(), MOST_USDC) {
            change(format!("{amount} USDC"), 64, &amount.to_le_bytes(), &[])
        }
        // The signer as an approved delegate, of somebody else and of itself.
        for owner in [PEOPLE[3], holder] {
            for limit in near(sums.to_vec(), MOST_USDC) {
                change(format!("{owner} lets the signer spend {limit}"), 72, &[1, 0, 0, 0], &[(76, signer.as_ref()), (121, &limit.to_le_bytes()), (32, owner.as_ref())])
            }
        }
    }
    v
}

fn faults(s: &Scene, good: &I) -> Vec<Fault> {
    let n = good.accounts.len();
    let mut v = vec![];
    let mut add = |kind, slot, what: String, change: &dyn Fn(&mut I), changes| {
        let mut call = good.clone();
        change(&mut call);
        v.push(Fault { kind, slot, what, call, changes, now: s.now })
    };
    for j in 0..n {
        let k = good.accounts[j].pubkey;
        let x = s.vm.get_account(&k);
        for other in s.pool.iter().filter(|o| **o != k) {
            add("other address", j, other.to_string(), &|i| i.accounts[j].pubkey = *other, vec![]);
        }
        // An address that differs in one bit and holds a perfect copy.
        for twin in near_keys(k) {
            let copy = x.clone().filter(|x| !x.executable).map(|x| (twin, x)).into_iter().collect();
            add("twin", j, twin.to_string(), &|i| i.accounts[j].pubkey = twin, copy);
        }
        if !x.as_ref().is_some_and(|x| x.executable) {
            for (what, x) in contents(x, &s.d, good.accounts[0].pubkey) {
                add("contents", j, what, &|_| {}, vec![(k, x)]);
            }
        }
        add("signer flag", j, String::new(), &|i| i.accounts[j].is_signer ^= true, vec![]);
        add("writable flag", j, String::new(), &|i| i.accounts[j].is_writable ^= true, vec![]);
        add("removed", j, String::new(), &|i| drop(i.accounts.remove(j)), vec![]);
        add("repeated", j, String::new(), &|i| i.accounts.insert(j, i.accounts[j].clone()), vec![]);
        for m in (j + 1..n).filter(|m| good.accounts[*m].pubkey != k) {
            add("swapped", j, format!("with {m}"), &|i| i.accounts.swap(j, m), vec![]);
        }
    }
    for at in 0..good.data.len() {
        for flip in [1, 128, 255 ^ good.data[at]].into_iter().filter(|x| *x > 0) {
            add("call data", 0, format!("byte {at} xor {flip}"), &|i| i.data[at] ^= flip, vec![]);
        }
    }
    add("call data", 0, "one byte less".into(), &|i| i.data.truncate(i.data.len() - 1), vec![]);
    add("call data", 0, "one byte more".into(), &|i| i.data.push(0), vec![]);
    // The dangerous one: a key of the maker itself as L. It signs, and its USDC account is ready.
    if good.data[0] == 0 {
        for own in near_keys(s.d.l()).into_iter().chain([MISSING, s.d.taker]) {
            let change = |i: &mut I| {
                i.accounts[1] = solo_loan_tests::s(own);
                i.accounts[2].pubkey = a(own)
            };
            add("own key as L", 1, own.to_string(), &change, vec![(a(own), token(own, 0))]);
        }
    }
    for other in &s.pool {
        add("added", n, other.to_string(), &|i| i.accounts.push(w(*other)), vec![]);
    }
    // Another time: around the deadline (which is now, in an active loan) and at the ends of the clock.
    for now in [s.now - 1, s.now + 1, i64::MIN, -1, i64::MAX - s.d.t as i64, i64::MAX] {
        v.push(Fault { kind: "clock", slot: 0, what: now.to_string(), call: good.clone(), changes: vec![], now })
    }
    v
}

fn all_states() -> impl Iterator<Item = (u8, Paid)> {
    [(0, Nothing), (1, Nothing), (2, Nothing)].into_iter().chain((3..=5).flat_map(|p| PAID.map(|x| (p, x))))
}

/// The correct call works in its state and in no other, and then with one wrong thing at a time.
#[test]
fn one_wrong_thing_in_every_slot() {
    let mut n = Count::default();
    let (mut good_calls, mut other_calls) = (0, 0);
    for (side, kind) in SHAPES {
        for twist in TWISTS {
            for (phase, paid) in all_states() {
                if twist == Programs && phase == 0 {
                    continue; // A program cannot pay the deposit.
                }
                let mut s = Scene::new(side, kind, twist, phase, paid);
                for (which, call) in s.calls().into_iter().enumerate() {
                    let name = NAMES[which];
                    let r = s.judge(name, &call, &[]);
                    assert_eq!(r.is_ok(), s.fits(which), "{}: {name}: {r:?}", s.name);
                    n.add(name, "nothing", r.clone()); // also a refusal must have the right reason
                    if r.is_err() {
                        other_calls += 1;
                        continue;
                    }
                    good_calls += 1;
                    for f in faults(&s, &call) {
                        let label = format!("{name}, slot {}, {} {}", f.slot, f.kind, f.what);
                        let now = s.now;
                        s.clock(f.now);
                        let r = s.judge(&label, &f.call, &f.changes);
                        s.clock(now);
                        // The same once more without the answer key: the account lists of the design.
                        if matches!(f.kind, "other address" | "twin") {
                            let other = f.call.accounts[f.slot].pubkey;
                            let allowed = if s.unused(which, f.slot) { r.is_ok() } else { r.is_err() || s.as_good(which, f.slot, other) };
                            assert!(allowed, "{}: {label}: {r:?}", s.name)
                        }
                        if matches!(f.kind, "removed" | "repeated" | "added" | "own key as L") {
                            assert_eq!(r, Err("102".into()), "{}: {label}", s.name)
                        }
                        if f.kind == "signer flag" {
                            let want = if which < 5 && f.slot == 0 { Err("103".into()) } else { Ok(()) };
                            assert_eq!(r, want, "{}: {label}", s.name)
                        }
                        // Time decides only two things: a claim before the deadline, and a deadline that does not fit.
                        if f.kind == "clock" {
                            let late = f.now.checked_add(s.d.t as i64).is_none();
                            let want = match which {
                                4 if f.now < now => Err("107".into()),
                                2 if late => Err("108".into()),
                                _ => Ok(()),
                            };
                            assert_eq!(r, want, "{}: {label}", s.name)
                        }
                        n.add(name, f.kind, r)
                    }
                }
            }
        }
    }
    n.print();
    println!("{good_calls} correct calls, {other_calls} calls in a wrong state");
    // A quiet run proves nothing.
    assert_eq!((good_calls, other_calls), (1452, 4276));
    for name in NAMES {
        for kind in ["nothing", "clock", "other address", "twin", "contents", "signer flag", "writable flag", "removed", "repeated", "swapped", "added", "call data"] {
            assert!(n.seen.contains_key(&(name, kind)), "never tried: {name}, {kind}")
        }
    }
    assert!(n.seen[&("create", "own key as L")].1 >= 144);
    for code in ["101", "102", "103", "104", "105", "106", "107", "108", "109", "network", "System or Token program"] {
        assert!(n.why.contains_key(code), "never refused with {code}")
    }
    assert!(n.total() > 370_000);
}

const FIELDS: [(usize, &str); 14] = [
    (0, "phase"), (1, "side"), (2, "kind"), (3, "principal"), (11, "collateral"), (19, "repayment"), (27, "duration"),
    (31, "deadline"), (39, "ended_at"), (47, "borrower"), (79, "lender"), (111, "id"), (119, "bump"), (120, "sol_owed"),
];
fn field(byte: usize) -> &'static str {
    if byte == 128 { "usdc_paid" } else { FIELDS.iter().rev().find(|f| f.0 <= byte).unwrap().1 }
}
/// The calls that fit a changed record, for the loan at `l`.
fn calls_of(r: &[u8], l: K, payer: K) -> [I; 8] {
    let (b, e) = (key_in(r, 47), key_in(r, 79));
    let (maker, taker) = if r[1] == 0 { (b, e) } else { (e, b) };
    let t = u32::from_le_bytes(r[27..31].try_into().unwrap());
    let d = Deal { maker, taker, side: r[1].min(1), kind: r[2].min(1), p: num(r, 3), c: num(r, 11), r: num(r, 19), t, id: num(r, 111) };
    let (derived, derived_u) = (d.l(), at(d.l()));
    calls(&d, r[0], payer).map(|mut i| {
        for m in &mut i.accounts {
            if m.pubkey == derived {
                m.pubkey = l
            } else if m.pubkey == derived_u {
                m.pubkey = a(l)
            }
        }
        if i.data[0] == 2 || i.data[0] == 3 {
            i.data[1..31].copy_from_slice(&r[1..31])
        }
        i
    })
}

/// Every byte of L takes many values, most of which no call can produce. A call then still pays only the people in
/// that record, exactly what the record says or nothing at all.
#[test]
fn every_byte_of_the_record() {
    let mut n = Count::default();
    let mut paid_to_new = [0; 2];
    for (side, kind) in SHAPES {
        for (phase, paid) in all_states().filter(|x| x.0 > 0) {
            let mut s = Scene::new(side, kind, Plain, phase, paid);
            let (d, l) = (s.d, s.d.l());
            if matches!(paid, Nothing | Sol) {
                s.stray(&d) // so that a small change of an amount could be paid
            }
            let good = s.vm.get_account(&l).unwrap();
            let usual = s.calls();
            for byte in 0..LEN {
                let old = good.data[byte];
                let mut values: Vec<u8> = if matches!(byte, 0..=2 | 119 | 128) {
                    (0..=255).collect()
                } else {
                    (0..8).map(|b| old ^ 1 << b).chain([0, 1, 127, 128, 255, old.wrapping_add(1), old.wrapping_sub(1)]).collect()
                };
                values.sort();
                values.dedup();
                for value in values.into_iter().filter(|v| *v != old) {
                    let mut x = good.clone();
                    x.data[byte] = value;
                    // A person that appears in the record gets a wallet and a USDC account, so that it could be paid.
                    let at = if byte < 79 { 47 } else { 79 };
                    let new = key_in(&x.data, at);
                    let person = matches!(byte, 47..=110);
                    let mut changes = vec![(l, x.clone())];
                    if person {
                        changes.extend([(new, Account { lamports: START, ..Default::default() }), (a(new), token(new, START))])
                    }
                    let mut list = usual.to_vec();
                    if matches!(byte, 0..=30 | 47..=110) {
                        list.extend(calls_of(&x.data, l, s.payer))
                    }
                    if person {
                        list.extend([d.pay(SOL, new), d.pay(USDC, new)])
                    }
                    let mut seen: Vec<I> = vec![];
                    list.retain(|i| {
                        let fresh = !seen.contains(i);
                        seen.push(i.clone());
                        fresh
                    });
                    for i in list {
                        let name = NAMES[i.data[0] as usize + (i.data[0] == 6 || i.data[..] == [5, 1]) as usize];
                        let r = s.judge(&format!("{name}, byte {byte} ({}) = {value}", field(byte)), &i, &changes);
                        if person && r.is_ok() && i.data[0] == 5 && [new, a(new)].contains(&i.accounts[1].pubkey) {
                            paid_to_new[i.data[1] as usize] += 1
                        }
                        assert!(r.is_err() || (1..=5).contains(&x.data[0]), "{}: {name} works in phase {}", s.name, x.data[0]);
                        n.add(name, field(byte), r)
                    }
                }
            }
        }
    }
    n.print();
    println!("payouts to a person that was written into the record: SOL {}, USDC {}", paid_to_new[0], paid_to_new[1]);
    for name in NAMES {
        for byte in 0..LEN {
            assert!(n.seen.contains_key(&(name, field(byte))), "never tried: {name}, {}", field(byte))
        }
    }
    for code in ["102", "105", "106", "107", "108", "109"] {
        assert!(n.why.contains_key(code), "never refused with {code}")
    }
    assert!(paid_to_new[0] > 40_000 && paid_to_new[1] > 8_000 && n.total() > 2_000_000);
}
