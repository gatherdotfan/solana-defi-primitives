//! Random and hostile lives of several loans at once. After every single call two questions are asked:
//!
//! 1. **Do only the right people get money?** The compiled program must do exactly what the
//!    independent answer key (`model.rs`) says, its bookkeeper must agree, and `only_the_right_people`
//!    checks it once more in the simplest possible way.
//! 2. **Is money ever locked?** After every trace, and at random moments inside it, `way_out`
//!    takes a copy of the network as it is. Before each call everybody but the one who acts or is
//!    paid breaks its own wallet and USDC account, and still every loan must pay out in full.
//!
//! A refusal is never simply believed: see `excused`.
//!
//! LOAN_TRACES, LOAN_STEPS and LOAN_SEED set the size; a failure prints the seed of its trace.
use litesvm::LiteSVM;
use solana_account::Account;
use solana_instruction::{AccountMeta, Instruction};
use solana_transaction::{Transaction, TransactionError};
use solo_loan_tests::model::{self, Acct, Call, Config, Data, History, Key, Outcome, Slot, Source, World};
use solo_loan_tests::*;
use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap};

const OTHER_PROGRAM: K = K::new_from_array([9; 32]);
const LOADER: K = K::from_str_const("NativeLoader1111111111111111111111111111111");

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    fn to(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    fn chance(&mut self, percent: usize) -> bool {
        self.to(100) < percent
    }
    fn of<T: Copy>(&mut self, v: &[T]) -> T {
        v[self.to(v.len())]
    }
    fn key(&mut self) -> K {
        let mut k = [0; 32];
        for c in k.chunks_mut(8) {
            c.copy_from_slice(&self.next().to_le_bytes())
        }
        K::new_from_array(k)
    }
    /// `wealth` is what everybody owns: with little or with much money, up to numbers of 57 bits.
    fn amount(&mut self, wealth: u64) -> u64 {
        match self.to(10) {
            0 => 0,
            1 => 1,
            2 => self.of(&[99, 100, 101, 329_599, 329_600]),
            3 if self.chance(20) => u64::MAX - self.to(3) as u64,
            4 if self.chance(20) => 18_264_103_043_276_783_777 + self.to(2) as u64,
            5 => self.next() % wealth,
            _ => self.next() % (wealth / 7),
        }
    }
}

thread_local! {
    static ATAS: RefCell<HashMap<Key, Key>> = RefCell::default();
    static LOANS: RefCell<HashMap<(Key, u64), (Key, u8)>> = RefCell::default();
}
fn ata_of(k: &Key) -> Key {
    ATAS.with_borrow_mut(|m| *m.entry(*k).or_insert_with(|| at(K::new_from_array(*k)).to_bytes()))
}
fn loan_of(k: &Key, id: u64) -> (Key, u8) {
    LOANS.with_borrow_mut(|m| {
        *m.entry((*k, id)).or_insert_with(|| {
            let (l, b) = K::find_program_address(&[b"loan", k, &id.to_le_bytes()], &PROGRAM);
            (l.to_bytes(), b)
        })
    })
}
fn config() -> Config {
    Config {
        program: PROGRAM.to_bytes(),
        system: SYSTEM.to_bytes(),
        token: TOKEN.to_bytes(),
        mint: MINT.to_bytes(),
        treasury: TREASURY.to_bytes(),
        ata: ata_of,
        loan: loan_of,
    }
}
fn a(k: K) -> K {
    K::new_from_array(ata_of(&k.to_bytes()))
}

/// A token account as the Token program writes it.
fn token_bytes(holder: K, amount: u64, frozen: bool) -> Vec<u8> {
    let mut d = vec![0; 165];
    d[..32].copy_from_slice(MINT.as_ref());
    d[32..64].copy_from_slice(holder.as_ref());
    d[64..72].copy_from_slice(&amount.to_le_bytes());
    d[108] = if frozen { 2 } else { 1 };
    d
}
fn read_token(d: &[u8]) -> model::Token {
    let key = |i: usize| -> Key { d[i..i + 32].try_into().unwrap() };
    let num = |i: usize| u64::from_le_bytes(d[i..i + 8].try_into().unwrap());
    model::Token {
        mint: key(0),
        holder: key(32),
        amount: num(64),
        frozen: d[108] == 2,
        delegate: (d[72] == 1).then(|| (key(76), num(121))),
        close_authority: (d[129] == 1).then(|| key(133)),
    }
}

#[derive(Default)]
struct Count {
    calls: u64,
    accepted: BTreeMap<String, u64>,
    refused: BTreeMap<String, u64>,
    /// Rare situations that a campaign must have reached, see `MUST_HAPPEN`.
    special: BTreeMap<&'static str, u64>,
}
impl Count {
    fn hit(&mut self, what: &'static str) {
        *self.special.entry(what).or_default() += 1
    }
}
const MUST_HAPPEN: [&str; 20] = [
    "the signer also paid the network fee",
    "USDC came from a second account of the signer",
    "USDC came from somebody else's account, by a delegate",
    "tried: tokens of another mint",
    "tried: a false loan with its own USDC account",
    "tried: a key that signs as the loan, with its own USDC account",
    "tried: a real loan with its own USDC account, instead of another",
    "SOL went to a wallet with data or a program",
    "refused only for a missing mark, accepted with it",
    "several calls in one transaction, same result",
    "way out: loan ended",
    "way out: SOL paid in full",
    "way out: USDC paid in full",
    "way out: ended or paid SOL while U was frozen",
    "way out: receiver repaired its USDC account",
    "way out: extra SOL after a rent rise",
    "way out: nothing left to pay",
    "way out: deposit returned",
    "more than 40 bits of SOL or USDC paid out",
    "tried: a signer whose key differs in one bit",
];

struct Trace {
    r: Rng,
    vm: LiteSVM,
    payer: K,
    people: Vec<K>,
    /// makers' loans: address, maker, id
    loans: Vec<(K, K, u64)>,
    /// Accounts that look like a loan but are none: a signing key without account, zeros that belong
    /// to the program, and a copy of an active loan that belongs to another program.
    fakes: Vec<K>,
    /// USDC accounts that are nobody's ATA, and one of another mint.
    sources: Vec<K>,
    /// Everybody who can sign. A loan and a USDC address of a person never can.
    signers: Vec<K>,
    pool: Vec<K>,
    now: i64,
    rate: u64,
    wealth: u64,
    /// Whether the signer sometimes pays the network fee itself.
    own_fee: bool,
    c: Config,
    h: History,
}

fn raw_vm() -> LiteSVM {
    thread_local!(static BASE: LiteSVM = {
        let mut e = Env::new();
        for k in e.people() {
            e.vm.set_account(k, Account::default()).unwrap();
        }
        // Signatures are not checked, so that any account can be marked as a signer.
        e.vm.with_sigverify(false).with_blockhash_check(false).with_transaction_history(0)
    });
    BASE.with(|b| b.clone())
}

impl Trace {
    fn new(seed: u64) -> Self {
        let mut r = Rng(seed);
        let mut vm = raw_vm();
        let payer = r.key();
        vm.airdrop(&payer, 1_000_000_000_000).unwrap();
        let people: Vec<K> = (0..4).map(|_| r.key()).collect();
        let wealth = r.of(&[20_000_000_000, 20_000_000_000, 100_000_000_000_000_000]);
        for k in &people {
            vm.set_account(*k, Account { lamports: wealth, ..Default::default() }).unwrap();
            let data = token_bytes(*k, wealth, false);
            vm.set_account(a(*k), Account { lamports: 754_475, owner: TOKEN, data, ..Default::default() }).unwrap();
        }
        let mut loans = vec![];
        for (maker, id) in [(people[0], 0), (people[0], r.next()), (people[1], 0), (TREASURY, 5)] {
            loans.push((K::new_from_array(loan_of(&maker.to_bytes(), id).0), maker, id));
        }
        let mut pool = people.clone();
        pool.push(TREASURY);
        for i in 0..pool.len() {
            pool.push(a(pool[i]));
        }
        for (l, _, _) in &loans {
            pool.extend([*l, a(*l)]);
        }
        let mut set = |k: K, lamports, owner, data| vm.set_account(k, Account { lamports, owner, data, ..Default::default() }).unwrap();
        let fakes: Vec<K> = (0..3).map(|_| r.key()).collect();
        let mut copy = vec![0; LEN];
        copy[0] = 2;
        copy[47..79].copy_from_slice(people[0].as_ref());
        copy[79..111].copy_from_slice(people[1].as_ref());
        set(fakes[1], 10_000_000, PROGRAM, vec![0; LEN]);
        set(fakes[2], 10_000_000, OTHER_PROGRAM, copy);
        for f in &fakes {
            set(a(*f), 754_475, TOKEN, token_bytes(*f, 0, false));
            pool.extend([*f, a(*f)]);
        }
        let sources: Vec<K> = (0..4).map(|_| r.key()).collect();
        for (i, k) in sources.iter().enumerate() {
            let mut data = token_bytes(people[i % 3], wealth, false);
            // The next person may spend a part of it.
            data[72] = 1;
            data[76..108].copy_from_slice(people[(i + 1) % 3].as_ref());
            data[121..129].copy_from_slice(&(wealth / 2).to_le_bytes());
            if i == 3 {
                data[..32].copy_from_slice(&[7; 32]) // another mint
            }
            set(*k, 754_475, TOKEN, data);
        }
        pool.extend(&sources);
        let stranger = r.key();
        pool.extend([payer, a(stranger), stranger]);
        let mut signers = people.clone();
        signers.extend([TREASURY, stranger, payer]);
        signers.extend(&fakes);
        let mut t = Self { r, vm, payer, people, loans, fakes, sources, signers, pool, now: NOW, rate: 2575, wealth, own_fee: true, c: config(), h: History::new() };
        t.clock(NOW);
        t
    }
    fn clock(&mut self, now: i64) {
        self.now = now;
        let mut c = self.vm.get_sysvar::<solana_clock::Clock>();
        c.unix_timestamp = now;
        self.vm.set_sysvar(&c);
    }
    fn rent(&mut self, rate: u64) {
        self.rate = rate;
        let mut r = self.vm.get_sysvar::<solana_rent::Rent>();
        r.lamports_per_byte = rate;
        self.vm.set_sysvar(&r);
    }
    /// Everything that is known, and everything the call names: only those accounts can change.
    fn seen(&self, i: &Instruction) -> Vec<K> {
        let mut v = self.pool.clone();
        v.extend(i.accounts.iter().map(|m| m.pubkey));
        v.sort();
        v.dedup();
        v
    }
    fn world(&self, keys: &[K]) -> World {
        let mut accts = BTreeMap::new();
        for k in keys.iter().chain([&MINT, &SYSTEM, &TOKEN]) {
            let Some(x) = self.vm.get_account(k) else { continue };
            if x.lamports == 0 {
                continue;
            }
            let data = if x.data.is_empty() || [SYSTEM, TOKEN].contains(k) {
                Data::Empty
            } else if x.owner == TOKEN && x.data.len() == 165 && x.data[108] != 0 {
                Data::Token(read_token(&x.data))
            } else {
                Data::Raw(x.data)
            };
            let v = Acct { lamports: x.lamports, owner: x.owner.to_bytes(), executable: x.executable, data };
            accts.insert(k.to_bytes(), v);
        }
        World { now: self.now, rent_per_byte: self.rate, accts }
    }
    fn send(&mut self, i: &[Instruction], payer: &K) -> Result<(), TransactionError> {
        self.vm.expire_blockhash();
        let tx = Transaction::new_unsigned(solana_transaction::Message::new(i, Some(payer)));
        let keys = tx.message.account_keys.clone();
        let done = self.vm.send_transaction(tx).map_err(|e| e.err)?;
        for (i, inner) in i.iter().zip(&done.inner_instructions) {
            for c in inner.iter().map(|x| &x.instruction) {
                let used: Vec<K> = c.accounts.iter().map(|n| keys[*n as usize]).collect();
                Self::route(i, keys[c.program_id_index as usize], &used, &c.data)
            }
        }
        Ok(())
    }
    /// Which way money goes inside a call: SOL only from the signer to the loan, USDC only from the
    /// signer's source to U or out of U, and never from a taker straight to somebody else.
    fn route(i: &Instruction, program: K, used: &[K], data: &[u8]) {
        let first = i.accounts[0].pubkey;
        let l = i.accounts[if i.data[0] < 5 { 1 } else { 0 }].pubkey;
        let good = if program == SYSTEM {
            used.contains(&l) && used.iter().all(|k| [first, l].contains(k))
        } else {
            let into = used[1] == a(l) && used[2] == first && used[0] == i.accounts[3].pubkey;
            let out = used[0] == a(l) && used[2] == l;
            program == TOKEN && ((data[0] == 3 && (into || out)) || (data[0] == 9 && used == [a(l), l, l]))
        };
        assert!(good, "money took a wrong way: program {program}, accounts {used:?}, data {data:?}")
    }
    fn state(&self, l: &K) -> Option<Vec<u8>> {
        self.vm.get_account(l).filter(|x| x.owner == PROGRAM && x.data.len() == LEN).map(|x| x.data)
    }
    fn lamports(&self, k: &K) -> u64 {
        self.vm.get_balance(k).unwrap_or(0)
    }
    fn set_lamports(&mut self, k: K, x: u64) {
        let mut v = self.vm.get_account(&k).unwrap_or_default();
        v.lamports = x;
        if x == 0 {
            v = Account::default()
        }
        self.vm.set_account(k, v).unwrap();
    }
    fn token(&self, k: &K) -> Option<Account> {
        self.vm.get_account(k).filter(|x| x.lamports > 0 && x.owner == TOKEN && x.data.len() == 165)
    }
    /// The deal that is stored at `l`, or a new random one.
    fn deal(&mut self, which: usize) -> (Deal, u8) {
        let (l, maker, id) = self.loans[which];
        let mut parties = self.people.clone();
        parties.push(TREASURY);
        let mut d = Deal {
            maker,
            taker: self.r.of(&parties),
            side: self.r.to(2) as u8,
            kind: self.r.to(2) as u8,
            p: self.r.amount(self.wealth),
            c: self.r.amount(self.wealth),
            r: self.r.amount(self.wealth),
            t: self.r.of(&[0, 1, 100, 100, u32::MAX]),
            id,
        };
        let Some(s) = self.state(&l) else { return (d, 0) };
        let num = |i: usize| u64::from_le_bytes(s[i..i + 8].try_into().unwrap());
        let key = |i: usize| K::new_from_array(s[i..i + 32].try_into().unwrap());
        (d.side, d.kind, d.p, d.c, d.r) = (s[1], s[2], num(3), num(11), num(19));
        d.t = u32::from_le_bytes(s[27..31].try_into().unwrap());
        if s[0] == 2 || s[0] == 3 || s[0] == 4 {
            d.taker = if d.side == BORROWER { key(79) } else { key(47) }
        }
        (d, s[0])
    }
    fn receiver(d: &Deal, phase: u8, coin: u8) -> K {
        match (phase, coin == d.kind) {
            (3, true) | (4, false) => d.lender(),
            (3, false) | (4, true) => d.borrower(),
            _ => d.maker,
        }
    }

    /// Things that happen outside the program: time, rent, gifts, freezes, broken accounts.
    fn event(&mut self) {
        let (l, _, _) = self.loans[self.r.to(self.loans.len())];
        let u = a(l);
        let mut parties = self.people.clone();
        parties.push(TREASURY);
        let person = self.r.of(&parties);
        match self.r.to(17) {
            0 | 1 => {
                // Sometimes nobody looks for more than ten years.
                let by = self.r.of(&[1, 50, 50, 99, 100, 101, 5000, 400_000_000]);
                self.clock(self.now + by)
            }
            2 => {
                let rate = self.r.of(&[696, 1322, 2575, 2575, 5080, 6960]);
                self.rent(rate)
            }
            3 => {
                let x = self.r.of(&[1, 329_600, 661_775, 5_000_000]);
                self.set_lamports(l, self.lamports(&l) + x)
            }
            4 => {
                if let Some(mut x) = self.token(&u) {
                    let more = self.r.of(&[1, 1000, 77_777_777]);
                    let have = u64::from_le_bytes(x.data[64..72].try_into().unwrap());
                    x.data[64..72].copy_from_slice(&(have + more).to_le_bytes());
                    self.vm.set_account(u, x).unwrap();
                }
            }
            5 | 6 => self.make_u(l),
            7 => {
                // The issuer freezes or thaws somebody, or the loan itself.
                let k = if self.r.chance(30) { u } else { a(person) };
                if let Some(mut x) = self.token(&k) {
                    x.data[108] = self.r.of(&[1, 1, 2]);
                    self.vm.set_account(k, x).unwrap();
                }
            }
            14 => {
                // SOL sent to U by mistake, or an account that can be closed by somebody else.
                if self.token(&u).is_some() && self.r.chance(50) {
                    self.set_lamports(u, self.lamports(&u) + 12_345)
                } else if let Some(mut x) = self.token(&a(person)) {
                    let to = self.r.of(&parties);
                    x.data[129] = 1;
                    x.data[133..165].copy_from_slice(to.as_ref());
                    self.vm.set_account(a(person), x).unwrap();
                }
            }
            15 => self.dress(person),
            8 => {
                // An account is given to somebody else, or comes back.
                if let Some(mut x) = self.token(&a(person)) {
                    let to = if self.r.chance(50) { person } else { self.r.of(&parties) };
                    x.data[32..64].copy_from_slice(to.as_ref());
                    self.vm.set_account(a(person), x).unwrap();
                }
            }
            9 => {
                // An account is closed, or made again.
                if self.token(&a(person)).is_some() && self.r.chance(40) {
                    self.vm.set_account(a(person), Account::default()).unwrap();
                } else {
                    self.repair(person)
                }
            }
            10 => {
                let x = self.r.of(&[0, 0, 1_000_000, self.wealth, self.wealth]);
                self.set_lamports(person, x)
            }
            11 => {
                // A delegate, sometimes the owner itself.
                let k = if self.r.chance(50) { a(person) } else { self.r.of(&self.sources.clone()) };
                if let Some(mut x) = self.token(&k) {
                    let to = self.r.of(&parties);
                    let on = self.r.chance(60);
                    x.data[72..76].copy_from_slice(&(on as u32).to_le_bytes());
                    x.data[76..108].copy_from_slice(if on { to.as_ref() } else { &[0; 32] });
                    let limit = if on { self.r.amount(self.wealth) } else { 0 };
                    x.data[121..129].copy_from_slice(&limit.to_le_bytes());
                    self.vm.set_account(k, x).unwrap();
                }
            }
            _ => {
                self.repair(person);
                let lamports = self.lamports(&person);
                self.vm.set_account(person, Account { lamports, ..Default::default() }).unwrap();
            }
        }
    }
    /// The owner of a key makes something else of its wallet: a nonce account, an account of another
    /// program, or a program.
    fn dress(&mut self, k: K) {
        let lamports = self.lamports(&k).max(1_000_000);
        let (owner, len, executable) = self.r.of(&[(SYSTEM, 80, false), (OTHER_PROGRAM, 0, false), (OTHER_PROGRAM, 40, false), (LOADER, 36, true)]);
        self.vm.set_account(k, Account { lamports, owner, data: vec![1; len], executable, ..Default::default() }).unwrap();
    }
    /// The worst that everybody except `friend` can do with what is its own.
    fn sabotage(&mut self, friend: K) {
        for k in self.people.clone().into_iter().chain([TREASURY]).filter(|k| *k != friend) {
            if self.r.chance(50) {
                self.set_lamports(k, 0)
            } else {
                self.dress(k)
            }
            let thief = self.fakes[0];
            let bad = self.r.of(&[(k, true), (thief, false)]);
            let data = token_bytes(bad.0, self.usdc(&k), bad.1);
            let x = Account { lamports: 754_475, owner: TOKEN, data, ..Default::default() };
            self.vm.set_account(a(k), if self.r.chance(30) { Account::default() } else { x }).unwrap();
        }
    }
    /// The issuer freezes or thaws the loan's own account, if there is one.
    fn freeze_u(&mut self, l: K, on: bool) {
        if let Some(mut x) = self.token(&a(l)) {
            x.data[108] = 1 + on as u8;
            self.vm.set_account(a(l), x).unwrap();
        }
    }
    fn make_u(&mut self, l: K) {
        if self.token(&a(l)).is_none() {
            let lamports = self.lamports(&a(l)).max(293 * self.rate);
            let data = token_bytes(l, 0, false);
            self.vm.set_account(a(l), Account { lamports, owner: TOKEN, data, ..Default::default() }).unwrap();
        }
    }
    /// A working USDC account for `k`, as `k` can always arrange for itself unless the issuer objects.
    fn repair(&mut self, k: K) {
        let have = self.token(&a(k)).map_or(0, |x| u64::from_le_bytes(x.data[64..72].try_into().unwrap()));
        let lamports = 293 * self.rate.max(2575);
        let data = token_bytes(k, have, false);
        self.vm.set_account(a(k), Account { lamports, owner: TOKEN, data, ..Default::default() }).unwrap();
    }

    fn call(&mut self) -> (Instruction, String) {
        let which = self.r.to(self.loans.len());
        let (d, phase) = self.deal(which);
        let l = d.l();
        let mut parties = self.people.clone();
        parties.push(TREASURY);
        let payer = self.r.of(&parties);
        let action = if self.r.chance(80) {
            match phase {
                0 => 0,
                1 => self.r.of(&[1, 2, 2, 2]),
                2 => self.r.of(&[3, 4]),
                _ => self.r.of(&[5, 6, 7]),
            }
        } else {
            self.r.to(8)
        };
        if action == 0 && self.r.chance(95) {
            self.make_u(l)
        }
        if action == 4 && phase == 2 && self.r.chance(50) {
            let at = i64::from_le_bytes(self.state(&l).unwrap()[31..39].try_into().unwrap());
            let to = at + self.r.of(&[-1, 0, 0, 1]);
            if at < self.now + 1_000_000 && to >= self.now {
                self.clock(to)
            }
        }
        let mut i = match action {
            0 => d.create(),
            1 => d.cancel(),
            2 => d.accept(),
            3 => d.repay(payer),
            4 => d.claim(),
            5 => d.pay(SOL, Self::receiver(&d, phase, SOL)),
            6 => d.pay(USDC, Self::receiver(&d, phase, USDC)),
            _ => d.refund(),
        };
        let name = ["create", "cancel", "accept", "repay", "claim", "pay SOL", "pay USDC", "refund"][action];
        let mut label = format!("{name} {}{}", d.side, d.kind);
        if [0, 2, 3].contains(&action) && self.r.chance(20) {
            // Another USDC account than the signer's ATA.
            let mut any = self.sources.clone();
            any.extend(parties.iter().map(|k| a(*k)));
            if self.r.chance(60) {
                // One that the signer may spend from.
                let who = i.accounts[0].pubkey;
                any.retain(|k| self.token(k).is_some_and(|x| x.data[32..64] == *who.as_ref() || x.data[76..108] == *who.as_ref()));
                any.push(a(who));
            }
            i.accounts[3].pubkey = self.r.of(&any);
        }
        if self.r.chance(35) {
            label = format!("bad {name}");
            for _ in 0..1 + self.r.to(2) {
                self.damage(&mut i)
            }
            if self.r.chance(15) {
                self.another_loan(&mut i)
            }
            for m in &mut i.accounts {
                m.is_signer &= self.signers.contains(&m.pubkey)
            }
        }
        (i, label)
    }
    /// A loan and its USDC account are replaced together, so that only the loan itself is wrong.
    fn another_loan(&mut self, i: &mut Instruction) {
        let (at_l, at_u) = match (i.data.first(), i.accounts.len()) {
            (Some(0 | 2 | 3), 3..) => (1, 2),
            (Some(5), 3..) => (0, 2),
            _ => return,
        };
        let mut any: Vec<K> = self.loans.iter().map(|x| x.0).collect();
        any.extend(self.fakes.iter().chain(&self.people));
        let l = self.r.of(&any);
        i.accounts[at_l] = s(l);
        i.accounts[at_u] = w(a(l));
    }
    fn damage(&mut self, i: &mut Instruction) {
        let n = i.accounts.len();
        let any = self.r.of(&self.pool.clone());
        let any = if self.r.chance(10) { self.r.of(&[MINT, SYSTEM, TOKEN]) } else { any };
        match self.r.to(10) {
            0..=3 if n > 0 => {
                let s = self.r.to(n);
                i.accounts[s].pubkey = any
            }
            4 if n > 0 => {
                // The right key but for one bit, as an attacker could search for one.
                let s = self.r.to(n);
                let old = i.accounts[s].pubkey;
                let mut k = old.to_bytes();
                k[self.r.to(32)] ^= 1 << self.r.to(8);
                i.accounts[s].pubkey = K::new_from_array(k);
                if self.signers.contains(&old) {
                    self.signers.push(i.accounts[s].pubkey)
                }
            }
            5 if n > 0 => {
                let s = self.r.to(n);
                i.accounts[s].is_signer ^= true
            }
            6 if n > 0 => {
                let s = self.r.to(n);
                i.accounts[s].is_writable ^= true
            }
            7 if n > 1 => {
                let (x, y) = (self.r.to(n), self.r.to(n));
                let k = i.accounts[x].pubkey;
                i.accounts[x].pubkey = i.accounts[y].pubkey;
                i.accounts[y].pubkey = k
            }
            8 => {
                if self.r.chance(50) && n > 0 {
                    i.accounts.remove(self.r.to(n));
                } else {
                    i.accounts.push(AccountMeta::new(any, false))
                }
            }
            _ => {
                if self.r.chance(80) && !i.data.is_empty() {
                    let at = self.r.to(i.data.len());
                    i.data[at] ^= 1 << self.r.to(8)
                } else if self.r.chance(50) {
                    i.data.pop();
                } else {
                    i.data.push(self.r.next() as u8)
                }
            }
        }
    }

    /// One call on the program and on the answer key. Tells whether it was accepted.
    fn step(&mut self, i: &Instruction, label: &str, n: &mut Count) -> bool {
        let keys = self.seen(i);
        let mut before = self.world(&keys);
        // Often the signer is also the one who pays the network. Its fee is gone before the call starts,
        // and the network marks it as signer and writable everywhere.
        let mut payer = self.payer;
        let who = i.accounts.first().filter(|m| m.is_signer).map(|m| m.pubkey);
        let mut signers: Vec<K> = i.accounts.iter().filter(|m| m.is_signer).map(|m| m.pubkey).collect();
        if let Some(x) = who.and_then(|k| self.vm.get_account(&k).map(|x| (k, x))) {
            if self.own_fee && self.r.chance(30) && x.1.owner == SYSTEM && x.1.data.is_empty() && x.1.lamports > 2_000_000 {
                payer = x.0;
                n.hit("the signer also paid the network fee");
            }
        }
        signers.push(payer);
        signers.sort();
        signers.dedup();
        if let Some(x) = before.accts.get_mut(&payer.to_bytes()) {
            x.lamports -= 5000 * signers.len() as u64;
        }
        let fixed = [SYSTEM, PROGRAM];
        let slots = i
            .accounts
            .iter()
            .map(|m| Slot {
                key: m.pubkey.to_bytes(),
                signer: m.is_signer || m.pubkey == payer,
                writable: (m.is_writable && !fixed.contains(&m.pubkey)) || m.pubkey == payer,
            })
            .collect();
        let call = Call { slots, data: i.data.clone(), by_cpi: false };
        let v = model::verdict(&self.c, &before, &call, true);
        let want = model::step(&self.c, &before, &call);
        let copy = v.unmarked.then(|| self.copy(1));
        let got = self.send(std::slice::from_ref(i), &payer);
        let after = self.world(&keys);
        n.calls += 1;
        let wrong = |why: &str| -> ! {
            let short = |k: &Key| self.pool.iter().position(|x| x.to_bytes() == *k).map_or(format!("{:?}", K::new_from_array(*k)), |i| format!("pool{i}"));
            let slots: Vec<_> = call.slots.iter().map(|s| format!("{}{}{}", short(&s.key), if s.signer { " s" } else { "" }, if s.writable { " w" } else { "" })).collect();
            let said = match &want { Outcome::Accept(_) => "accept".into(), x => format!("{x:?}") };
            let seen: Vec<_> = call.slots.iter().map(|s| format!("{} = {:?}", short(&s.key), before.accts.get(&s.key))).collect();
            panic!("{label}: {why}\nslots {slots:?}\ndata {:?}\nprogram {got:?}\nanswer key {said}\noutside {:?} unmarked {}\n{}", call.data, v.outside, v.unmarked, seen.join("\n"))
        };
        match &got {
            Ok(()) => {
                let Outcome::Accept(w) = &want else { wrong("accepted, but the answer key refuses") };
                for k in &keys {
                    let k = k.to_bytes();
                    if w.accts.get(&k) != after.accts.get(&k) {
                        wrong(&format!("a different result at {k:?}:\n{:?}\n{:?}", w.accts.get(&k), after.accts.get(&k)))
                    }
                }
                self.only_the_right_people(&keys, &before, &after, &call, label);
                if let Err(e) = model::observe(&self.c, &mut self.h, &before, &call, &after) {
                    wrong(&format!("the bookkeeper objects: {e}"))
                }
                *n.accepted.entry(label.into()).or_default() += 1;
                self.note(&before, &after, &call, n);
            }
            Err(e) => {
                if before != after {
                    wrong("refused, but something changed")
                }
                let code = match e {
                    TransactionError::InstructionError(_, x) => match format!("{x:?}").strip_prefix("Custom(") {
                        Some(c) => c.trim_end_matches(')').parse().unwrap(),
                        None => 0u32,
                    },
                    TransactionError::InsufficientFundsForRent { .. } => 0,
                    _ => wrong("the test itself sent a bad transaction"),
                };
                let ours = (101..=109).contains(&code);
                // The answer key refuses too, but names one outside reason only: a missing mark is a second one.
                let no_mark = !matches!(e, TransactionError::InsufficientFundsForRent { .. })
                    && i.accounts.iter().any(|m| !m.is_writable && ![SYSTEM, TOKEN].contains(&m.pubkey));
                let fine = match &want {
                    // The answer key stops reading at an account of zeros (105) and does not name a second
                    // reason, a wrong USDC account (102). Both are right, the design promises no order.
                    Outcome::Refuse(codes) if code == 102 && codes.contains(&105) && self.zeros_and_wrong_u(i) => true,
                    Outcome::Refuse(codes) if ours => codes.contains(&code),
                    _ if ours => false,
                    Outcome::Accept(_) => v.unmarked && excused(Source::Network, e),
                    _ => v.outside.iter().any(|(s, why)| excused(*s, e) && why.contains("rent minimum") == matches!(e, TransactionError::InsufficientFundsForRent { .. }))
                        || (no_mark && excused(Source::Network, e)),
                };
                if !fine {
                    wrong("refused for a reason that the answer key does not know")
                }
                if let (Outcome::Accept(_), Some(mut t)) = (&want, copy) {
                    // Nothing but the mark may be missing: with all marks the same call must work.
                    let mut i = i.clone();
                    i.accounts.iter_mut().for_each(|m| m.is_writable = true);
                    assert!(t.step(&i, "marked", n), "{label}: refused, and not for the missing mark");
                    n.hit("refused only for a missing mark, accepted with it");
                }
                let why = if ours { code.to_string() } else { "other program or network".into() };
                *n.refused.entry(why).or_default() += 1;
            }
        }
        self.note_try(i, n);
        got.is_ok()
    }
    fn zeros_and_wrong_u(&self, i: &Instruction) -> bool {
        let l = i.accounts[if i.data[0] < 5 { 1 } else { 0 }].pubkey;
        l == self.fakes[1] && i.accounts.get(2).is_some_and(|u| u.pubkey != a(l))
    }
    /// Counts what a campaign must have tried.
    fn note_try(&self, i: &Instruction, n: &mut Count) {
        let k = |x: usize| i.accounts.get(x).map(|m| m.pubkey);
        if self.signers.len() > 10 && i.accounts.first().is_some_and(|m| m.is_signer && self.signers[10..].contains(&m.pubkey)) {
            n.hit("tried: a signer whose key differs in one bit")
        }
        if k(3) == Some(self.sources[3]) {
            n.hit("tried: tokens of another mint")
        }
        let (Some(l), Some(u), Some(0 | 2 | 3)) = (k(1), k(2), i.data.first()) else { return };
        if u != a(l) {
            return;
        }
        if l == self.fakes[0] && i.data[0] == 0 && i.accounts[1].is_signer {
            n.hit("tried: a key that signs as the loan, with its own USDC account")
        } else if self.fakes.contains(&l) {
            n.hit("tried: a false loan with its own USDC account")
        } else if i.data[0] == 0 && i.data.len() == 39 && self.loans.iter().any(|x| x.0 == l) {
            let id = u64::from_le_bytes(i.data[1..9].try_into().unwrap());
            if loan_of(&i.accounts[0].pubkey.to_bytes(), id).0 != l.to_bytes() {
                n.hit("tried: a real loan with its own USDC account, instead of another")
            }
        }
    }
    /// Counts what a campaign must have seen accepted.
    fn note(&self, before: &World, after: &World, call: &Call, n: &mut Count) {
        for (k, x) in &before.accts {
            let Some(y) = after.accts.get(k) else { continue };
            let gain = |x: &Acct, y: &Acct| match (&x.data, &y.data) {
                (Data::Token(t), Data::Token(u)) => u.amount.saturating_sub(t.amount),
                _ => y.lamports.saturating_sub(x.lamports),
            };
            if call.data[0] == 5 && *k != call.slots[0].key && gain(x, y) >= 1 << 40 {
                n.hit("more than 40 bits of SOL or USDC paid out")
            }
            let wallet = x.owner != TOKEN.to_bytes() && x.owner != PROGRAM.to_bytes() && x.data != Data::Empty;
            if wallet && y.lamports > x.lamports {
                n.hit("SOL went to a wallet with data or a program")
            }
            let (Data::Token(t), Data::Token(u)) = (&x.data, &y.data) else { continue };
            if t.amount > u.amount && call.data[0] < 5 && *k != ata_of(&call.slots[1].key) {
                if t.holder != call.slots[0].key {
                    n.hit("USDC came from somebody else's account, by a delegate")
                } else if *k != ata_of(&t.holder) {
                    n.hit("USDC came from a second account of the signer")
                }
            }
        }
    }
    /// The next calls of one loan in a single transaction, as apps send them, do the same as one by one.
    fn together(&self, seed: u64, n: &mut Count) {
        let (mut one, mut all) = (self.copy(seed), self.copy(seed));
        let which = one.r.to(one.loans.len());
        let (d, mut phase) = one.deal(which);
        one.own_fee = false;
        for t in [&mut one, &mut all] {
            t.make_u(d.l())
        }
        let mut calls = vec![];
        while calls.len() < 6 {
            let i = match phase {
                0 => d.create(),
                1 if one.r.chance(30) => d.cancel(),
                1 => d.accept(),
                2 if one.r.chance(30) => d.claim(),
                2 => d.repay(one.r.of(&self.people)),
                _ => match one.r.to(3) {
                    0 => d.pay(SOL, Self::receiver(&d, phase, SOL)),
                    1 => d.pay(USDC, Self::receiver(&d, phase, USDC)),
                    _ => d.refund(),
                },
            };
            if !one.step(&i, "one by one", n) {
                break;
            }
            calls.push(i);
            phase = one.state(&d.l()).unwrap()[0];
        }
        if calls.len() < 2 {
            return;
        }
        all.send(&calls, &one.payer).unwrap_or_else(|e| panic!("refused only in one transaction: {e:?}"));
        let keys: Vec<K> = one.seen(&calls[0]);
        assert!(one.world(&keys) == all.world(&keys), "a different result in one transaction");
        n.hit("several calls in one transaction, same result");
    }
    /// Question 1 in the simplest words. Whoever has less money signed this call, or is the loan. Whoever has
    /// more is the loan, its borrower, lender or maker, or the treasury.
    fn only_the_right_people(&self, keys: &[K], before: &World, after: &World, call: &Call, label: &str) {
        let sol = |w: &World, k: &K| w.accts.get(&k.to_bytes()).map_or(0, |x| x.lamports);
        let usdc = |w: &World, k: &K| match w.accts.get(&k.to_bytes()) {
            Some(Acct { data: Data::Token(t), .. }) => t.amount,
            _ => 0,
        };
        let signer = K::new_from_array(call.slots[0].key);
        // The network joins the marks of all slots with the same key.
        let signed = call.slots.iter().any(|s| s.key == call.slots[0].key && s.signer);
        // The loan comes second where somebody signs, and first in payouts and refunds.
        let l = K::new_from_array(call.slots[if call.data[0] < 5 { 1 } else { 0 }].key);
        let s = self.state(&l).unwrap();
        let person = |i: usize| K::new_from_array(s[i..i + 32].try_into().unwrap());
        // The treasury only ever gets the fee, in an accept.
        let may_get = [l, person(47), person(79), if call.data[0] == 2 { TREASURY } else { l }];
        for k in keys {
            let is_loan = *k == l || *k == a(l);
            let (s0, s1, u0, u1) = (sol(before, k), sol(after, k), usdc(before, k), usdc(after, k));
            if s1 < s0 {
                assert!(is_loan || (*k == signer && signed), "{label}: SOL left {k}")
            }
            if s1 > s0 {
                assert!(may_get.contains(k), "{label}: SOL went to {k}")
            }
            if u1 > u0 {
                assert!(may_get.iter().any(|x| a(*x) == *k), "{label}: USDC went to {k}");
            }
            if u1 < u0 && !is_loan {
                let Some(Acct { data: Data::Token(t), .. }) = before.accts.get(&k.to_bytes()) else { panic!() };
                let by = signer.to_bytes();
                let allowed = t.holder == by || t.delegate.is_some_and(|d| d.0 == by);
                assert!(allowed && signed, "{label}: USDC left {k} without a signature")
            }
        }
    }

    /// The same network again. Its fees are paid by somebody who has no part in any loan.
    fn copy(&self, seed: u64) -> Trace {
        let mut vm = self.vm.clone();
        let payer = K::new_from_array([3; 32]);
        vm.set_account(payer, Account { lamports: 1_000_000_000_000, ..Default::default() }).unwrap();
        Trace {
            r: Rng(seed),
            vm,
            payer,
            people: self.people.clone(),
            loans: self.loans.clone(),
            fakes: self.fakes.clone(),
            sources: self.sources.clone(),
            signers: self.signers.clone(),
            pool: self.pool.clone(),
            c: self.c.clone(),
            h: self.h.clone(),
            ..*self
        }
    }
    /// Question 2. Everything that is inside every loan comes out, to the people who are owed it.
    fn way_out(&self, r: u64, n: &mut Count) {
        for which in 0..self.loans.len() {
            for end in 0..2 {
                self.copy(r + which as u64 * 2 + end).finish(which, end == 0, n);
            }
        }
    }
    /// Only three things are ever repaired: the receiver's own USDC account, SOL that is missing after a
    /// rise of the rent, and the freeze of U where USDC must pass through it (the accepted exception).
    fn finish(&mut self, which: usize, repay: bool, n: &mut Count) {
        let (d, mut phase) = self.deal(which);
        let l = d.l();
        if phase == 0 {
            return;
        }
        let floor = self.h.loans[&l.to_bytes()].floor;
        self.freeze_u(l, true);
        if phase == 1 {
            self.sabotage(d.maker);
            self.step(&d.cancel(), "way out: cancel", n);
            phase = 5;
        } else if phase == 2 && repay {
            if (d.kind == SOL && d.r > u64::MAX / 4) || d.r > u64::MAX / 2 {
                n.hit("way out: a repayment larger than all money, not tried");
                return; // The other end of this loan, the claim, is still tried.
            }
            // Anybody who has the money can repay, whatever both parties do.
            let helper = self.pool[self.pool.len() - 1];
            self.sabotage(helper);
            self.freeze_u(l, d.kind == SOL);
            self.set_lamports(helper, d.r.saturating_add(1_000_000_000));
            let data = token_bytes(helper, d.r, false);
            self.vm.set_account(a(helper), Account { lamports: 10_000_000, owner: TOKEN, data, ..Default::default() }).unwrap();
            self.step(&d.repay(helper), "way out: repay", n);
            phase = 3;
        } else if phase == 2 {
            let at = i64::from_le_bytes(self.state(&l).unwrap()[31..39].try_into().unwrap());
            let wait = self.r.of(&[0, 1, 1_000_000_000]);
            self.clock(self.now.max(at + wait));
            self.sabotage(d.lender());
            self.step(&d.claim(), "way out: claim", n);
            phase = 4;
        }
        assert_eq!(self.state(&l).unwrap()[0], phase, "the loan cannot be ended");
        n.hit("way out: loan ended");
        let first = self.r.to(2) as u8;
        for coin in [first, 1 - first] {
            let to = Self::receiver(&d, phase, coin);
            let s = self.state(&l).unwrap();
            self.sabotage(to);
            if coin == USDC {
                let Some(u) = self.token(&a(l)) else {
                    assert_eq!(s[128], 1, "the USDC account is gone before its payout");
                    continue;
                };
                self.freeze_u(l, false);
                let inside = u64::from_le_bytes(u.data[64..72].try_into().unwrap());
                let works = self.token(&a(to)).is_some_and(|x| x.data[108] == 1 && x.data[32..64] == *to.as_ref());
                if inside > 0 && !works {
                    self.repair(to);
                    n.hit("way out: receiver repaired its USDC account");
                }
                let had = self.usdc(&to);
                assert!(self.step(&d.pay(USDC, to), "way out: USDC", n), "the USDC is locked");
                assert_eq!(self.usdc(&to) - had, inside, "not all USDC came out");
                assert!(self.token(&a(l)).is_none());
                n.hit(if inside > 0 { "way out: USDC paid in full" } else { "way out: nothing left to pay" });
            } else {
                self.freeze_u(l, true);
                let owed = u64::from_le_bytes(s[120..128].try_into().unwrap());
                // After a rent rise the design asks for a little SOL in L or at the receiver.
                let need = 257 * self.rate;
                let have = self.lamports(&l) - owed;
                assert!(have >= floor, "SOL of the parties or of the deposit is missing");
                if owed > 0 && have < need {
                    self.set_lamports(l, owed + need);
                    n.hit("way out: extra SOL after a rent rise");
                }
                if self.lamports(&to) == 0 && owed < 128 * self.rate {
                    self.set_lamports(to, 128 * self.rate);
                }
                let had = self.lamports(&to);
                assert!(self.step(&d.pay(SOL, to), "way out: SOL", n), "the SOL is locked");
                assert_eq!(self.lamports(&to) - had, owed, "not all SOL came out");
                n.hit(if owed > 0 { "way out: SOL paid in full" } else { "way out: nothing left to pay" });
                if owed > 0 && self.token(&a(l)).is_some() {
                    n.hit("way out: ended or paid SOL while U was frozen");
                }
            }
        }
        self.sabotage(d.maker);
        let keep = self.lamports(&l).min(257 * self.rate);
        let back = self.lamports(&l) - keep;
        if self.lamports(&d.maker) == 0 && back < 128 * self.rate {
            self.set_lamports(d.maker, 128 * self.rate);
        }
        let had = self.lamports(&d.maker);
        assert!(self.step(&d.refund(), "way out: refund", n), "the deposit is locked");
        assert_eq!(self.lamports(&d.maker) - had, back, "not the whole deposit came out");
        if back > 0 {
            n.hit("way out: deposit returned")
        }
        let s = self.state(&l).unwrap();
        assert_eq!((self.lamports(&l), &s[120..129]), (keep, &[0, 0, 0, 0, 0, 0, 0, 0, 1][..]), "something stayed behind");
    }
    fn usdc(&self, k: &K) -> u64 {
        self.token(&a(*k)).map_or(0, |x| u64::from_le_bytes(x.data[64..72].try_into().unwrap()))
    }
}

/// Whether a refusal of this kind can come from there. A crash of the program or too little computing
/// power is never an excuse.
fn excused(source: Source, e: &TransactionError) -> bool {
    use solana_instruction_error::InstructionError as X;
    match (source, e) {
        (Source::Program, TransactionError::InstructionError(_, x)) => matches!(x, X::Custom(_) | X::InvalidArgument | X::InvalidAccountData | X::ExternalAccountLamportSpend),
        (Source::Network, TransactionError::InstructionError(_, x)) => {
            matches!(x, X::PrivilegeEscalation | X::ReadonlyDataModified | X::ReadonlyLamportChange | X::MissingAccount)
        }
        (Source::Network, TransactionError::InsufficientFundsForRent { .. }) => true,
        _ => false,
    }
}

fn setting(name: &str, default: u64) -> u64 {
    std::env::var(name).map_or(default, |v| v.parse().unwrap())
}
#[test]
fn only_the_right_people_are_paid_and_nothing_is_locked() {
    let traces = setting("LOAN_TRACES", 300);
    let steps = setting("LOAN_STEPS", 60);
    let seed = setting("LOAN_SEED", 1);
    let mut n = Count::default();
    for i in 0..traces {
        let s = Rng(seed.wrapping_mul(0x1000_0000_01b3) ^ i.wrapping_mul(0x9e37_79b9_7f4a_7c15)).next();
        let run = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let mut t = Trace::new(s);
            let mut n = Count::default();
            for _ in 0..steps {
                if t.r.chance(35) {
                    t.event();
                    continue;
                }
                let (i, label) = t.call();
                t.step(&i, &label, &mut n);
                if t.r.chance(3) {
                    t.way_out(s, &mut n)
                }
                if t.r.chance(4) {
                    let seed = t.r.next();
                    t.together(seed, &mut n)
                }
            }
            t.way_out(s, &mut n);
            n
        }));
        let Ok(x) = run else { panic!("trace {i} of LOAN_SEED={seed} failed") };
        n.calls += x.calls;
        for (k, v) in x.special {
            *n.special.entry(k).or_default() += v
        }
        for (k, v) in x.accepted {
            *n.accepted.entry(k).or_default() += v
        }
        for (k, v) in x.refused {
            *n.refused.entry(k).or_default() += v
        }
    }
    println!("{traces} traces, {} calls\nspecial {:#?}", n.calls, n.special);
    println!("accepted {:?}\nrefused {:?}", n.accepted, n.refused);
    // A quiet campaign proves nothing: every action in every shape, and every code, must have been seen.
    for x in ["create", "cancel", "accept", "repay", "claim", "pay SOL", "pay USDC", "refund"] {
        for shape in ["00", "01", "10", "11"] {
            assert!(n.accepted.contains_key(&format!("{x} {shape}")), "never accepted: {x} {shape}")
        }
    }
    for x in MUST_HAPPEN {
        assert!(n.special.contains_key(x), "never happened: {x}")
    }
    for code in 101..=109 {
        assert!(n.refused.contains_key(&code.to_string()), "never refused with {code}")
    }
}
