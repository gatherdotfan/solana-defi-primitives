//! People who act at the same time, and several calls in one transaction.
//!
//! `Book` says from the sentences of DESIGN-V2.md what each call does, or which refusals are right. After
//! every transaction, also a refused one, all balances of everybody, all accounts of every loan and all 129
//! bytes of every receipt must be exactly as booked. `fair` then says once more, without the steps, what
//! everybody should have gained in the end: only the right people are paid. `finish` is run from every
//! state that was reached: nothing is ever locked.
use litesvm::LiteSVM;
use solana_instruction::{AccountMeta, Instruction as I};
use solana_instruction_error::InstructionError;
use solana_keypair::Keypair;
use solana_signer::Signer;
use solana_transaction::{Message, Transaction, TransactionError};
use solo_loan_tests::*;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;
use Do::*;

const SHAPES: [(u8, u8); 4] = [(0, 0), (0, 1), (1, 0), (1, 1)];
const REPAID: u8 = 3;
const DEFAULTED: u8 = 4;
const CANCELLED: u8 = 5;
/// The network's fee per signature.
const FEE: i128 = 5000;
/// The largest transaction that every client can send, in bytes.
const PACKET: usize = 1232;

// The people, by number. In most scenes the first makes the offer and the second takes it.
const MAKER: usize = 0;
const TAKER: usize = 1;
const SECOND: usize = 2;
const STRANGER: usize = 3;
const HOUSE: usize = 4; // the treasury

/// One call. The numbers are people: who signs, or who is named as the receiver.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
enum Do {
    /// Makes the loan's USDC account if it is missing.
    U(usize),
    Create,
    Cancel(usize),
    Accept(usize),
    /// Who pays, and who took the offer in the eyes of the payer.
    Repay(usize, usize),
    Claim(usize),
    Pay(u8, usize),
    Refund(usize),
}

// ---------------------------------------------------------------- the book

#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
struct Loan {
    /// 0 before the offer is made.
    phase: u8,
    borrower: usize,
    lender: usize,
    deadline: i64,
    ended: i64,
    owed: u64,
    paid: bool,
    /// All SOL in L.
    sol: u64,
    /// The USDC in U, if U exists.
    usdc: Option<u64>,
    payer: usize,
    /// How often each person paid the deposit of U.
    deposits: [i128; 5],
}
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
struct Book {
    now: i64,
    have: [[i128; 2]; 5],
    loans: Vec<Loan>,
}
impl Book {
    fn give(&mut self, p: usize, coin: u8, x: i128) {
        let h = &mut self.have[p][coin as usize];
        *h += x;
        assert!(*h >= 0, "the scene has too little money")
    }
    /// The signer brings money into the loan.
    fn bring(&mut self, n: usize, p: usize, coin: u8, x: u64) {
        self.give(p, coin, -(x as i128));
        let l = &mut self.loans[n];
        if coin == SOL { l.sol += x } else { *l.usdc.as_mut().unwrap() += x }
    }
    fn send(&mut self, n: usize, p: usize, coin: u8, x: u64) {
        self.give(p, coin, x as i128);
        let l = &mut self.loans[n];
        if coin == SOL { l.sol -= x } else { *l.usdc.as_mut().unwrap() -= x }
    }
    /// Does one call, or names every refusal that would be right.
    fn step(&mut self, rules: &Rules, n: usize, x: Do) -> Result<(), Vec<u32>> {
        let (d, maker) = (&rules.deals[n], rules.makers[n]);
        let l = self.loans[n].clone();
        let ended = l.phase >= REPAID;
        let mut no = vec![];
        let mut refuse = |when: bool, code: u32| if when { no.push(code) };
        let mut receiver = 0;
        // First everything that forbids the call.
        match x {
            U(_) => (),
            Create => {
                refuse(l.phase != 0, 0); // System: the account is in use
                refuse(l.usdc.is_none(), 109)
            }
            _ if l.phase == 0 => refuse(true, 104),
            Cancel(p) => {
                refuse(l.phase != 1, 105);
                refuse(p != maker, 102)
            }
            Accept(_) => refuse(l.phase != 1, 105),
            Repay(_, taker) => {
                refuse(l.phase != 2, 105);
                refuse(l.borrower != if d.side == BORROWER { maker } else { taker }, 106)
            }
            Claim(p) => {
                refuse(l.phase != 2, 105);
                refuse(p != l.lender, 102);
                refuse(self.now < l.deadline, 107)
            }
            Pay(coin, p) => {
                refuse(!ended, 105);
                receiver = right(d, &l, coin);
                let amount = if coin == SOL { l.owed } else { l.usdc.unwrap_or(0) };
                refuse(amount > 0 && p != receiver, 102);
                refuse(coin == USDC && l.usdc.is_none(), 109)
            }
            Refund(p) => {
                refuse(!ended || l.owed > 0 || !l.paid, 105);
                refuse(l.sol > rules.deposit && p != maker, 102)
            }
        }
        if !no.is_empty() {
            return Err(no);
        }
        // Then what it does.
        let (kind, coll) = (d.kind, 1 - d.kind);
        let side = |s: u8| if s == BORROWER { (coll, d.c) } else { (kind, d.p + d.fee()) };
        let now = self.now;
        match x {
            U(p) => {
                if l.usdc.is_none() {
                    self.give(p, SOL, -(rules.u_deposit as i128));
                    self.loans[n].usdc = Some(0);
                    self.loans[n].deposits[p] += 1
                }
            }
            Create => {
                self.bring(n, maker, SOL, rules.deposit);
                let (coin, x) = side(d.side);
                self.bring(n, maker, coin, x);
                let l = &mut self.loans[n];
                (l.phase, l.borrower, l.lender) = (1, maker, maker);
                l.owed = if coin == SOL { x } else { 0 }
            }
            Accept(p) => {
                let (coin, x) = side(1 - d.side);
                self.bring(n, p, coin, x);
                let l = &mut self.loans[n];
                if d.side == BORROWER { l.lender = p } else { l.borrower = p }
                (l.phase, l.deadline) = (2, now + d.t as i64);
                l.owed = if coll == SOL { d.c } else { 0 };
                let borrower = l.borrower;
                self.send(n, borrower, kind, d.p);
                self.send(n, HOUSE, kind, d.fee())
            }
            Cancel(_) => (self.loans[n].phase, self.loans[n].ended) = (CANCELLED, now),
            Claim(_) => (self.loans[n].phase, self.loans[n].ended) = (DEFAULTED, now),
            Repay(p, _) => {
                self.bring(n, p, kind, d.r);
                let l = &mut self.loans[n];
                (l.phase, l.ended, l.payer) = (REPAID, now, p);
                if kind == SOL {
                    l.owed = d.r
                }
            }
            Pay(SOL, _) => {
                self.send(n, receiver, SOL, l.owed);
                self.loans[n].owed = 0
            }
            Pay(_, _) => {
                self.send(n, receiver, USDC, l.usdc.unwrap());
                let l = &mut self.loans[n];
                (l.usdc, l.paid) = (None, true);
                l.sol += rules.u_deposit
            }
            Refund(_) => self.send(n, maker, SOL, l.sol - rules.deposit),
        }
        Ok(())
    }
}
/// Who gets this coin at the end.
fn right(d: &Deal, l: &Loan, coin: u8) -> usize {
    match l.phase {
        DEFAULTED if coin == d.kind => l.borrower,
        DEFAULTED => l.lender,
        _ if coin == d.kind => l.lender,
        _ => l.borrower, // after a cancel both are the maker
    }
}

// ---------------------------------------------------------------- the network with its book

struct Rules {
    who: [K; 5],
    deals: Vec<Deal>,
    makers: Vec<usize>,
    /// L and U of every loan, and its bump.
    places: Vec<(K, K, u8)>,
    keys: Vec<Keypair>,
    deposit: u64,
    u_deposit: u64,
    calls: RefCell<HashMap<(usize, Do), I>>,
}
#[derive(Clone)]
struct Net {
    vm: LiteSVM,
    rules: Rc<Rules>,
    b: Book,
    /// What everybody had before the first offer.
    start: [[i128; 2]; 5],
}
type Why = (usize, No);

/// A deal of ordinary amounts between two people.
fn deal(who: &[K; 5], maker: usize, taker: usize, side: u8, kind: u8, t: u32, id: u64) -> Deal {
    Deal { maker: who[maker], taker: who[taker], side, kind, p: 1_000_000_001, c: 2_000_000_003, r: 1_100_000_007, t, id }
}
fn budget(limit: u32) -> I {
    let program = K::from_str_const("ComputeBudget111111111111111111111111111111");
    ix(program, vec![], [&[2], &limit.to_le_bytes()[..]].concat())
}

impl Net {
    /// `signed`: real signatures and blockhashes. Otherwise they are not checked, which is faster.
    fn new(signed: bool, deals: impl Fn(&[K; 5]) -> Vec<Deal>) -> Self {
        thread_local!(static BASE: (LiteSVM, Vec<[u8; 64]>) = {
            let e = Env::new();
            (e.vm.with_transaction_history(0), e.keys.iter().map(|k| k.to_bytes()).collect())
        });
        let (mut vm, keys) = BASE.with(|(vm, keys)| (vm.clone(), keys.clone()));
        if !signed {
            vm = vm.with_sigverify(false).with_blockhash_check(false)
        }
        let keys: Vec<Keypair> = keys.iter().map(|k| k[..].try_into().unwrap()).collect();
        let who = [keys[1].pubkey(), keys[2].pubkey(), keys[3].pubkey(), keys[4].pubkey(), TREASURY];
        let deals = deals(&who);
        let seat = |k: K| who.iter().position(|x| *x == k).unwrap();
        let place = |d: &Deal| {
            let seeds: [&[u8]; 3] = [b"loan", d.maker.as_ref(), &d.id.to_le_bytes()];
            let (l, bump) = K::find_program_address(&seeds, &PROGRAM);
            (l, at(l), bump)
        };
        let env = Env { vm, keys: vec![] };
        let have = who.map(|k| [env.bal(k, SOL), env.bal(k, USDC)]);
        let rules = Rules {
            who,
            makers: deals.iter().map(|d| seat(d.maker)).collect(),
            places: deals.iter().map(place).collect(),
            keys,
            deposit: env.minimum(LEN),
            u_deposit: env.minimum(165),
            calls: RefCell::default(),
            deals,
        };
        let loans = vec![Loan::default(); rules.deals.len()];
        let n = Self { vm: env.vm, rules: Rc::new(rules), b: Book { now: NOW, have, loans }, start: have };
        n.same();
        n
    }
    fn one(side: u8, kind: u8, t: u32) -> Self {
        Self::new(false, |w| vec![deal(w, MAKER, TAKER, side, kind, t, 7)])
    }
    fn call(&self, n: usize, x: Do) -> I {
        let r = &self.rules;
        r.calls.borrow_mut().entry((n, x)).or_insert_with(|| {
            let d = r.deals[n];
            let taken_by = |p: usize| Deal { taker: r.who[p], ..d };
            let with = |mut i: I, slot: usize, a: AccountMeta| {
                i.accounts[slot] = a;
                i
            };
            match x {
                U(p) => prepare(r.who[p], d.l()),
                Create => d.create(),
                Cancel(p) => with(d.cancel(), 0, sr(r.who[p])),
                Accept(p) => taken_by(p).accept(),
                Repay(p, taker) => taken_by(taker).repay(r.who[p]),
                Claim(p) => with(d.claim(), 0, sr(r.who[p])),
                Pay(coin, p) => d.pay(coin, r.who[p]),
                Refund(p) => with(d.refund(), 1, w(r.who[p])),
            }
        }).clone()
    }
    fn time(&mut self, t: i64) {
        let mut c = self.vm.get_sysvar::<solana_clock::Clock>();
        c.unix_timestamp = t;
        self.vm.set_sysvar(&c);
        self.b.now = t
    }
    /// One transaction. The issuer, who is outside the book, pays the network's fee.
    fn send(&mut self, list: &[I]) -> Result<u64, Why> {
        let fee = self.rules.keys[0].pubkey();
        self.send_as(fee, list)
    }
    fn send_as(&mut self, fee: K, list: &[I]) -> Result<u64, Why> {
        let m = Message::new(list, Some(&fee));
        let signers = m.header.num_required_signatures as usize;
        let size = size(&m);
        assert!(size <= PACKET, "{size} bytes do not fit into a transaction: {} calls", list.len());
        let t = if self.vm.get_sigverify() {
            self.vm.expire_blockhash();
            let who: Vec<&Keypair> = self.rules.keys.iter().filter(|k| m.account_keys[..signers].contains(&k.pubkey())).collect();
            Transaction::new(&who, m, self.vm.latest_blockhash())
        } else {
            Transaction::new_unsigned(m)
        };
        match self.vm.send_transaction(t) {
            Ok(x) => Ok(x.compute_units_consumed),
            Err(x) => Err(why(x.err)),
        }
    }
    /// The network is exactly as booked.
    #[track_caller]
    fn same(&self) {
        let r = &*self.rules;
        for (n, l) in self.b.loans.iter().enumerate() {
            let (at_l, at_u, bump) = r.places[n];
            let account = self.vm.get_account(&at_l).filter(|a| a.lamports > 0);
            if l.phase == 0 {
                assert!(account.is_none(), "loan {n} exists too early")
            } else {
                let a = account.expect("a receipt is gone");
                assert_eq!(a.data, record(&r.deals[n], l, &r.who, bump), "receipt {n}: {l:?}");
                assert_eq!((a.lamports, a.owner), (l.sol, PROGRAM), "SOL in loan {n}: {l:?}")
            }
            let u = self.vm.get_account(&at_u).filter(|a| a.lamports > 0);
            let amount = u.as_ref().map(|a| u64::from_le_bytes(a.data[64..72].try_into().unwrap()));
            assert_eq!(amount, l.usdc, "USDC in loan {n}: {l:?}");
            assert!(u.is_none_or(|a| a.lamports == r.u_deposit), "the deposit of U of loan {n}")
        }
        for (p, k) in r.who.iter().enumerate() {
            let usdc = self.vm.get_account(&self.wallet(p)).map(|a| u64::from_le_bytes(a.data[64..72].try_into().unwrap()));
            let have = [self.vm.get_balance(k).unwrap_or(0) as i128, usdc.unwrap_or(0) as i128];
            assert_eq!(have, self.b.have[p], "person {p}: {:?}", self.b.loans)
        }
    }
    fn wallet(&self, p: usize) -> K {
        thread_local!(static ATAS: RefCell<HashMap<K, K>> = RefCell::default());
        let k = self.rules.who[p];
        ATAS.with(|a| *a.borrow_mut().entry(k).or_insert_with(|| at(k)))
    }
    /// What the book says about these calls in one transaction.
    fn expect(&self, list: &[(usize, Do)]) -> Result<Book, (usize, Vec<u32>)> {
        let mut b = self.b.clone();
        for (i, (n, x)) in list.iter().enumerate() {
            b.step(&self.rules, *n, *x).map_err(|codes| (i, codes))?
        }
        Ok(b)
    }
    /// Sends these calls in one transaction. It must do what the book says, refused or not.
    #[track_caller]
    fn all(&mut self, list: &[(usize, Do)]) -> bool {
        let calls: Vec<I> = list.iter().map(|(n, x)| self.call(*n, *x)).collect();
        let want = self.expect(list);
        let got = self.send(&calls);
        let fine = match (want, &got) {
            (Ok(b), Ok(_)) => {
                self.b = b;
                true
            }
            (Err((i, codes)), Err((j, No::Code(c)))) if i == *j && codes.contains(c) => false,
            (want, got) => panic!("{list:?}\nshould be {:?}\nbut is {got:?}\n{:?}", want.map(|_| "accepted"), self.b),
        };
        self.same();
        fine
    }
    #[track_caller]
    fn must(&mut self, list: &[(usize, Do)]) {
        assert!(self.all(list), "refused: {list:?}\n{:?}", self.b)
    }
    #[track_caller]
    fn must_not(&mut self, list: &[(usize, Do)]) {
        assert!(!self.all(list), "accepted: {list:?}\n{:?}", self.b)
    }
    /// A plain transfer outside the loans. It counts as part of what the person had at the start.
    fn hand(&mut self, from: usize, to: usize, coin: u8, x: u64) {
        let (a, b) = (self.rules.who[from], self.rules.who[to]);
        self.send(&[if coin == SOL { sol(a, b, x) } else { usdc(a, b, x) }]).unwrap();
        for (p, x) in [(from, -(x as i128)), (to, x as i128)] {
            self.b.give(p, coin, x);
            self.start[p][coin as usize] += x
        }
        self.same()
    }
    /// Leaves only `x` of this coin with a person.
    fn drain(&mut self, p: usize, coin: u8, x: u64) {
        let more = self.b.have[p][coin as usize] - x as i128;
        self.hand(p, HOUSE, coin, more.try_into().unwrap())
    }
    /// The last three calls of an ended loan, by the stranger, with the right receivers.
    fn end(&self, n: usize, phase: u8) -> [Do; 3] {
        let l = Loan { phase, ..self.b.loans[n].clone() };
        let d = &self.rules.deals[n];
        [Pay(USDC, right(d, &l, USDC)), Pay(SOL, right(d, &l, SOL)), Refund(self.rules.makers[n])]
    }
    /// Pays out everything. Nothing may be left but the receipt.
    fn close(&mut self, n: usize) {
        let l = self.b.loans[n].clone();
        let [usdc, sol, refund] = self.end(n, l.phase);
        if l.usdc.is_some() {
            self.must(&[(n, usdc)])
        }
        self.must(&[(n, sol)]);
        self.must(&[(n, refund)]);
        let l = &self.b.loans[n];
        assert_eq!((l.owed, l.usdc, l.paid, l.sol), (0, None, true, self.rules.deposit), "loan {n} is not empty")
    }
    /// From here every loan can be finished in every way. Returns how many ways there were.
    fn finish(&self) -> usize {
        let Some(n) = self.b.loans.iter().position(|l| l.phase == 1 || l.phase == 2) else {
            let mut x = self.clone();
            for n in 0..x.b.loans.len() {
                if x.b.loans[n].phase != 0 {
                    x.close(n)
                }
            }
            x.fair();
            return 1;
        };
        let l = &self.b.loans[n];
        let maker = self.rules.makers[n];
        let taker = [l.borrower, l.lender].into_iter().find(|p| *p != maker).unwrap_or(maker);
        let ways = match l.phase {
            1 => vec![Cancel(maker), Accept(if maker == TAKER { MAKER } else { TAKER })],
            _ => vec![Repay(STRANGER, taker), Claim(l.lender)],
        };
        ways.iter().map(|x| {
            let mut net = self.clone();
            if matches!(x, Claim(_)) {
                net.time(net.b.now.max(l.deadline))
            }
            net.must(&[(n, *x)]);
            net.finish()
        }).sum()
    }
    /// What everybody gained in the end, by the sentences of the design. The steps are not looked at.
    fn fair(&self) {
        let mut gain = [[0i128; 2]; 5];
        for (n, l) in self.b.loans.iter().enumerate() {
            let (d, maker) = (&self.rules.deals[n], self.rules.makers[n]);
            let (kind, coll) = (d.kind as usize, 1 - d.kind as usize);
            let (p, c, r) = (d.p as i128, d.c as i128, d.r as i128);
            let fee = (p + 99) / 100;
            if l.phase == REPAID || l.phase == DEFAULTED {
                gain[l.borrower][kind] += p;
                gain[l.lender][kind] -= p + fee;
                gain[HOUSE][kind] += fee;
                gain[l.borrower][coll] -= c;
                gain[if l.phase == REPAID { l.borrower } else { l.lender }][coll] += c
            }
            if l.phase == REPAID {
                gain[l.payer][kind] -= r;
                gain[l.lender][kind] += r
            }
            // The receipt stays for ever; every deposit of U comes back to the maker.
            for (p, times) in l.deposits.iter().enumerate() {
                let all = times * self.rules.u_deposit as i128;
                gain[p][0] -= all;
                gain[maker][0] += if l.phase == 0 { 0 } else { all }
            }
            gain[maker][0] -= if l.phase == 0 { 0 } else { self.rules.deposit as i128 }
        }
        for (p, g) in gain.iter().enumerate() {
            for coin in [0, 1] {
                assert_eq!(self.b.have[p][coin] - self.start[p][coin], g[coin], "person {p}, coin {coin}: {:?}", self.b.loans)
            }
        }
    }
}
/// The bytes of the whole transaction with its signatures.
fn size(m: &Message) -> usize {
    1 + 64 * m.header.num_required_signatures as usize + m.serialize().len()
}
fn why(e: TransactionError) -> Why {
    match e {
        TransactionError::InstructionError(i, InstructionError::Custom(c)) => (i as usize, No::Code(c)),
        TransactionError::InstructionError(i, x) => (i as usize, No::Other(format!("{x:?}"))),
        x => (usize::MAX, No::Other(format!("{x:?}"))),
    }
}
/// The 129 bytes, written out from the table in the design.
fn record(d: &Deal, l: &Loan, who: &[K; 5], bump: u8) -> Vec<u8> {
    let mut v = vec![l.phase];
    v.extend(d.terms());
    v.extend(l.deadline.to_le_bytes());
    v.extend(l.ended.to_le_bytes());
    v.extend(who[l.borrower].as_ref());
    v.extend(who[l.lender].as_ref());
    v.extend(d.id.to_le_bytes());
    v.push(bump);
    v.extend(l.owed.to_le_bytes());
    v.push(l.paid as u8);
    v
}
fn orders<T: Copy>(v: &[T]) -> Vec<Vec<T>> {
    if v.is_empty() {
        return vec![vec![]];
    }
    let mut all = vec![];
    for i in 0..v.len() {
        let mut rest = v.to_vec();
        let first = rest.remove(i);
        for mut o in orders(&rest) {
            o.insert(0, first);
            all.push(o)
        }
    }
    all
}

// ---------------------------------------------------------------- (a) every order

/// Everything that maker, taker, second taker, lender, payer and stranger could send. An offer comes with
/// its USDC account, as an app sends it.
fn everything(net: &Net) -> Vec<Vec<(usize, Do)>> {
    let mut v = vec![vec![U(STRANGER)], vec![U(MAKER), Create], vec![Cancel(MAKER)], vec![Cancel(TAKER)]];
    v.extend([MAKER, TAKER, SECOND].map(|p| vec![Accept(p)]));
    let pays = [(MAKER, TAKER), (TAKER, TAKER), (STRANGER, TAKER), (SECOND, SECOND), (STRANGER, SECOND), (STRANGER, MAKER)];
    v.extend(pays.map(|(p, taker)| vec![Repay(p, taker)]));
    v.extend([MAKER, TAKER, SECOND, STRANGER].map(|p| vec![Claim(p)]));
    for coin in [SOL, USDC] {
        v.extend([MAKER, TAKER, SECOND, STRANGER].map(|p| vec![Pay(coin, p)]))
    }
    v.extend([MAKER, TAKER].map(|p| vec![Refund(p)]));
    // In a borrower's offer the payer does not name the taker: equal calls are kept once.
    let mut seen = vec![];
    v.retain(|x| {
        let calls: Vec<I> = x.iter().map(|x| net.call(0, *x)).collect();
        let new = !seen.contains(&calls);
        seen.push(calls);
        new
    });
    v.into_iter().map(|x| x.into_iter().map(|x| (0, x)).collect()).collect()
}
/// P, C, R and T.
type Terms = (u64, u64, u64, u32);
const ORDINARY: [Terms; 3] = [(1_000_000_001, 2_000_000_003, 1_100_000_007, 0), (1_000_000_001, 2_000_000_003, 1_100_000_007, 1), (1_000_000_001, 2_000_000_003, 1_100_000_007, 2)];
/// One amount is zero, then all of them.
const ZEROS: [Terms; 4] = [(0, 2_000_000_003, 1_100_000_007, 1), (1_000_000_001, 0, 1_100_000_007, 1), (1_000_000_001, 2_000_000_003, 0, 1), (0, 0, 0, 1)];
/// Separate transactions. From an address without an offer every state is visited that any sequence of
/// these calls can reach, however long it is, and in every state every call is tried. The clock runs only
/// while the loan is active and stops one second after the deadline, and a stranger makes the USDC account
/// again at most twice: without such limits there would be no end. In every state every pair of calls is
/// also sent as one transaction, and the loan is finished in every way.
fn apart(side: u8, kind: u8, deals: &[Terms]) {
    let (mut states, mut done, mut refused, mut pairs, mut ways) = (0, 0, 0, 0, 0);
    let mut beats: BTreeSet<(Do, Do)> = BTreeSet::new();
    let mut codes: BTreeMap<u32, u32> = BTreeMap::new();
    for (p, c, r, t) in deals {
        let first = Net::new(false, |w| vec![Deal { p: *p, c: *c, r: *r, ..deal(w, MAKER, TAKER, side, kind, *t, 7) }]);
        let steps = everything(&first);
        let mut seen = HashSet::from([first.b.clone()]);
        let mut todo = vec![first];
        while let Some(mut net) = todo.pop() {
            states += 1;
            ways += net.finish();
            let l = net.b.loans[0].clone();
            let mut next = vec![];
            if l.phase == 2 && net.b.now <= l.deadline {
                let mut later = net.clone();
                later.time(net.b.now + 1);
                next.push(later)
            }
            let mut works = vec![];
            for x in &steps {
                if x[0].1 == U(STRANGER) && l.usdc.is_none() && l.deposits[STRANGER] == 2 {
                    continue;
                }
                match net.expect(x) {
                    Ok(_) => {
                        let mut after = net.clone();
                        after.must(x);
                        done += 1;
                        works.push(x);
                        next.push(after)
                    }
                    Err((_, c)) => {
                        net.must_not(x);
                        refused += 1;
                        *codes.entry(c[0]).or_default() += 1
                    }
                }
            }
            // Two at the same time, in one transaction. If the first is refused the second cannot matter.
            for x in &works {
                for y in &steps {
                    if !net.clone().all(&[&x[..], y].concat()) && works.contains(&y) {
                        beats.insert((x[x.len() - 1].1, y[y.len() - 1].1));
                    }
                    pairs += 1
                }
            }
            for n in next {
                if seen.insert(n.b.clone()) {
                    todo.push(n)
                }
            }
        }
    }
    println!("{side} {kind}: {states} states, {done} calls done, {refused} refused {codes:?}, {pairs} pairs, {} races, {ways} finished", beats.len());
    // The races that the design is about were really seen, with either one as the winner.
    let (borrower, lender) = if side == BORROWER { (MAKER, TAKER) } else { (TAKER, MAKER) };
    for (x, y) in [
        (Cancel(MAKER), Accept(TAKER)),
        (Accept(TAKER), Accept(SECOND)),
        (Accept(TAKER), Accept(MAKER)),
        (Repay(STRANGER, TAKER), Claim(lender)),
        (Repay(borrower, TAKER), Claim(lender)),
        (Repay(borrower, TAKER), Repay(STRANGER, TAKER)),
        (Repay(STRANGER, TAKER), Repay(lender, TAKER)),
    ] {
        assert!(beats.contains(&(x, y)) && beats.contains(&(y, x)), "never seen: {x:?} against {y:?}")
    }
    for code in [0, 102, 104, 105, 106, 107, 109] {
        // In a borrower's offer the borrower is the maker, whoever has taken it: 106 cannot happen.
        assert!(codes.contains_key(&code) != (code == 106 && side == BORROWER), "refused with {code}?")
    }
    assert!(states > 100 && done > 500 && refused > 2000 && pairs > 10_000 && ways > states)
}

/// The moments from which every order of three calls is sent.
fn moments(side: u8, kind: u8) -> Vec<(&'static str, Net)> {
    let lender = if side == BORROWER { TAKER } else { MAKER };
    let offer = [(0, U(MAKER)), (0, Create)];
    let mut v = vec![];
    for (name, t) in [("no offer, T = 0", 0), ("no offer", 1)] {
        v.push((name, Net::one(side, kind, t)))
    }
    for (name, t) in [("offer, T = 0", 0), ("offer", 1)] {
        let mut n = Net::one(side, kind, t);
        n.must(&offer);
        v.push((name, n))
    }
    let mut n = v[3].1.clone();
    n.must(&[(0, Accept(TAKER))]);
    for name in ["one second before the deadline", "at the deadline", "one second after"] {
        v.push((name, n.clone()));
        n.time(n.b.now + 1)
    }
    for (name, all_paid, from, x) in [
        ("repaid", "repaid and paid out", 5, Repay(STRANGER, TAKER)),
        ("defaulted", "defaulted and paid out", 5, Claim(lender)),
        ("cancelled", "cancelled and paid out", 3, Cancel(MAKER)),
    ] {
        let mut n = v[from].1.clone();
        n.must(&[(0, x)]);
        v.push((name, n.clone()));
        n.close(0);
        v.push((all_paid, n))
    }
    v
}
/// One transaction. Every three calls in every order, also the same one twice or three times.
fn together(side: u8, kind: u8) {
    for (name, mut net) in moments(side, kind) {
        let steps = everything(&net);
        let (mut done, mut refused) = (0, 0);
        let mut ends = HashSet::new();
        for x in &steps {
            for y in &steps {
                for z in &steps {
                    let list = [&x[..], y, z].concat();
                    if net.expect(&list).is_err() {
                        net.must_not(&list); // nothing changed: `must_not` has compared everything
                        refused += 1;
                        continue;
                    }
                    let mut after = net.clone();
                    after.must(&list);
                    done += 1;
                    if ends.insert(after.b.clone()) {
                        after.finish();
                    }
                }
            }
        }
        println!("{side} {kind} {name}: {done} done with {} results, {refused} refused", ends.len());
        assert!(done + refused == steps.len().pow(3) && steps.len() > 20 && done > 5)
    }
}
macro_rules! every_shape {
    ($($apart:ident $zeros:ident $together:ident $side:literal $kind:literal;)*) => {$(
        #[test]
        fn $apart() {
            apart($side, $kind, &ORDINARY)
        }
        #[test]
        fn $zeros() {
            apart($side, $kind, &ZEROS)
        }
        #[test]
        fn $together() {
            together($side, $kind)
        }
    )*};
}
every_shape! {
    any_sequence_borrower_wants_sol zeros_borrower_wants_sol three_in_one_borrower_wants_sol 0 0;
    any_sequence_borrower_wants_usdc zeros_borrower_wants_usdc three_in_one_borrower_wants_usdc 0 1;
    any_sequence_lender_gives_sol zeros_lender_gives_sol three_in_one_lender_gives_sol 1 0;
    any_sequence_lender_gives_usdc zeros_lender_gives_usdc three_in_one_lender_gives_usdc 1 1;
}

/// Two people press the button in the same second and each pays its own network fee: the late one loses
/// that fee and nothing else. Real signatures.
#[test]
fn the_loser_pays_only_the_network_fee() {
    let mut races = 0;
    for (side, kind) in SHAPES {
        let (borrower, lender) = if side == BORROWER { (MAKER, TAKER) } else { (TAKER, MAKER) };
        let offer = vec![U(MAKER), Create];
        let taken = [&offer[..], &[Accept(TAKER)]].concat();
        for (before, winner, loser, person) in [
            (&offer[..], Cancel(MAKER), Accept(TAKER), TAKER),
            (&offer, Accept(TAKER), Cancel(MAKER), MAKER),
            (&offer, Accept(TAKER), Accept(SECOND), SECOND),
            (&offer, Accept(SECOND), Accept(TAKER), TAKER),
            (&offer, Accept(MAKER), Accept(TAKER), TAKER),
            (&taken, Repay(STRANGER, TAKER), Repay(borrower, TAKER), borrower),
            (&taken, Repay(borrower, TAKER), Repay(STRANGER, TAKER), STRANGER),
            (&taken, Repay(borrower, TAKER), Claim(lender), lender),
            (&taken, Claim(lender), Repay(borrower, TAKER), borrower),
            (&taken, Claim(lender), Repay(STRANGER, TAKER), STRANGER),
            (&offer[..1], Create, Create, MAKER),
        ] {
            let mut net = Net::new(true, |w| vec![deal(w, MAKER, TAKER, side, kind, 0, 7)]);
            for x in before {
                net.must(&[(0, *x)])
            }
            assert!(net.expect(&[(0, loser)]).is_ok(), "the loser alone would have won");
            net.must(&[(0, winner)]);
            let call = net.call(0, loser);
            let got = net.send_as(net.rules.who[person], &[call]);
            assert_eq!(got, Err((0, No::Code(if loser == Create { 0 } else { 105 }))), "{winner:?} then {loser:?}");
            net.b.give(person, SOL, -FEE);
            net.start[person][0] -= FEE;
            net.same();
            net.finish();
            races += 1
        }
    }
    assert_eq!(races, 44)
}

/// The maker has signed two versions of one offer, with the same number. The first that arrives counts. An
/// accept or a repayment that was signed for the other version does nothing.
#[test]
fn two_versions_of_one_offer() {
    let mut versions = 0;
    for (side, kind) in SHAPES {
        let mut net = Net::one(side, kind, 0);
        let (d, stranger) = (net.rules.deals[0], net.rules.who[STRANGER]);
        let others = [
            Deal { p: d.p - 1, ..d }, Deal { c: d.c - 1, ..d }, Deal { r: d.r + 1, ..d }, Deal { t: 1, ..d },
            Deal { side: 1 - side, ..d }, Deal { kind: 1 - kind, ..d },
        ];
        net.must(&[(0, U(MAKER))]);
        let refused = |net: &mut Net, call: I, codes: &[u32]| {
            let got = net.send(&[call]);
            assert!(matches!(got, Err((0, No::Code(c))) if codes.contains(&c)), "{got:?}")
        };
        // With another side or coin other accounts are listed too, so 102 is also right.
        let codes = |i: usize| if i < 4 { &[106][..] } else { &[106, 102] };
        for (i, o) in others.iter().enumerate() {
            let mut n = net.clone();
            n.send(&[o.create()]).unwrap();
            refused(&mut n, d.create(), &[0]);
            refused(&mut n, d.accept(), codes(i));
            n.send(&[o.accept()]).unwrap();
            refused(&mut n, d.repay(stranger), &[106]);
            n.send(&[o.repay(stranger)]).unwrap();
        }
        net.must(&[(0, Create)]);
        for (i, o) in others.iter().enumerate() {
            refused(&mut net, o.create(), &[0]);
            refused(&mut net, o.accept(), codes(i));
            net.same()
        }
        net.must(&[(0, Accept(TAKER))]);
        for o in &others {
            refused(&mut net, o.repay(stranger), &[106]);
            net.same();
            versions += 1
        }
        net.finish();
    }
    assert_eq!(versions, 24)
}

// ---------------------------------------------------------------- (b) whole lives in one transaction

/// The calls of a whole life with T = 0.
fn life(net: &Net, end: u8) -> Vec<(usize, Do)> {
    let taken = |x: Do| vec![U(MAKER), Create, Accept(TAKER), x];
    let mut v = match end {
        REPAID => taken(Repay(STRANGER, TAKER)),
        DEFAULTED => taken(Claim(if net.rules.deals[0].side == BORROWER { TAKER } else { MAKER })),
        _ => vec![U(MAKER), Create, Cancel(MAKER)],
    };
    // Who is paid depends on who has taken the offer, so the book is asked after these calls.
    let mut after = net.clone();
    after.b = net.expect(&v.iter().map(|x| (0, *x)).collect::<Vec<_>>()).unwrap();
    v.extend(after.end(0, end));
    v.into_iter().map(|x| (0, x)).collect()
}
/// A loan is born, taken, ended, paid out and refunded inside one transaction, and only the orders that
/// make sense work. In every other order the whole transaction does nothing.
#[test]
fn a_whole_life_in_one_transaction_in_every_order() {
    let (mut done, mut all) = (0, 0);
    for (side, kind) in SHAPES {
        for end in [REPAID, DEFAULTED, CANCELLED] {
            let net = Net::one(side, kind, 0);
            let mut good = 0;
            for list in orders(&life(&net, end)) {
                let mut n = net.clone();
                all += 1;
                if n.all(&list) {
                    n.close_again();
                    n.fair();
                    good += 1
                }
            }
            // The two payouts may change places. When no SOL is owed, the refund may also come before the
            // empty SOL payout.
            let coll = 1 - kind;
            let stake = if side == BORROWER { coll } else { kind };
            let sol_owed = end == REPAID || (if end == DEFAULTED { coll } else { stake }) == SOL;
            assert_eq!(good, if sol_owed { 2 } else { 3 }, "{side} {kind} {end}");
            done += good
        }
    }
    assert_eq!((done, all), (28, 4 * (5040 + 5040 + 720)))
}
impl Net {
    /// After a whole life nothing is inside and nothing more can be taken.
    fn close_again(&mut self) {
        let l = self.b.loans[0].clone();
        assert_eq!((l.owed, l.usdc, l.paid, l.sol), (0, None, true, self.rules.deposit));
        for p in [MAKER, TAKER, STRANGER, HOUSE] {
            let have = self.b.have;
            self.must(&[(0, Pay(SOL, p)), (0, Refund(p))]);
            assert_eq!(have, self.b.have)
        }
    }
}
/// The same life with real signatures, cut into transactions at every possible place.
#[test]
fn a_life_cut_into_transactions_in_every_way() {
    let mut lives = 0;
    for (side, kind) in SHAPES {
        for end in [REPAID, DEFAULTED, CANCELLED] {
            let net = Net::new(true, |w| vec![deal(w, MAKER, TAKER, side, kind, 0, 7)]);
            let list = life(&net, end);
            for cuts in 0..1u32 << (list.len() - 1) {
                let mut n = net.clone();
                let mut from = 0;
                for i in 1..=list.len() {
                    if i == list.len() || cuts >> (i - 1) & 1 == 1 {
                        n.must(&list[from..i]);
                        from = i
                    }
                }
                n.fair();
                lives += 1
            }
        }
    }
    assert_eq!(lives, 4 * (64 + 64 + 32))
}
/// The last call of a transaction fails: everything before it is undone, and the same calls without it
/// still work afterwards.
#[test]
fn a_failing_last_call_undoes_everything() {
    let mut undone = 0;
    for (side, kind) in SHAPES {
        for end in [REPAID, DEFAULTED, CANCELLED] {
            let mut net = Net::one(side, kind, 0);
            let list = life(&net, end);
            let who = net.rules.who;
            let nothing = ix(PROGRAM, vec![], vec![9]);
            for from in 0..list.len() {
                for to in from + 1..=list.len() {
                    let good: Vec<I> = list[from..to].iter().map(|(n, x)| net.call(*n, *x)).collect();
                    for (bad, code) in [
                        (nothing.clone(), 101),
                        (sol(who[STRANGER], who[MAKER], u64::MAX), 1),
                        (usdc(who[STRANGER], who[MAKER], u64::MAX), 1),
                    ] {
                        let got = net.send(&[&good[..], &[bad]].concat());
                        assert_eq!(got, Err((to - from, No::Code(code))));
                        net.same();
                        undone += 1
                    }
                }
                net.must(&list[from..=from])
            }
            net.fair()
        }
    }
    assert_eq!(undone, 4 * 3 * (28 + 28 + 21))
}
/// A borrower without money repays with what it has borrowed in the same transaction, itself or through a
/// friend. When the borrowed money is gone it cannot.
#[test]
fn the_borrowed_money_is_used_for_the_repayment() {
    // SOL that a wallet keeps, so that the network lets it exist.
    let keep = |kind: u8| if kind == SOL { 10_000_000 } else { 0 };
    let mut scenes = 0;
    for (side, kind) in SHAPES {
        for free in [false, true] {
            for friend in [false, true] {
                let mut net = Net::new(false, |w| {
                    let d = deal(w, MAKER, TAKER, side, kind, 0, 7);
                    vec![if free { Deal { r: d.p, ..d } } else { d }]
                });
                let d = net.rules.deals[0];
                let borrower = if side == BORROWER { MAKER } else { TAKER };
                net.must(&[(0, U(MAKER)), (0, Create)]);
                net.drain(borrower, kind, keep(kind) + d.r - d.p);
                net.drain(STRANGER, kind, keep(kind));
                let payer = if friend { STRANGER } else { borrower };
                let who = net.rules.who;
                let move_all = |to: usize| {
                    let (a, b) = (who[borrower], who[to]);
                    if kind == SOL { sol(a, b, d.r) } else { usdc(a, b, d.r) }
                };
                let accept = net.call(0, Accept(TAKER));
                let repay = net.call(0, Repay(payer, TAKER));
                // The borrower gives the money away first: nothing happens at all.
                let gone = [accept.clone(), move_all(SECOND), repay.clone()];
                assert_eq!(net.send(&gone), Err((2, No::Code(1))));
                net.same();
                if friend {
                    assert_eq!(net.send(&[accept.clone(), move_all(STRANGER), repay]).map(|_| ()), Ok(()));
                    net.b.step(&net.rules, 0, Accept(TAKER)).unwrap();
                    for (p, x) in [(borrower, -(d.r as i128)), (STRANGER, d.r as i128)] {
                        net.b.give(p, kind, x);
                        net.start[p][kind as usize] += x
                    }
                    net.b.step(&net.rules, 0, Repay(STRANGER, TAKER)).unwrap();
                    net.same()
                } else {
                    net.must(&[(0, Accept(TAKER)), (0, Repay(borrower, TAKER))])
                }
                // Nothing is left of the borrowed coin, and the collateral is waiting.
                assert_eq!(net.b.have[borrower][kind as usize], keep(kind) as i128);
                net.finish();
                scenes += 1
            }
        }
    }
    assert_eq!(scenes, 16)
}

// ---------------------------------------------------------------- (c) several loans

/// A chain in one transaction: the borrower takes a new loan to repay the old one, and the old lender
/// lends the repayment on to somebody else. Neither has any other money. In a wrong order nothing happens.
#[test]
fn a_new_loan_repays_the_old_one() {
    let mut chains = 0;
    for kind in [SOL, USDC] {
        for old_side in [BORROWER, LENDER] {
            let mut net = Net::new(false, |w| {
                let (maker, taker) = if old_side == BORROWER { (0, 1) } else { (1, 0) };
                vec![
                    deal(w, maker, taker, old_side, kind, 1000, 1),
                    Deal { p: 1_300_000_000, r: 1_500_000_000, ..deal(w, 2, 0, LENDER, kind, 1000, 1) },
                    deal(w, 3, 1, BORROWER, kind, 1000, 1),
                ]
            });
            let taker = if old_side == BORROWER { 1 } else { 0 };
            for n in 0..3 {
                net.must(&[(n, U(net.rules.makers[n])), (n, Create)])
            }
            net.must(&[(0, Accept(taker))]);
            let keep = if kind == SOL { 10_000_000 } else { 0 };
            net.drain(0, kind, keep);
            net.drain(1, kind, keep);
            let chain = [(1, Accept(0)), (0, Repay(0, taker)), (0, Pay(kind, 1)), (2, Accept(1)), (0, Pay(1 - kind, 0))];
            for (x, y, at) in [(0, 1, 0), (2, 3, 2), (1, 3, 1)] {
                let mut wrong = chain;
                wrong.swap(x, y);
                let calls: Vec<I> = wrong.iter().map(|(n, x)| net.call(*n, *x)).collect();
                assert_eq!(net.send(&calls), Err((at, No::Code(1))));
                net.same()
            }
            net.must(&chain);
            assert_eq!(net.b.loans.iter().map(|l| l.phase).collect::<Vec<_>>(), [3, 2, 2]);
            assert_eq!(net.finish(), 4);
            chains += 1
        }
    }
    assert_eq!(chains, 4)
}

/// Says which trace failed.
struct Name(String);
impl Drop for Name {
    fn drop(&mut self) {
        if std::thread::panicking() {
            eprintln!("in {}", self.0)
        }
    }
}
struct Dice(u64);
impl Dice {
    fn to(&mut self, n: usize) -> usize {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        ((z ^ (z >> 31)) % n as u64) as usize
    }
}
/// Every call that could be sent to loan `n`.
fn calls_of(n: usize) -> Vec<(usize, Do)> {
    let mut v = vec![U(MAKER), U(TAKER), Create];
    for p in 0..5 {
        v.extend([Cancel(p), Accept(p), Claim(p), Pay(SOL, p), Pay(USDC, p), Refund(p)]);
        v.extend((0..5).map(|taker| Repay(p, taker)))
    }
    v.into_iter().map(|x| (n, x)).collect()
}
/// The same two people have six loans at once, each is borrower in some and lender in others. Everybody else,
/// also the treasury, may take their offers and repay. Their calls are mixed at random inside the same transactions, valid and invalid ones, and calls in which the loan or
/// its USDC account is exchanged for that of another loan. No loan ever pays with the money of another.
#[test]
fn crossed_loans_of_the_same_people() {
    let traces = std::env::var("LOAN_TRACES").map_or(150, |x| x.parse().unwrap());
    let seed: u64 = std::env::var("LOAN_SEED").map_or(1, |x| x.parse().unwrap());
    let (mut done, mut refused, mut mixed, mut swapped, mut ends) = (0, 0, 0, 0, [0; 6]);
    for t in 0..traces {
        let _name = Name(format!("LOAN_SEED={seed}, trace {t}"));
        let mut dice = Dice(seed * 1_000_000 + t);
        let same_amounts = dice.to(2) == 0;
        let plan: Vec<[usize; 6]> = (0..6).map(|_| [dice.to(2), dice.to(2), dice.to(3), dice.to(1000), dice.to(1000), dice.to(1000)]).collect();
        let mut net = Net::new(false, |w| {
            plan.iter().enumerate().map(|(n, x)| {
                let maker = n % 2;
                let d = deal(w, maker, 1 - maker, x[0] as u8, x[1] as u8, x[2] as u32, n as u64 / 2);
                if same_amounts {
                    return d;
                }
                // One amount in five is zero.
                let [p, c, r] = [x[3], x[4], x[5]].map(|x| x.saturating_sub(200) as u64);
                Deal { p: 1_000_000 * p, c: 1_000_001 * c, r: 1_000_003 * r, ..d }
            }).collect()
        });
        net.hand(STRANGER, HOUSE, USDC, 100_000_000_000);
        for _ in 0..40 {
            if dice.to(4) == 0 {
                net.time(net.b.now + 1)
            }
            // One to four calls; four in five of them fit.
            let (mut list, mut b) = (vec![], net.b.clone());
            for _ in 0..1 + dice.to(4) {
                let all: Vec<_> = (0..6).flat_map(calls_of).collect();
                let good = |x: &&(usize, Do)| b.clone().step(&net.rules, x.0, x.1).is_ok() && !matches!(x.1, U(_));
                let fits: Vec<_> = all.iter().filter(good).copied().collect();
                let from = if dice.to(5) == 0 || fits.is_empty() { &all } else { &fits };
                let x = from[dice.to(from.len())];
                // An offer brings its USDC account.
                let x = if b.loans[x.0].phase == 0 { vec![(x.0, U(MAKER)), (x.0, Create)] } else { vec![x] };
                for x in x {
                    list.push(x);
                    if b.step(&net.rules, x.0, x.1).is_err() {
                        break;
                    }
                }
            }
            let calls = |v: &[(usize, Do)]| v.iter().map(|(n, x)| net.call(*n, *x)).collect::<Vec<_>>();
            while size(&Message::new(&calls(&list), Some(&net.rules.keys[0].pubkey()))) > PACKET - 64 {
                list.pop(); // an exchanged account can be one more key
            }
            // Something that must be refused, behind calls that work.
            let at = dice.to(list.len());
            if net.expect(&list[..=at]).is_ok() {
                let mut calls = calls(&list[..=at]);
                let (mine, other) = (list[at].0, (list[at].0 + 1 + dice.to(5)) % 6);
                let (from, to) = (net.rules.places[mine], net.rules.places[other]);
                let u_is_used = calls[at].accounts.iter().any(|a| a.pubkey == from.1) && !matches!(list[at].1, U(_));
                if u_is_used {
                    let (from, to) = if dice.to(2) == 0 { (from.0, to.0) } else { (from.1, to.1) };
                    calls[at].accounts.iter_mut().filter(|a| a.pubkey == from).for_each(|a| a.pubkey = to);
                    let got = net.send(&calls);
                    assert!(matches!(got, Err((i, No::Code(102 | 104))) if i == at), "{list:?} {at}: {got:?}");
                    net.same();
                    swapped += 1
                }
            }
            if net.all(&list) {
                done += 1;
                mixed += (list.iter().map(|x| x.0).collect::<BTreeSet<_>>().len() > 1) as u32
            } else {
                refused += 1
            }
        }
        // Every open end is finished in one way, chosen by the dice.
        for n in 0..6 {
            let l = net.b.loans[n].clone();
            ends[l.phase as usize] += 1;
            let maker = net.rules.makers[n];
            let taker = if l.borrower == maker { l.lender } else { l.borrower };
            match (l.phase, dice.to(2)) {
                (0, _) => continue,
                (1, _) => net.must(&[(n, Cancel(maker))]),
                (2, 0) => net.must(&[(n, Repay(STRANGER, taker))]),
                (2, _) => {
                    net.time(net.b.now + 2);
                    net.must(&[(n, Claim(l.lender))])
                }
                _ => (),
            }
            net.close(n)
        }
        net.fair()
    }
    println!("{done} done, {mixed} of them with several loans, {refused} refused, {swapped} exchanged, phases {ends:?}");
    assert!(traces < 150 || (done > 2000 && mixed > 1000 && refused > 500 && swapped > 500 && ends[3..].iter().all(|x| *x > 30)))
}

/// One maker has twenty offers with neighbouring and extreme numbers. Each has its own money, whatever
/// happens to the others, and none of the numbers can be used again.
#[test]
fn twenty_offers_of_one_maker() {
    const M: u64 = u64::MAX;
    const IDS: [u64; 20] =
        [0, 1, M, M - 1, 2, 255, 256, 257, 65535, 65536, 1 << 31, 1 << 32, (1 << 32) - 1, 1 << 56, 1 << 63, (1 << 63) - 1, 0xff << 56, 1 << 16 | 1, 0x0102030405060708, 0x0807060504030201];
    for turn in 0..4 {
        let mut net = Net::new(false, |w| {
            let one = |(i, id): (usize, &u64)| {
                let (side, kind) = SHAPES[(i + turn) % 4];
                let d = deal(w, MAKER, 1 + i % 2, side, kind, 1, *id);
                Deal { p: d.p + i as u64, c: d.c + 100 * i as u64, r: d.r + 10_000 * i as u64, ..d }
            };
            IDS.iter().enumerate().map(one).collect()
        });
        let places: BTreeSet<K> = net.rules.places.iter().flat_map(|x| [x.0, x.1]).collect();
        assert_eq!(places.len(), 40);
        for n in (0..20).step_by(2) {
            net.must(&[(n, U(MAKER)), (n, Create), (n + 1, U(MAKER)), (n + 1, Create)])
        }
        let fate = |n: usize| (n / 4 + turn) % 5;
        for n in 0..20 {
            let taker = 1 + n % 2;
            match fate(n) {
                0 => (), // stays open
                1 => net.must(&[(n, Cancel(MAKER))]),
                _ => net.must(&[(n, Accept(taker))]),
            }
        }
        net.time(NOW + 1);
        for n in 0..20 {
            let taker = 1 + n % 2;
            let lender = if net.rules.deals[n].side == BORROWER { taker } else { MAKER };
            match fate(n) {
                2 => net.must(&[(n, Repay(STRANGER, taker))]),
                3 => net.must(&[(n, Claim(lender))]),
                _ => (), // 4 stays active
            }
            net.must_not(&[(n, U(MAKER)), (n, Create)])
        }
        // From both ends of the list, two loans per transaction.
        let ended: Vec<usize> = (0..20).filter(|n| (1..4).contains(&fate(*n))).collect();
        assert_eq!(ended.len(), 12);
        for i in 0..6 {
            let (a, b) = (ended[i], ended[11 - i]);
            let end = |n: usize| net.end(n, net.b.loans[n].phase).map(|x| (n, x));
            let ([a1, a2, a3], [b1, b2, b3]) = (end(a), end(b));
            net.must(&[a1, b2, b1, a2, a3, b3])
        }
        let phases: Vec<u8> = net.b.loans.iter().map(|l| l.phase).collect();
        assert_eq!((1..=5).map(|p| phases.iter().filter(|x| **x == p).count()).collect::<Vec<_>>(), [4; 5]);
        for n in 0..20 {
            let taker = 1 + n % 2;
            match fate(n) {
                0 => net.must(&[(n, Cancel(MAKER))]),
                4 => net.must(&[(n, Repay(taker, taker))]),
                _ => continue,
            }
            net.close(n)
        }
        net.fair();
        for n in 0..20 {
            net.must_not(&[(n, U(MAKER)), (n, Create)])
        }
    }
}

// ---------------------------------------------------------------- (d) too little compute budget

/// A transaction runs out of compute units at every possible place, in steps of 10 units (50 for a whole
/// life) and one by one around the limit. It does everything or nothing, and with enough units it still works.
#[test]
fn too_few_compute_units_do_nothing() {
    let mut table: BTreeMap<String, (u64, u32)> = BTreeMap::new();
    let mut tries = 0;
    for (side, kind) in SHAPES {
        let mut scenes: Vec<(String, Net, Vec<(usize, Do)>)> = vec![];
        for end in [REPAID, DEFAULTED, CANCELLED] {
            let mut net = Net::one(side, kind, 0);
            let list = life(&net, end);
            scenes.push((format!("whole life {end}"), net.clone(), list.clone()));
            for x in &list {
                scenes.push((format!("{:?} end {end}", x.1), net.clone(), vec![*x]));
                net.must(&[*x]);
                if matches!(x.1, Repay(..) | Claim(_) | Cancel(_)) {
                    scenes.push((format!("usual end {end}"), net.clone(), list[list.len() - 3..].to_vec()))
                }
            }
            net.fair()
        }
        for (name, net, list) in scenes {
            let calls: Vec<I> = list.iter().map(|(n, x)| net.call(*n, *x)).collect();
            let with = |limit: u64| [&[budget(limit as u32)], &calls[..]].concat();
            let need = net.clone().send(&with(1_400_000)).unwrap();
            let mut short = net.clone();
            let step = if list.len() > 3 { 50 } else { 10 };
            let limits = (0..need).step_by(step).chain(need.saturating_sub(20)..need + 3);
            let (mut worked, mut failed) = (0, 0);
            for limit in limits {
                tries += 1;
                if limit >= need {
                    let mut n = net.clone();
                    n.send(&with(limit)).unwrap_or_else(|x| panic!("{name}: {limit} of {need}: {x:?}"));
                    n.b = net.expect(&list).unwrap();
                    n.same();
                    worked += 1;
                    continue;
                }
                let got = short.send(&with(limit));
                let Err((_, No::Other(x))) = &got else { panic!("{name}: {limit} of {need}: {got:?}") };
                assert!(["ProgramFailedToComplete", "ComputationalBudgetExceeded"].contains(&&x[..]), "{name}: {limit} of {need}: {x}");
                short.same();
                failed += 1
            }
            assert!(worked == 3 && failed >= 20.min(need));
            short.must(&list);
            let most = table.entry(name).or_default();
            *most = (most.0.max(need), most.1 + failed as u32)
        }
    }
    for (name, (need, failed)) in &table {
        println!("{name:28} needs up to {need:>7}, {failed:>5} smaller limits did nothing")
    }
    println!("{tries} tries");
    assert!(tries > 50_000)
}

// ---------------------------------------------------------------- (e) old signed transactions

/// A person signs now, with a durable nonce, so that the transaction stays valid for ever.
struct Old {
    t: Transaction,
    nonce: K,
}
impl Net {
    fn signed(side: u8, kind: u8, t: u32) -> Self {
        // The second loan has the same people and the same terms.
        Self::new(true, |w| [7, 8].map(|id| deal(w, MAKER, TAKER, side, kind, t, id)).to_vec())
    }
    fn nonce_of(&self, nonce: K) -> [u8; 32] {
        self.vm.get_account(&nonce).unwrap().data[40..72].try_into().unwrap()
    }
    /// The signer pays the network's fee itself. The issuer pays for the nonce account.
    fn sign(&mut self, p: usize, list: &[(usize, Do)]) -> Old {
        let recent = K::from_str_const("SysvarRecentB1ockHashes11111111111111111111");
        let rent = K::from_str_const("SysvarRent111111111111111111111111111111111");
        let (issuer, person) = (self.rules.keys[0].pubkey(), self.rules.who[p]);
        let key = Keypair::new();
        let nonce = key.pubkey();
        let new = [&[0; 4], &2_000_000u64.to_le_bytes()[..], &80u64.to_le_bytes(), SYSTEM.as_ref()].concat();
        let start = [&[6, 0, 0, 0], person.as_ref()].concat();
        let make = [ix(SYSTEM, vec![s(issuer), s(nonce)], new), ix(SYSTEM, vec![w(nonce), ro(recent), ro(rent)], start)];
        self.vm.expire_blockhash();
        let t = Transaction::new(&[&self.rules.keys[0], &key], Message::new(&make, Some(&issuer)), self.vm.latest_blockhash());
        self.vm.send_transaction(t).unwrap();
        let mut calls = vec![ix(SYSTEM, vec![w(nonce), ro(recent), sr(person)], vec![4, 0, 0, 0])];
        calls.extend(list.iter().map(|(n, x)| self.call(*n, *x)));
        let m = Message::new(&calls, Some(&person));
        assert_eq!(m.header.num_required_signatures, 1);
        let t = Transaction::new(&[&self.rules.keys[p + 1]], m, self.nonce_of(nonce).into());
        Old { t, nonce }
    }
    /// Somebody sends the old transaction. `want` is the code of its refusal by the program. Either way it
    /// costs its signer the fee, and it can never be sent again.
    #[track_caller]
    fn land(&mut self, old: &Old, p: usize, list: &[(usize, Do)], want: Option<u32>) {
        for _ in 0..3 {
            self.vm.expire_blockhash() // much later than it was signed
        }
        let before = self.nonce_of(old.nonce);
        let got = self.vm.send_transaction(old.t.clone()).map(|_| ()).map_err(|x| why(x.err));
        self.b.give(p, SOL, -FEE);
        self.start[p][0] -= FEE;
        match want {
            None => {
                assert_eq!(got, Ok(()));
                self.b = self.expect(list).unwrap()
            }
            Some(code) => {
                assert!(matches!(got, Err((_, No::Code(c))) if c == code), "{got:?}");
                assert!(self.expect(list).is_err_and(|x| x.1.contains(&code)))
            }
        }
        self.same();
        assert_ne!(before, self.nonce_of(old.nonce), "the nonce must move");
        self.again(old)
    }
    /// It cannot be sent a second time, and trying costs nothing.
    #[track_caller]
    fn again(&mut self, old: &Old) {
        self.vm.expire_blockhash();
        let got = self.vm.send_transaction(old.t.clone()).map(|_| ()).map_err(|x| x.err);
        assert_eq!(got, Err(TransactionError::BlockhashNotFound));
        self.same()
    }
}
const YEAR: i64 = 31_536_000;

/// Old signatures that are used a year later. Each does exactly what was signed, at most once, or nothing.
#[test]
fn old_signed_calls_used_a_year_later() {
    let mut stories = 0;
    for (side, kind) in SHAPES {
        let (borrower, lender) = if side == BORROWER { (MAKER, TAKER) } else { (TAKER, MAKER) };
        let offer = |n: usize| [(n, U(MAKER)), (n, Create)];
        let (accept, repay, claim, cancel) = ([(0, Accept(TAKER))], [(0, Repay(borrower, TAKER))], [(0, Claim(lender))], [(0, Cancel(MAKER))]);
        let new = |ready: usize| {
            let mut n = Net::signed(side, kind, 1000);
            if ready > 0 {
                n.must(&offer(0))
            }
            if ready > 1 {
                n.must(&accept)
            }
            n
        };
        let mut tell = |n: Net| {
            n.finish();
            stories += 1
        };

        // The offer is still open: the old accept takes it, and the time runs from now.
        let mut n = new(1);
        let old = n.sign(TAKER, &accept);
        n.time(NOW + YEAR);
        n.land(&old, TAKER, &accept, None);
        assert_eq!(n.b.loans[0].deadline, NOW + YEAR + 1000);
        tell(n);

        // The offer was cancelled and replaced by an equal one with a new number: the old accept does not
        // take the new one.
        let mut n = new(1);
        let old = n.sign(TAKER, &accept);
        n.must(&[(0, Cancel(MAKER)), (1, U(MAKER)), (1, Create)]);
        n.land(&old, TAKER, &accept, Some(105));
        assert_eq!(n.b.loans[1].phase, 1);
        tell(n);

        // Somebody else was faster.
        let mut n = new(1);
        let old = n.sign(TAKER, &accept);
        n.must(&[(0, Accept(SECOND))]);
        n.land(&old, TAKER, &accept, Some(105));
        tell(n);

        // An old create that never arrived makes the offer a year later, and its maker can cancel it.
        let mut n = new(0);
        let old = n.sign(MAKER, &offer(0));
        n.time(NOW + YEAR);
        n.land(&old, MAKER, &offer(0), None);
        n.must(&cancel);
        n.close(0);
        tell(n);

        // Two copies of a create were signed with two nonces: only one offer is ever made, also when the
        // first is over and everything is paid.
        for finished in [false, true] {
            let mut n = new(0);
            let (one, two) = (n.sign(MAKER, &offer(0)), n.sign(MAKER, &offer(0)));
            n.land(&one, MAKER, &offer(0), None);
            if finished {
                n.must(&cancel);
                n.close(0)
            }
            n.land(&two, MAKER, &offer(0), Some(0));
            tell(n)
        }

        // An old cancel comes after the accept: the loan goes on.
        let mut n = new(1);
        let old = n.sign(MAKER, &cancel);
        n.must(&accept);
        n.land(&old, MAKER, &cancel, Some(105));
        tell(n);

        // An old repayment works as long as nobody has claimed, and not after that.
        for claimed in [false, true] {
            let mut n = new(2);
            let old = n.sign(borrower, &repay);
            n.time(NOW + YEAR);
            if claimed {
                n.must(&claim)
            }
            n.land(&old, borrower, &repay, claimed.then_some(105));
            tell(n)
        }

        // Two old repayments of two people: the second keeps its money.
        let mut n = new(2);
        let other = [(0, Repay(STRANGER, TAKER))];
        let (one, two) = (n.sign(borrower, &repay), n.sign(STRANGER, &other));
        n.land(&two, STRANGER, &other, None);
        n.land(&one, borrower, &repay, Some(105));
        tell(n);

        // A repayment signed for the first loan does not repay the second, which has the same terms.
        let mut n = new(2);
        n.must(&offer(1));
        n.must(&[(1, Accept(TAKER))]);
        let old = n.sign(borrower, &repay);
        n.must(&other);
        n.land(&old, borrower, &repay, Some(105));
        assert_eq!(n.b.loans[1].phase, 2);
        tell(n);

        // A claim that was signed in advance and sent one second too early does nothing and is used up.
        // The lender signs again.
        let mut n = new(2);
        let (early, late) = (n.sign(lender, &claim), n.sign(lender, &claim));
        n.time(NOW + 999);
        n.land(&early, lender, &claim, Some(107));
        n.time(NOW + 1000);
        n.again(&early);
        n.land(&late, lender, &claim, None);
        tell(n);

        // A claim signed in advance comes after the repayment.
        let mut n = new(2);
        let old = n.sign(lender, &claim);
        n.must(&repay);
        n.time(NOW + YEAR);
        n.land(&old, lender, &claim, Some(105));
        tell(n)
    }
    assert_eq!(stories, 4 * 13)
}
