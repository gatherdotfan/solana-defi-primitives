//! The samples of the developer guide, exactly as printed, on the compiled loan program.
//!
//! GUIDE_RS names the file that `extract.py` took out of the guide. Every loan here is made, moved
//! and read ONLY with the functions of that file. The bench gives the network, the people and
//! their coins. What everybody should get is written here a second time, from the sentences of
//! sections 1 and 6, never with a function of the guide.
#![allow(dead_code)]
include!(env!("GUIDE_RS"));

use solo_loan_tests::{self as bench, Env, No, NOW};
use std::collections::BTreeMap;

const SHAPES: [(u8, u8); 4] = [(0, 0), (0, 1), (1, 0), (1, 1)];
/// P, C, R. The fee of the first, third, fifth, seventh and last one is rounded up.
const AMOUNTS: [[u64; 3]; 10] = [
    [1_000_000_001, 2_000_000_003, 1_100_000_007],
    [1_000_000_000, 10_000_000_000, 1_050_000_000],
    [1, 1, 1],
    [100, 7, 105],
    [101, 9, 90],
    [200, 0, 201],
    [99, 1_000, 0],
    [0, 5, 6],
    [0, 0, 0],
    [54_321_012_345, 12_345_678_901, 65_432_123_456],
];
const DURATION: u32 = 1000;

#[derive(Clone, Copy, PartialEq, Debug)]
enum Way {
    Repay,
    Claim,
    Cancel,
}
use Way::*;

// ---------------------------------------------------------------- the network and the books

fn copy(e: &Env) -> Env {
    Env { vm: e.vm.clone(), keys: e.keys.iter().map(|k| k.insecure_clone()).collect() }
}
fn env() -> Env {
    thread_local!(static BASE: Env = Env::new());
    BASE.with(copy)
}
/// Somebody, a coin, and by how much that balance must change.
type Change = (Address, u8, i128);

/// The network, and what every balance must be.
struct World {
    e: Env,
    want: BTreeMap<(Address, u8), i128>,
}
impl World {
    fn new(who: &[Address]) -> Self {
        let mut w = World { e: env(), want: BTreeMap::new() };
        who.iter().for_each(|k| w.watch(*k));
        w
    }
    fn watch(&mut self, k: Address) {
        for coin in [SOL, USDC] {
            self.want.insert((k, coin), self.e.bal(k, coin));
        }
    }
    /// Every watched balance is what it must be.
    #[track_caller]
    fn check(&self) {
        for ((k, coin), want) in &self.want {
            assert_eq!(self.e.bal(*k, *coin), *want, "coin {coin} of {k}");
        }
    }
    /// One transaction that must work, and must change the balances exactly like this.
    #[track_caller]
    fn tx(&mut self, list: &[Instruction], changes: &[Change]) {
        self.fits(list);
        self.e.ok(list);
        for (k, coin, x) in changes {
            *self.want.get_mut(&(*k, *coin)).expect("not watched") += x;
        }
        self.check()
    }
    /// The transaction is small enough for the real network.
    #[track_caller]
    fn fits(&self, list: &[Instruction]) {
        let m = solana_message::Message::new(list, Some(&self.e.issuer()));
        let size = 1 + 64 * m.header.num_required_signatures as usize + bincode::serialize(&m).unwrap().len();
        assert!(size <= 1232, "{size} bytes do not fit into a transaction");
    }
    /// Spends all USDC of `k` and closes the account, with the Token program.
    fn close_ata(&mut self, k: Address) {
        if !self.e.exists(ata(&k)) {
            return;
        }
        let all = self.e.usdc(k);
        let close = bench::ix(TOKEN, vec![bench::w(ata(&k)), bench::w(k), bench::sr(k)], vec![9]);
        let issuer = self.e.issuer();
        self.e.ok(&[bench::usdc(k, issuer, all), close]);
        assert!(!self.e.exists(ata(&k)));
        self.watch(k)
    }
    /// What a missing USDC account of `k` costs the one who creates it.
    fn price(&self, k: Address) -> i128 {
        if self.e.exists(ata(&k)) { 0 } else { self.deposit(165) }
    }
    fn deposit(&self, len: usize) -> i128 {
        self.e.minimum(len) as i128
    }
}

// ---------------------------------------------------------------- one loan

struct Life {
    w: World,
    side: u8,
    kind: u8,
    p: u64,
    c: u64,
    r: u64,
    t: u32,
    id: u64,
    maker: Address,
    taker: Address,
    payer: Address,
    stranger: Address,
    l: Address,
    phase: u8,
    paid: [bool; 2],
    /// Coins that somebody sent to L and U by mistake.
    stray: [u64; 2],
}
impl Life {
    fn new(side: u8, kind: u8, [p, c, r]: [u64; 3]) -> Self {
        let people = env().people();
        let [maker, taker, payer, stranger] = people[..] else { panic!() };
        Self::between(side, kind, [p, c, r], maker, taker, payer, stranger)
    }
    fn between(side: u8, kind: u8, [p, c, r]: [u64; 3], maker: Address, taker: Address, payer: Address, stranger: Address) -> Self {
        let id = 0x0102_0304_0506_0708 ^ p;
        let l = loan_address(&maker, id);
        let w = World::new(&[maker, taker, payer, stranger, TREASURY, l]);
        Life { w, side, kind, p, c, r, t: DURATION, id, maker, taker, payer, stranger, l, phase: 0, paid: [false; 2], stray: [0; 2] }
    }

    // What the guide says in words.
    fn borrower(&self) -> Address {
        if self.side == 0 { self.maker } else { self.taker }
    }
    fn lender(&self) -> Address {
        if self.side == 0 { self.taker } else { self.maker }
    }
    fn other_coin(&self) -> u8 {
        1 - self.kind
    }
    /// 1%, rounded up.
    fn cost(&self) -> i128 {
        (self.p as i128 + 99) / 100
    }
    fn lender_locks(&self) -> i128 {
        self.p as i128 + self.cost()
    }
    /// Coin and amount that the maker locks.
    fn makers_side(&self) -> (u8, i128) {
        if self.side == 0 { (self.other_coin(), self.c as i128) } else { (self.kind, self.lender_locks()) }
    }
    fn takers_side(&self) -> (u8, i128) {
        if self.side == 1 { (self.other_coin(), self.c as i128) } else { (self.kind, self.lender_locks()) }
    }
    /// Who gets a coin at the end, and how much: the first table of section 6.
    fn gets(&self, coin: u8) -> (Address, i128) {
        let (borrower, lender) = (self.borrower(), self.lender());
        match (self.phase, coin == self.kind) {
            (3, true) => (lender, self.r as i128),
            (3, false) => (borrower, self.c as i128),
            (4, true) => (borrower, 0),
            (4, false) => (lender, self.c as i128),
            (5, _) => (self.maker, if self.makers_side().0 == coin { self.makers_side().1 } else { 0 }),
            _ => panic!("not ended"),
        }
    }
    fn terms(&self) -> [u8; 30] {
        terms(self.side, self.kind, self.p, self.c, self.r, self.t)
    }

    // The steps, each one with the functions of the guide.
    #[track_caller]
    fn read(&self) -> Loan {
        let a = self.w.e.vm.get_account(&self.l).expect("no loan");
        let loan = read_loan(&a.owner, &a.data).expect("not a loan");
        let taken = matches!(self.phase, 2..=4);
        assert_eq!(loan.phase, self.phase);
        assert_eq!(loan.terms, self.terms());
        assert_eq!((loan.side, loan.kind), (self.side, self.kind));
        assert_eq!([loan.principal, loan.collateral, loan.repayment], [self.p, self.c, self.r]);
        assert_eq!(loan.duration, self.t);
        assert_eq!(loan.deadline, if taken { NOW + self.t as i64 } else { 0 });
        assert_eq!(loan.borrower, if taken { self.borrower() } else { self.maker });
        assert_eq!(loan.lender, if taken { self.lender() } else { self.maker });
        // The money inside, against the balances of the network.
        let inside = self.w.e.bal(self.l, SOL) - self.w.deposit(129) - self.stray[0] as i128;
        let from_u = if self.w.e.exists(ata(&self.l)) { 0 } else { self.w.deposit(165) };
        let refunded = self.paid == [true; 2] && inside == 0;
        assert_eq!(loan.sol_owed as i128, if refunded { 0 } else { inside - from_u });
        assert_eq!(loan.usdc_paid, self.paid[1]);
        loan
    }
    /// receiver, owed_at_end and is_paid say what the table says and what the program did.
    #[track_caller]
    fn agree(&self) -> Loan {
        let loan = self.read();
        for coin in [SOL, USDC] {
            if self.phase < 3 {
                assert_eq!(receiver(&loan, coin), None);
                assert_eq!(owed_at_end(&loan, coin), 0);
                assert!(end(self.stranger, self.l, &loan).is_none());
                continue;
            }
            let (to, amount) = self.gets(coin);
            assert_eq!(receiver(&loan, coin), Some(to));
            assert_eq!(owed_at_end(&loan, coin) as i128, amount);
            let paid = self.paid[coin as usize] || (coin == SOL && amount == 0);
            assert_eq!(is_paid(&loan, coin), paid);
        }
        assert_eq!(fee(loan.principal) as i128, self.cost());
        loan
    }
    #[track_caller]
    fn offer(&mut self) {
        let (coin, x) = self.makers_side();
        let (l_, u_) = (self.w.deposit(129), self.w.deposit(165));
        let list = make_offer(self.maker, self.id, &self.terms());
        self.w.tx(&list, &[(self.maker, SOL, -l_ - u_), (self.maker, coin, -x), (self.l, SOL, l_), (self.l, coin, x)]);
        self.phase = 1;
        self.agree();
    }
    #[track_caller]
    fn accept(&mut self) {
        let (borrower, kind) = (self.borrower(), self.kind);
        let (coin, x) = self.takers_side();
        let mut list = vec![];
        let mut changes = vec![
            (self.taker, coin, -x),
            (self.l, coin, x),
            (self.l, kind, -self.lender_locks()),
            (borrower, kind, self.p as i128),
            (TREASURY, kind, self.cost()),
        ];
        if kind == USDC && self.w.price(borrower) > 0 {
            // Without its USDC account the borrower cannot get the principal.
            if self.p > 0 {
                let alone = accept(self.l, self.taker, borrower, &self.terms());
                self.w.e.no(109, &[alone]);
            }
            list.push(create_ata(self.taker, borrower));
            changes.push((self.taker, SOL, -self.w.price(borrower)));
        }
        list.push(accept(self.l, self.taker, borrower, &self.terms()));
        self.w.tx(&list, &changes);
        self.phase = 2;
        self.agree();
    }
    /// The changes of one payout, which is then made.
    fn paid_now(&mut self, coin: u8) -> Vec<Change> {
        let (to, x) = self.gets(coin);
        let x = if self.paid[coin as usize] { 0 } else { x };
        if coin == SOL {
            self.paid[0] = true;
            return vec![(to, SOL, x), (self.l, SOL, -x)];
        }
        let all = x + std::mem::take(&mut self.stray[1]) as i128;
        self.paid[1] = true;
        vec![(to, USDC, all), (self.l, USDC, -all), (self.l, SOL, self.w.deposit(165))]
    }
    /// The changes of the refund. `first`: it was not made before.
    fn refunded_now(&mut self, first: bool) -> Vec<Change> {
        let x = std::mem::take(&mut self.stray[0]) as i128 + if first { self.w.deposit(165) } else { 0 };
        vec![(self.maker, SOL, x), (self.l, SOL, -x)]
    }
    /// Repay, claim or cancel. `comfort`: with the payout that the table in section 7 allows.
    #[track_caller]
    fn finish(&mut self, way: Way, comfort: bool) {
        let (mut list, mut changes, who) = match way {
            Repay => {
                let r = self.r as i128;
                self.phase = 3;
                let i = repay(self.l, self.payer, self.borrower(), &self.terms());
                (vec![i], vec![(self.payer, self.kind, -r), (self.l, self.kind, r)], self.borrower())
            }
            Claim => {
                let i = cancel_or_claim(4, self.lender(), self.l);
                self.w.e.time(NOW + self.t as i64 - 1);
                self.w.e.no(107, &[i.clone()]);
                self.w.e.time(NOW + self.t as i64);
                self.phase = 4;
                (vec![i], vec![], self.lender())
            }
            Cancel => {
                self.phase = 5;
                (vec![cancel_or_claim(1, self.maker, self.l)], vec![], self.maker)
            }
        };
        if comfort {
            // The borrower's own coin at a repay, the lender's at a claim: the collateral.
            let coins = if way == Cancel { vec![USDC, SOL] } else { vec![self.other_coin()] };
            for coin in coins {
                if coin == USDC && self.w.price(who) > 0 {
                    list.push(create_ata(self.payer, who));
                    changes.push((self.payer, SOL, -self.w.price(who)));
                }
                list.push(pay_out(self.l, coin, who));
                changes.extend(self.paid_now(coin));
            }
            if way == Cancel {
                list.push(refund(self.l, self.maker));
                changes.extend(self.refunded_now(true));
            }
        }
        self.w.tx(&list, &changes);
        self.agree();
    }
    /// One payout alone. Nobody else can get it.
    #[track_caller]
    fn pay(&mut self, coin: u8) {
        let loan = self.agree();
        let to = receiver(&loan, coin).unwrap();
        if !self.paid[coin as usize] && owed_at_end(&loan, coin) > 0 {
            for wrong in [self.maker, self.taker, self.payer, self.stranger, TREASURY] {
                if wrong != to {
                    self.w.e.no(102, &[pay_out(self.l, coin, wrong)]);
                }
            }
        }
        let mut list = vec![];
        let mut changes = vec![];
        if coin == USDC && self.w.price(to) > 0 {
            list.push(create_ata(self.payer, to));
            changes.push((self.payer, SOL, -self.w.price(to)));
        }
        list.push(pay_out(self.l, coin, to));
        changes.extend(self.paid_now(coin));
        self.w.tx(&list, &changes);
        self.agree();
    }
    #[track_caller]
    fn refund(&mut self, first: bool) {
        let changes = self.refunded_now(first);
        self.w.tx(&[refund(self.l, self.maker)], &changes);
        self.agree();
    }
    /// `end`, sent by the stranger, from the loan as it is now.
    #[track_caller]
    fn end(&mut self, refunded: bool) {
        let loan = self.agree();
        let list = end(self.stranger, self.l, &loan).unwrap();
        let to = self.gets(USDC).0;
        let mut changes = vec![];
        if !self.paid[1] {
            changes.push((self.stranger, SOL, -self.w.price(to)));
            changes.extend(self.paid_now(USDC));
        }
        changes.extend(self.paid_now(SOL));
        changes.extend(self.refunded_now(!refunded));
        self.w.tx(&list, &changes);
        self.over();
    }
    /// Nothing is left but the receipt.
    #[track_caller]
    fn over(&self) {
        let loan = self.agree();
        assert!(is_paid(&loan, SOL) && is_paid(&loan, USDC));
        assert_eq!(self.w.e.bal(self.l, SOL), self.w.deposit(129));
        assert!(!self.w.e.exists(ata(&self.l)));
    }
}

// ---------------------------------------------------------------- the numbers

/// The example of section 1, its bytes in section 4, and every line of its table.
#[test]
fn the_example() {
    let printed: String = include_str!(env!("GUIDE_TERMS")).split(' ').collect();
    let printed: Vec<u8> =
        (0..printed.len()).step_by(2).map(|i| u8::from_str_radix(&printed[i..i + 2], 16).unwrap()).collect();
    let (dollar, one_sol) = (1_000_000, 1_000_000_000);
    let amounts = [1_000 * dollar, 10 * one_sol, 1_050 * dollar];
    let month = 30 * 24 * 60 * 60;
    assert_eq!(terms(1, 1, amounts[0], amounts[1], amounts[2], month)[..], printed[..]);
    assert_eq!(fee(1_000 * dollar), 10 * dollar);
    assert_eq!(fee(1_000_000_001), 10_000_001);

    for repaid in [true, false] {
        let mut x = Life::new(1, 1, amounts);
        x.t = month;
        let (lender, borrower) = (x.maker, x.taker);
        let start = [x.w.e.usdc(lender), x.w.e.usdc(borrower), x.w.e.usdc(TREASURY)];
        let borrowers_sol = x.w.e.lamports(borrower);
        x.offer();
        assert_eq!(x.w.e.usdc(lender), start[0] - 1_010 * dollar);
        x.accept();
        assert_eq!(x.w.e.usdc(borrower), start[1] + 1_000 * dollar);
        assert_eq!(x.w.e.lamports(borrower), borrowers_sol - 10 * one_sol);
        assert_eq!(x.w.e.usdc(TREASURY), start[2] + 10 * dollar);
        let lenders_sol = x.w.e.lamports(lender);
        x.finish(if repaid { Repay } else { Claim }, false);
        x.end(false);
        if repaid {
            assert_eq!(x.w.e.usdc(lender), start[0] + 40 * dollar);
            assert_eq!(x.w.e.lamports(borrower), borrowers_sol);
        } else {
            let refund = x.w.e.minimum(165);
            assert_eq!(x.w.e.lamports(lender), lenders_sol + 10 * one_sol + refund);
            assert_eq!(x.w.e.usdc(borrower), start[1] + 1_000 * dollar);
        }
    }
}
/// The largest P of section 4: `fee` fits, and the program draws the line at the same place.
#[test]
fn the_largest_principal() {
    let most = 18_264_103_043_276_783_777u64;
    assert!(most.checked_add(fee(most)).is_some());
    assert!((most + 1).checked_add(fee(most + 1)).is_none());
    for side in [0, 1] {
        let mut x = Life::new(side, 1, [most + 1, 5, 5]);
        let offer = make_offer(x.maker, x.id, &x.terms());
        x.w.e.no(108, &offer);
        if side == 0 {
            let mut x = Life::new(0, 1, [most, 5, 5]);
            x.offer();
            x.finish(Cancel, false);
            x.end(false);
        }
    }
}
/// What is not a loan is not read.
#[test]
fn only_loans_are_read() {
    let mut x = Life::new(0, 1, AMOUNTS[0]);
    x.offer();
    let a = x.w.e.vm.get_account(&x.l).unwrap();
    assert!(read_loan(&LOAN_PROGRAM, &a.data).is_some());
    assert!(read_loan(&SYSTEM, &a.data).is_none());
    assert!(read_loan(&LOAN_PROGRAM, &a.data[..128]).is_none());
    assert!(read_loan(&LOAN_PROGRAM, &[&a.data[..], &[0]].concat()).is_none());
    assert!(read_loan(&LOAN_PROGRAM, &[]).is_none());
    for phase in 0..=255 {
        let mut d = a.data.clone();
        d[0] = phase;
        assert_eq!(read_loan(&LOAN_PROGRAM, &d).is_some(), (1..=5).contains(&phase));
    }
}

// ---------------------------------------------------------------- whole lives

/// All amounts, all shapes, all ends, the plain way: the action, then `end`.
#[test]
fn every_amount() {
    let mut lives = 0;
    for amounts in AMOUNTS {
        for (side, kind) in SHAPES {
            for way in [Repay, Claim, Cancel] {
                for comfort in [false, true] {
                    let mut x = Life::new(side, kind, amounts);
                    x.offer();
                    if way != Cancel {
                        x.accept();
                    }
                    x.finish(way, comfort);
                    x.end(comfort && way == Cancel);
                    lives += 1;
                }
            }
        }
    }
    println!("{lives} lives")
}
/// Missing USDC accounts, and payouts that somebody else made before `end`.
#[test]
fn every_way_to_the_end() {
    let mut lives = 0;
    for (side, kind) in SHAPES {
        for way in [Repay, Claim, Cancel] {
            for missing in [false, true] {
                for comfort in [false, true] {
                    for before in [&[][..], &[SOL], &[USDC], &[SOL, USDC], &[USDC, SOL], &[USDC, SOL, 9]] {
                        life(AMOUNTS[lives % 2 * 9], side, kind, way, missing, comfort, before);
                        lives += 1;
                    }
                }
            }
        }
    }
    println!("{lives} lives")
}
/// `missing`: whoever needs no USDC account at a step has none. `before`: payouts by others, 9 = refund.
fn life(amounts: [u64; 3], side: u8, kind: u8, way: Way, missing: bool, comfort: bool, before: &[u8]) {
    let mut x = Life::new(side, kind, amounts);
    let close = |x: &mut Life, who: &[Address]| {
        if missing {
            who.iter().for_each(|k| x.w.close_ata(*k))
        }
    };
    let (maker, taker, payer) = (x.maker, x.taker, x.payer);
    if x.makers_side().0 == SOL {
        close(&mut x, &[maker]);
    }
    x.offer();
    if way != Cancel {
        close(&mut x, &[maker]);
        if x.takers_side().0 == SOL {
            close(&mut x, &[taker]);
        }
        x.accept();
    }
    close(&mut x, &[maker, taker]);
    if kind == SOL || way != Repay {
        close(&mut x, &[payer]);
    }
    x.finish(way, comfort);
    close(&mut x, &[maker, taker, payer]);
    let mut refunded = comfort && way == Cancel;
    for coin in before {
        if *coin == 9 {
            x.refund(!refunded);
            refunded = true;
        } else if *coin == SOL || !x.paid[1] {
            x.pay(*coin);
        }
    }
    if missing && !x.paid[1] {
        assert!(!x.w.e.exists(ata(&x.gets(USDC).0)));
    }
    x.end(refunded);
    // Once more: it works and does nothing.
    x.end(true);
}
/// Somebody makes a payout after the app has read the loan, and before its `end` lands.
#[test]
fn somebody_was_faster() {
    for (side, kind) in SHAPES {
        for way in [Repay, Claim, Cancel] {
            for coin in [SOL, USDC] {
                let mut x = Life::new(side, kind, AMOUNTS[0]);
                x.offer();
                if way != Cancel {
                    x.accept();
                }
                x.finish(way, false);
                let old = end(x.stranger, x.l, &x.read()).unwrap();
                x.pay(coin);
                if coin == USDC {
                    // U is gone. The whole transaction is refused; reading again helps.
                    x.w.e.no(109, &old);
                    x.w.check();
                    x.end(false);
                } else {
                    let mut changes = x.paid_now(USDC);
                    changes.extend(x.refunded_now(true));
                    x.w.tx(&old, &changes);
                    x.over();
                }
            }
        }
    }
}
/// Coins sent to L and U by mistake do not disturb `end`. It also makes the USDC account of a
/// receiver who is owed nothing.
#[test]
fn end_with_stray_coins() {
    for (side, kind) in SHAPES {
        for way in [Repay, Claim, Cancel] {
            for missing in [false, true] {
                let mut x = Life::new(side, kind, AMOUNTS[0]);
                x.offer();
                if way != Cancel {
                    x.accept();
                }
                let (from, l) = (x.stranger, x.l);
                x.w.tx(
                    &[bench::sol(from, l, 777), bench::usdc(from, l, 1)],
                    &[(from, SOL, -777), (l, SOL, 777), (from, USDC, -1), (l, USDC, 1)],
                );
                x.stray = [777, 1];
                x.finish(way, false);
                if missing {
                    for k in [x.maker, x.taker] {
                        x.w.close_ata(k)
                    }
                }
                x.end(false);
            }
        }
    }
}
/// Cancel, payouts and a new offer in one transaction, as section 7 says.
#[test]
fn replace_an_offer() {
    for (side, kind) in SHAPES {
        for poor in [false, true] {
            for payouts in [false, true] {
                let mut x = Life::new(side, kind, AMOUNTS[0]);
                x.offer();
                let (coin, stake) = x.makers_side();
                let (l_, u_) = (x.w.deposit(129), x.w.deposit(165));
                if poor {
                    // Enough for the deposits, not for a second side.
                    let keep = if coin == SOL { l_ + u_ + stake / 2 } else { stake / 2 } as u64;
                    let away = x.w.e.bal(x.maker, coin) as u64 - keep;
                    let issuer = x.w.e.issuer();
                    let send = if coin == SOL { bench::sol } else { bench::usdc };
                    x.w.e.ok(&[send(x.maker, issuer, away)]);
                    x.w.watch(x.maker);
                }
                let (old, old_id) = (x.l, x.id);
                let new = loan_address(&x.maker, old_id + 1);
                x.w.watch(new);
                let mut list = vec![cancel_or_claim(1, x.maker, old)];
                let mut changes = vec![];
                x.phase = 5;
                if payouts {
                    list.extend([pay_out(old, USDC, x.maker), pay_out(old, SOL, x.maker), refund(old, x.maker)]);
                    for coin in [USDC, SOL] {
                        changes.extend(x.paid_now(coin));
                    }
                    changes.extend(x.refunded_now(true));
                }
                let first = list.clone();
                // The old id is used up.
                list.extend(make_offer(x.maker, old_id, &x.terms()));
                x.w.e.no(0, &list);
                let mut list = first;
                list.extend(make_offer(x.maker, old_id + 1, &x.terms()));
                if poor && !payouts {
                    x.w.e.no(1, &list);
                    x.w.check();
                    continue;
                }
                changes.extend([(x.maker, SOL, -l_ - u_), (x.maker, coin, -stake), (new, SOL, l_), (new, coin, stake)]);
                x.w.tx(&list, &changes);
                x.end(payouts);
                // The new offer lives a normal life.
                (x.l, x.id, x.phase, x.paid) = (new, old_id + 1, 1, [false; 2]);
                x.agree();
                x.accept();
                x.finish(Repay, true);
                x.end(false);
            }
        }
    }
}

// ---------------------------------------------------------------- settle

/// Our own record of one loan, as the guide describes it.
#[derive(Default, Clone)]
struct Entry {
    principal_booked: bool,
    end_booked: [bool; 2],
    free: [i128; 2],
}
impl Entry {
    fn add(&mut self, coin: u8, amount: u64) {
        self.free[coin as usize] += amount as i128
    }
}
/// One moment: the loan account, and what had really arrived at the watched party until then.
struct Moment {
    account: Option<(Address, Vec<u8>)>,
    arrived: [i128; 2],
}
struct Film<'a> {
    x: &'a mut Life,
    me: Address,
    arrived: [i128; 2],
    list: Vec<Moment>,
}
impl Film<'_> {
    /// Does one step and measures what it brought to `me`, from the balances of the network.
    /// `coin`: the coin in which this step can bring money that belongs into the books.
    /// `not_ours`: how much of the change is a payment out, or a coin sent by mistake.
    fn step(&mut self, coin: Option<u8>, not_ours: i128, go: impl FnOnce(&mut Life)) {
        let before = [self.x.w.e.bal(self.me, 0), self.x.w.e.bal(self.me, 1)];
        go(self.x);
        if let Some(coin) = coin {
            self.arrived[coin as usize] += self.x.w.e.bal(self.me, coin) - before[coin as usize] - not_ours;
        }
        let account = self.x.w.e.vm.get_account(&self.x.l).map(|a| (a.owner, a.data));
        self.list.push(Moment { account, arrived: self.arrived });
    }
    /// Somebody sends coins to the loan, to its USDC account and to `me`.
    fn stray(&mut self, on: bool) {
        if !on {
            return;
        }
        let (me, u_there) = (self.me, self.x.w.e.exists(ata(&self.x.l)));
        self.step(None, 0, |x| {
            let (from, l) = (x.stranger, x.l);
            x.w.tx(
                &[bench::sol(from, l, 777), bench::sol(from, me, 555), bench::usdc(from, me, 333)],
                &[(from, SOL, -777 - 555), (l, SOL, 777), (me, SOL, 555), (from, USDC, -333), (me, USDC, 333)],
            );
            x.stray[0] += 777;
            if u_there {
                x.w.tx(&[bench::usdc(from, l, 1_000_003)], &[(from, USDC, -1_000_003), (l, USDC, 1_000_003)]);
                x.stray[1] += 1_000_003;
            }
        });
    }
    fn pay(&mut self, coin: u8) {
        let stray = if coin == USDC && self.x.gets(USDC).0 == self.me { self.x.stray[1] as i128 } else { 0 };
        self.step(Some(coin), stray, |x| x.pay(coin));
    }
}
/// `settle` at every possible choice of moments, once or several times each: right after each call
/// the books hold exactly the money that has arrived.
fn replay(film: &[Moment], me: &Address) -> usize {
    let loans: Vec<Option<Loan>> =
        film.iter().map(|m| m.account.as_ref().and_then(|(owner, data)| read_loan(owner, data))).collect();
    for choice in 0u32..1 << film.len() {
        let mut entry = Entry::default();
        for (i, (m, loan)) in film.iter().zip(&loans).enumerate() {
            let Some(loan) = loan else { continue };
            if choice >> i & 1 == 1 {
                for _ in 0..1 + (choice as usize + i) % 3 {
                    settle(&mut entry, loan, me);
                    assert_eq!(entry.free, m.arrived, "moment {i}, choice {choice:b}, phase {}", loan.phase);
                }
            }
        }
    }
    1 << film.len()
}
#[test]
fn settle_books_what_arrives() {
    let (mut films, mut choices, mut most) = (0, 0, 0);
    for (side, kind) in SHAPES {
        for way in [Repay, Claim, Cancel] {
            for order in [[SOL, USDC], [USDC, SOL]] {
                for stray in [false, true] {
                    // me: 0 the maker, 1 the taker, 2 both, 3 nobody of the loan.
                    for role in 0..4 {
                        let amounts = AMOUNTS[[0, 9, 0, 9, 5][films % 5]];
                        let n = film(amounts, side, kind, way, order, stray, role);
                        films += 1;
                        choices += n.0;
                        most = most.max(n.1);
                    }
                }
            }
        }
    }
    println!("{films} films, up to {most} moments, {choices} choices of moments")
}
fn film(amounts: [u64; 3], side: u8, kind: u8, way: Way, order: [u8; 2], stray: bool, role: usize) -> (usize, usize) {
    let mut x = Life::new(side, kind, amounts);
    if role == 2 {
        let (m, p, s) = (x.maker, x.payer, x.stranger);
        x = Life::between(side, kind, amounts, m, m, p, s);
    }
    let me = [x.maker, x.taker, x.maker, x.payer][role];
    if me != x.payer && way == Repay && stray {
        x.payer = x.borrower() // the borrower itself repays
    }
    let (borrower, lender, lender_locks) = (x.borrower(), x.lender(), x.lender_locks());
    let mut f = Film { x: &mut x, me, arrived: [0; 2], list: vec![] };
    f.step(None, 0, |_| ());
    f.step(None, 0, |x| x.offer());
    f.stray(stray);
    if way != Cancel {
        // In the coin of P the borrower only receives. Only a lender who takes pays in that coin.
        let out = if me == lender && side == 0 { -lender_locks } else { 0 };
        let mine = me == borrower || me == lender;
        f.step(if mine { Some(kind) } else { None }, out, |x| x.accept());
        f.stray(stray);
    }
    f.step(None, 0, |x| x.finish(way, false));
    f.stray(stray);
    for coin in order {
        f.pay(coin);
    }
    f.stray(stray); // SOL only: U is closed
    f.step(None, 0, |x| x.refund(true)); // extra money, not in the books
    if stray {
        // U comes back to life, and is paid out a second time: the same person gets it.
        f.step(None, 0, |x| {
            let (from, l) = (x.stranger, x.l);
            let rent = x.w.deposit(165);
            x.w.tx(
                &[create_ata(from, l), bench::usdc(from, l, 41)],
                &[(from, SOL, -rent), (from, USDC, -41), (l, USDC, 41)],
            );
            x.stray[1] += 41;
        });
        f.pay(USDC);
        f.step(None, 0, |x| x.refund(true));
    }
    let film = f.list;
    // The film really brought what the table says.
    let last = film.last().unwrap().arrived;
    let mut want = [0; 2];
    if way != Cancel && me == borrower {
        want[kind as usize] += x.p as i128;
    }
    for coin in [SOL, USDC] {
        let (to, amount) = x.gets(coin);
        if to == me {
            want[coin as usize] += amount;
        }
    }
    assert_eq!(last, want);
    (replay(&film, &me), film.len())
}

// ---------------------------------------------------------------- the CPI sample

const HAND: Address = Address::new_from_array([80; 32]);

/// The address with which the program `hand` borrows for `owner`.
fn hand(owner: &Address) -> (Address, u8) {
    Address::find_program_address(&[b"hand", owner.as_ref()], &HAND)
}
/// The call that runs `repay_by_cpi`: its accounts in the order in which the sample takes them.
fn repay_through(owner: &Address, l: Address, terms: &[u8; 30]) -> Instruction {
    let (h, bump) = hand(owner);
    Instruction {
        program_id: HAND,
        accounts: vec![
            writable(h),
            writable(l),
            writable(ata(&l)),
            writable(ata(&h)),
            readonly(SYSTEM),
            readonly(TOKEN),
            readonly(LOAN_PROGRAM),
        ],
        data: [&[0][..], terms, owner.as_ref(), &[bump], l.as_ref()].concat(),
    }
}
/// Any other action of the guide, signed by the hand.
fn through(owner: &Address, mut call: Instruction) -> Instruction {
    let (h, bump) = hand(owner);
    assert_eq!((call.program_id, call.accounts[0].pubkey, call.accounts[0].is_signer), (LOAN_PROGRAM, h, true));
    call.accounts[0].is_signer = false;
    call.accounts.push(readonly(LOAN_PROGRAM));
    Instruction { program_id: HAND, accounts: call.accounts, data: [&[1][..], owner.as_ref(), &[bump], &call.data].concat() }
}
#[test]
fn repay_by_cpi_repays() {
    let file = std::env::var("HAND_PROGRAM").unwrap_or("hand/target/deploy/hand.so".into());
    let file = std::fs::read(&file).unwrap_or_else(|e| panic!("{file}: {e}"));
    let mut loans = 0;
    for amounts in [AMOUNTS[0], AMOUNTS[4], AMOUNTS[9]] {
        for (side, kind) in SHAPES {
            for late in [false, true] {
                for comfort in [false, true] {
                    let people = env().people();
                    let [owner, other, payer, stranger] = people[..] else { panic!() };
                    let (h, bump) = hand(&owner);
                    let (maker, taker) = if side == 0 { (h, other) } else { (other, h) };
                    let mut x = Life::between(side, kind, amounts, maker, taker, payer, stranger);
                    x.w.e.vm.add_program(HAND, &file).unwrap();
                    let issuer = x.w.e.issuer();
                    x.w.e.ok(&[
                        bench::sol(stranger, h, 90_000_000_000),
                        create_ata(issuer, h),
                        bench::usdc(stranger, h, 500_000_000_000),
                    ]);
                    x.w.watch(h);
                    x.w.watch(stranger);
                    let (l_, u_) = (x.w.deposit(129), x.w.deposit(165));
                    let (p, r) = (x.p as i128, x.r as i128);
                    // The offer and the accept, each time with the PDA on its side.
                    let (coin, stake) = x.makers_side();
                    let [_, create] = make_offer(maker, x.id, &x.terms());
                    let create = if side == 0 { through(&owner, create) } else { create };
                    x.w.tx(
                        &[create_ata(stranger, x.l), create],
                        &[(stranger, SOL, -u_), (maker, SOL, -l_), (maker, coin, -stake), (x.l, SOL, l_), (x.l, coin, stake)],
                    );
                    x.phase = 1;
                    x.agree();
                    let (coin, stake) = x.takers_side();
                    let i = accept(x.l, taker, h, &x.terms());
                    let i = if side == 1 { through(&owner, i) } else { i };
                    let locks = x.lender_locks();
                    let cost = x.cost();
                    x.w.tx(
                        &[i],
                        &[(taker, coin, -stake), (x.l, coin, stake), (x.l, kind, -locks), (h, kind, p), (TREASURY, kind, cost)],
                    );
                    x.phase = 2;
                    x.agree();
                    if late {
                        x.w.e.time(NOW + x.t as i64 + 5);
                    }

                    // Wrong uses are refused: other terms, a missing account, another bump.
                    let good = repay_through(&owner, x.l, &x.terms());
                    let wrong = terms(side, kind, x.p, x.c, x.r + 1, x.t);
                    x.w.e.no(106, &[repay_through(&owner, x.l, &wrong)]);
                    let mut i = good.clone();
                    i.accounts.pop();
                    let Err(No::Other(why)) = x.w.e.try_(&[i]) else { panic!() };
                    assert!(why.contains("NotEnoughAccountKeys"), "{why}");
                    let mut i = good.clone();
                    assert_eq!(i.data[63], bump); // action, terms, owner, bump, loan
                    i.data[63] = bump.wrapping_sub(1);
                    assert!(x.w.e.try_(&[i]).is_err());
                    x.w.check();

                    // The repayment, needing no signature but that of the fee payer.
                    let mut list = vec![good];
                    let mut changes = vec![(h, kind, -r), (x.l, kind, r)];
                    x.phase = 3;
                    if comfort {
                        list.push(pay_out(x.l, 1 - kind, h));
                        changes.extend(x.paid_now(1 - kind));
                    }
                    x.w.tx(&list, &changes);
                    x.agree();
                    x.end(false);
                    loans += 1;
                }
            }
        }
    }
    println!("{loans} loans repaid by CPI")
}
/// The caller chooses the accounts, but the sample takes only the loan and the USDC account of the hand,
/// and it calls only the loan program. A user has approved the hand, as for a deposit.
#[test]
fn the_caller_of_the_cpi_sample_cannot_choose() {
    let file = std::env::var("HAND_PROGRAM").unwrap_or("hand/target/deploy/hand.so".into());
    for side in [0, 1] {
        let mut e = bench::Env::new();
        e.vm.add_program(HAND, &std::fs::read(&file).unwrap()).unwrap();
        let [owner, lender, user, ..] = e.people()[..] else { panic!() };
        let (h, issuer) = (hand(&owner).0, e.issuer());
        e.ok(&[bench::sol(owner, h, 50_000_000_000), create_ata(issuer, h), bench::usdc(owner, h, 50_000_000_000)]);
        let t = terms(side, USDC, 1_000_000_001, 2_000_000_003, 1_100_000_007, 1000);
        let mut loans = vec![];
        for id in [7, 8] {
            let (maker, taker) = if side == 0 { (h, lender) } else { (lender, h) };
            let [prepare, create] = make_offer(maker, id, &t);
            let l = loan_address(&maker, id);
            let accept = accept(l, taker, h, &t);
            if side == 0 {
                // The deposit of U comes from the owner, because the hand signs only for the loan program.
                e.ok(&[create_ata(owner, l), through(&owner, create)]);
                e.ok(&[accept]);
            } else {
                e.ok(&[prepare, create]);
                e.ok(&[through(&owner, accept)]);
            }
            loans.push(l);
        }
        let amount = 3_000_000_000u64.to_le_bytes();
        let approve = Instruction {
            program_id: TOKEN,
            accounts: vec![writable(ata(&user)), readonly(h), AccountMeta::new_readonly(user, true)],
            data: [&[4], &amount[..]].concat(),
        };
        e.ok(&[approve]);
        let good = repay_through(&owner, loans[0], &t);
        let before = [e.usdc(user), e.usdc(h), e.usdc(loans[0])];
        for (place, other, why) in [
            (3, ata(&user), "InvalidArgument"),    // the money of the user
            (3, ata(&lender), "InvalidArgument"),  // an account that nobody approved
            (1, loans[1], "InvalidArgument"),      // another loan of the hand
            (6, TOKEN, "MissingAccount"),          // another program than the loan program
        ] {
            let mut bad = good.clone();
            bad.accounts[place].pubkey = other;
            match e.try_(&[bad]) {
                Err(bench::No::Other(s)) => assert!(s.contains(why), "place {place}: {s}"),
                r => panic!("place {place}: {}", matches!(r, Ok(()))),
            }
            assert_eq!([e.usdc(user), e.usdc(h), e.usdc(loans[0])], before);
        }
        e.ok(&[good]);
        assert_eq!([e.usdc(user), e.usdc(h)], [before[0], before[1] - 1_100_000_007]);
    }
}
/// A receiver gave its USDC account away. If no USDC is inside, the payout without creating the account works,
/// and so does the refund. With USDC inside both wait, and `end` never works: section 7 and 11.
#[test]
fn given_away_but_nothing_owed() {
    let mut nothing = 0;
    for (side, kind) in SHAPES {
        for phase in [3, 4, 5] {
            let mut e = bench::Env::new();
            let [maker, taker, stranger, thief, ..] = e.people()[..] else { panic!() };
            let (borrower, lender) = if side == 0 { (maker, taker) } else { (taker, maker) };
            let t = terms(side, kind, 1_000_000_001, 2_000_000_003, 1_100_000_007, 1000);
            let l = loan_address(&maker, 7);
            e.ok(&make_offer(maker, 7, &t));
            if phase != 5 {
                e.ok(&[accept(l, taker, borrower, &t)]);
            }
            match phase {
                3 => e.ok(&[repay(l, stranger, borrower, &t)]),
                4 => {
                    e.time(bench::NOW + 1000);
                    e.ok(&[cancel_or_claim(4, lender, l)])
                }
                _ => e.ok(&[cancel_or_claim(1, maker, l)]),
            }
            let a = e.vm.get_account(&l).unwrap();
            let loan = read_loan(&a.owner, &a.data).unwrap();
            let to = receiver(&loan, USDC).unwrap();
            e.ok(&[bench::give_account(to, to, thief)]);
            e.no(0, &end(stranger, l, &loan).unwrap());
            if owed_at_end(&loan, USDC) == 0 {
                nothing += 1;
                e.ok(&[pay_out(l, USDC, to)]);
                e.ok(&[pay_out(l, SOL, receiver(&loan, SOL).unwrap())]);
                e.ok(&[refund(l, maker)]);
            } else {
                e.no(109, &[pay_out(l, USDC, to)]);
                e.ok(&[pay_out(l, SOL, receiver(&loan, SOL).unwrap())]);
                e.no(105, &[refund(l, maker)]);
            }
        }
    }
    assert_eq!(nothing, 4);
}
/// The hand names itself as the borrower, so it can never repay the loan of somebody else.
#[test]
fn the_hand_repays_only_its_own_loans() {
    let file = std::env::var("HAND_PROGRAM").unwrap_or("hand/target/deploy/hand.so".into());
    for (side, kind) in SHAPES {
        let mut x = Life::new(side, kind, AMOUNTS[0]);
        x.w.e.vm.add_program(HAND, &std::fs::read(&file).unwrap()).unwrap();
        let h = hand(&x.stranger).0;
        x.w.e.ok(&[bench::sol(x.stranger, h, 50_000_000_000), create_ata(x.stranger, h), bench::usdc(x.stranger, h, 500_000_000_000)]);
        x.w.watch(x.stranger);
        x.w.watch(h);
        x.offer();
        x.accept();
        x.w.e.no(106, &[repay_through(&x.stranger, x.l, &x.terms())]);
        x.w.check();
        x.agree();
    }
}
