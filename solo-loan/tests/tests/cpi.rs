//! The loan program used by other programs: a relay without any rules (`relay/`) and a small
//! lending vault (`example-vault/`). Every test asks: is money ever locked, and do only the right
//! people get it? RELAY_PROGRAM and VAULT_PROGRAM name the two built files.
use solana_account::Account;
use solana_instruction::{AccountMeta as M, Instruction as I};
use solo_loan_tests::*;
use std::collections::BTreeMap;
use Step::*;

const VAULT: K = K::new_from_array([78; 32]);
const RELAY: K = K::new_from_array([79; 32]);
const SHAPES: [(u8, u8); 4] = [(0, 0), (0, 1), (1, 0), (1, 1)];
const ENDS: [u8; 3] = [REPAID, DEFAULT, CANCEL];
const ACTIVE: u8 = 2;
const REPAID: u8 = 3;
const DEFAULT: u8 = 4;
const CANCEL: u8 = 5;
/// What the vault starts with, of each coin.
const F: u64 = 20_000_000_000;

// ---------------------------------------------------------------- the relay

/// What the relay does, one after the other, inside one instruction.
#[derive(Clone)]
enum Step {
    Call(I),
    /// A call in which the account at this place gets other flags: 1 signer, 2 writable.
    Odd(I, usize, u8),
    Bytes(K, u8, Vec<u8>),
    Lamports(K, u64),
    /// Moves SOL directly.
    Move(K, K, u64),
    /// Writes one byte.
    Write(K, u8, u8),
}
/// Program address number `n` of the relay. It signs whenever a call wants its signature.
fn pda(n: u8) -> (K, u8) {
    K::find_program_address(&[b"pda", &[n]], &RELAY)
}
fn relay(steps: &[Step]) -> I {
    let own: Vec<(K, u8, u8)> = (1..=4).map(|n| (pda(n).0, n, pda(n).1)).collect();
    let mut list: Vec<M> = vec![];
    let mut place = |k: K, signer: bool, writable: bool| {
        let i = list.iter().position(|m| m.pubkey == k).unwrap_or_else(|| {
            list.push(ro(k));
            list.len() - 1
        });
        list[i].is_signer |= signer && own.iter().all(|o| o.0 != k);
        list[i].is_writable |= writable;
        i as u8
    };
    let mut data = vec![];
    for step in steps {
        match step {
            Call(i) | Odd(i, ..) => {
                let mut metas = vec![];
                let mut signers = vec![];
                for (n, m) in i.accounts.iter().enumerate() {
                    let mut flags = m.is_signer as u8 | (m.is_writable as u8) << 1;
                    if let Odd(_, slot, other) = step {
                        if n == *slot {
                            flags = *other
                        }
                    }
                    metas.extend([place(m.pubkey, m.is_signer, m.is_writable), flags]);
                    if let Some(o) = own.iter().find(|o| o.0 == m.pubkey && flags & 1 == 1) {
                        signers.extend([o.1, o.2])
                    }
                }
                let program = place(i.program_id, false, false);
                data.extend([0, program, i.accounts.len() as u8, signers.len() as u8 / 2]);
                data.extend(signers);
                data.extend(metas);
                data.extend((i.data.len() as u16).to_le_bytes());
                data.extend(&i.data);
            }
            Bytes(k, at, want) => {
                data.extend([1, place(*k, false, false), *at, want.len() as u8]);
                data.extend(want);
            }
            Lamports(k, x) => {
                data.extend([2, place(*k, false, false)]);
                data.extend(x.to_le_bytes());
            }
            Move(from, to, x) => {
                data.extend([3, place(*from, false, true), place(*to, false, true)]);
                data.extend(x.to_le_bytes());
            }
            Write(k, at, x) => data.extend([4, place(*k, false, true), *at, *x]),
        }
    }
    ix(RELAY, list, data)
}
/// The call, `levels` programs deep. 0 = sent directly.
fn nest(i: I, levels: usize) -> I {
    (0..levels).fold(i, |i, _| relay(&[Call(i)]))
}

// ---------------------------------------------------------------- the network

fn copy(e: &Env) -> Env {
    Env { vm: e.vm.clone(), keys: e.keys.iter().map(|k| k.insecure_clone()).collect() }
}
fn file(name: &str, default: &str) -> Vec<u8> {
    let path = std::env::var(name).unwrap_or_else(|_| default.into());
    std::fs::read(&path).unwrap_or_else(|e| panic!("{path}: {e}"))
}
fn relay_file() -> Vec<u8> {
    file("RELAY_PROGRAM", "relay/target/deploy/relay.so")
}
/// Four people, and four program addresses of the relay that own the same as they do.
fn env() -> Env {
    thread_local!(static BASE: Env = {
        let mut e = Env::new();
        e.vm.add_program(RELAY, &relay_file()).unwrap();
        e.vm.add_program(VAULT, &file("VAULT_PROGRAM", "example-vault/target/deploy/example_vault.so")).unwrap();
        let (issuer, rich) = (e.issuer(), e.people()[3]);
        for n in 1..=4 {
            e.vm.airdrop(&pda(n).0, 100_000_000_000).unwrap();
            e.ok(&[prepare(issuer, pda(n).0), usdc(rich, pda(n).0, 100_000_000_000)]);
        }
        e
    });
    BASE.with(copy)
}
/// Calls that go through many programs need more than the usual compute units.
fn budget() -> I {
    let program = K::from_str_const("ComputeBudget111111111111111111111111111111");
    ix(program, vec![], [&[2], &1_400_000u32.to_le_bytes()[..]].concat())
}
#[track_caller]
fn go(e: &mut Env, i: I) {
    e.ok(&[budget(), i])
}
#[track_caller]
fn no(e: &mut Env, code: u32, i: I) {
    e.no(code, &[budget(), i])
}
/// Refused by the network itself.
#[track_caller]
fn network(e: &mut Env, why: &str, i: I) {
    match e.try_(&[budget(), i]) {
        Err(No::Other(text)) if text.contains(why) => (),
        other => panic!("wanted {why}, got {other:?}"),
    }
}
fn money(e: &Env, k: K) -> [i128; 2] {
    [e.bal(k, SOL), e.bal(k, USDC)]
}
fn plus(a: [i128; 2], b: [i128; 2]) -> [i128; 2] {
    [a[0] + b[0], a[1] + b[1]]
}

// ---------------------------------------------------------------- what the design says

/// Who is owed what at the end, by coin.
fn owed(d: &Deal, end: u8) -> [(K, u64); 2] {
    let (principal, collateral) = match end {
        REPAID => ((d.lender(), d.r), (d.borrower(), d.c)),
        DEFAULT => ((d.borrower(), 0), (d.lender(), d.c)),
        _ if d.side == LENDER => ((d.maker, d.p + d.fee()), (d.maker, 0)),
        _ => ((d.maker, 0), (d.maker, d.c)),
    };
    if d.kind == SOL { [principal, collateral] } else { [collateral, principal] }
}
/// What `k` has gained when all is paid, without the storage deposit.
fn gain(d: &Deal, end: u8, payer: K, k: K) -> [i128; 2] {
    let mut g = [0; 2];
    let (q, c) = (d.kind as usize, 1 - d.kind as usize);
    let mut add = |who: K, coin: usize, x: i128| g[coin] += if who == k { x } else { 0 };
    let (p, fee) = (d.p as i128, d.fee() as i128);
    if end != CANCEL {
        add(d.borrower(), q, p);
        add(d.borrower(), c, -(d.c as i128));
        add(d.lender(), q, -p - fee);
        add(TREASURY, q, fee);
        for (coin, (who, x)) in owed(d, end).into_iter().enumerate() {
            add(who, coin, x as i128)
        }
    }
    if end == REPAID {
        add(payer, q, -(d.r as i128))
    }
    g
}
/// All 129 bytes of a loan. `times`: the deadline and the end.
fn stored(d: &Deal, phase: u8, times: [i64; 2], sol_owed: u64, paid: bool) -> Vec<u8> {
    let seeds = [b"loan", d.maker.as_ref(), &d.id.to_le_bytes()];
    let accepted = phase != 1 && phase != CANCEL;
    let [borrower, lender] = if accepted { [d.borrower(), d.lender()] } else { [d.maker; 2] };
    let terms = model::Terms { side: d.side, kind: d.kind, principal: d.p, collateral: d.c, repayment: d.r, seconds: d.t };
    model::Loan {
        phase,
        terms,
        deadline: times[0],
        ended_at: times[1],
        borrower: borrower.to_bytes(),
        lender: lender.to_bytes(),
        id: d.id,
        bump: K::find_program_address(&seeds, &PROGRAM).1,
        sol_owed,
        usdc_paid: paid as u8,
    }
    .bytes()
}
/// Nothing is left in an ended loan but the receipt. Its two times are compared in the random lives.
#[track_caller]
fn empty(e: &Env, d: &Deal, end: u8) {
    let st = e.state(d);
    let times = [31, 39].map(|i| i64::from_le_bytes(st[i..i + 8].try_into().unwrap()));
    assert_eq!(st, stored(d, end, times, 0, true));
    assert_eq!(e.lamports(d.l()), e.minimum(LEN));
    assert!(!e.exists(at(d.l())));
}

// ---------------------------------------------------------------- the vault

/// The vault of owner `o`.
#[derive(Clone, Copy)]
struct Vault {
    o: K,
    book: K,
    hand: K,
}
impl Vault {
    fn of(o: K) -> Self {
        let own = |seed: &[u8]| K::find_program_address(&[seed, o.as_ref()], &VAULT).0;
        Self { o, book: own(b"book"), hand: own(b"hand") }
    }
    /// Opens the vault and brings F of each coin.
    fn open(o: K, e: &mut Env) -> Self {
        let v = Self::of(o);
        e.ok(&[sol(o, v.book, 1_000_000), v.start(), prepare(o, v.hand)]);
        e.ok(&[v.deposit(SOL, F), v.deposit(USDC, F)]);
        assert_eq!((v.free(e), money(e, v.hand)), ([F as i128; 2], [F as i128; 2]));
        v
    }
    fn start(&self) -> I {
        ix(VAULT, vec![s(self.o), w(self.book), ro(SYSTEM)], vec![8])
    }
    fn call(&self, rest: &[M], data: Vec<u8>) -> I {
        let first = [s(self.o), w(self.book), w(self.hand)];
        ix(VAULT, [&first, rest].concat(), data)
    }
    /// A loan call by the hand, made by the vault.
    fn wrap(&self, i: I) -> I {
        assert_eq!(i.accounts[0].pubkey, self.hand);
        let mut data = i.data;
        if data[0] == 3 {
            data.truncate(31) // the vault names the borrower itself
        }
        self.call(&[&i.accounts[1..], &[ro(PROGRAM)]].concat(), data)
    }
    fn move_money(&self, action: u8, coin: u8, x: u64, other: K) -> I {
        let rest = [w(at(self.hand)), w(other), ro(SYSTEM), ro(TOKEN)];
        self.call(&rest, [&[action, coin], &x.to_le_bytes()[..]].concat())
    }
    fn deposit(&self, coin: u8, x: u64) -> I {
        self.move_money(5, coin, x, at(self.o))
    }
    fn withdraw(&self, coin: u8, x: u64, to: K) -> I {
        self.move_money(6, coin, x, if coin == SOL { to } else { at(to) })
    }
    fn settle(&self, d: &Deal) -> I {
        ix(VAULT, vec![w(self.book), ro(d.l())], vec![7])
    }
    /// The free money in the book.
    fn free(&self, e: &Env) -> [i128; 2] {
        let d = e.vm.get_account(&self.book).unwrap().data;
        [97, 105].map(|i| u64::from_le_bytes(d[i..i + 8].try_into().unwrap()) as i128)
    }
    /// The usual deal between the hand and the second person.
    fn deal(&self, e: &Env, makes: bool, side: u8, kind: u8) -> Deal {
        let x = e.people()[1];
        let (maker, taker) = if makes { (self.hand, x) } else { (x, self.hand) };
        Deal { maker, taker, ..e.deal(side, kind) }
    }
    /// Makes the offer and accepts it.
    fn begin(&self, e: &mut Env, d: &Deal) {
        let call = |i: I| if i.accounts[0].pubkey == self.hand { self.wrap(i) } else { i };
        e.ok(&[prepare(self.o, d.l()), call(d.create())]);
        e.ok(&[call(d.accept())]);
    }
    /// The owner can take out everything there is, so nothing is stuck.
    fn drain(&self, e: &mut Env, to: K) {
        let all = money(e, self.hand);
        e.ok(&[self.withdraw(SOL, all[0] as u64, to), self.withdraw(USDC, all[1] as u64, to)]);
        assert_eq!((self.free(e), money(e, self.hand)), ([0; 2], [0; 2]));
    }
}
fn vault() -> (Env, Vault) {
    let mut e = env();
    let v = Vault::open(e.people()[0], &mut e);
    (e, v)
}

// ---------------------------------------------------------------- plain use

/// All actions by CPI, with program addresses as maker, taker and payer. With three programs above
/// the loan, the Token program is the fifth one: the most that Solana has always allowed.
#[test]
fn every_action_through_programs() {
    for (side, kind) in SHAPES {
        for end in ENDS {
            for levels in 1..=3 {
                let mut e = env();
                let [maker, taker, payer] = [1, 2, 3].map(|n| pda(n).0);
                let d = Deal { maker, taker, ..e.deal(side, kind) };
                let who = [maker, taker, payer, TREASURY];
                let before = who.map(|k| money(&e, k));
                go(&mut e, nest(prepare(maker, d.l()), levels));
                go(&mut e, nest(d.create(), levels));
                if end == CANCEL {
                    go(&mut e, nest(d.cancel(), levels))
                } else {
                    go(&mut e, nest(d.accept(), levels));
                    e.time(NOW + 1000);
                    go(&mut e, nest(if end == REPAID { d.repay(payer) } else { d.claim() }, levels))
                }
                for (coin, (to, _)) in owed(&d, end).into_iter().enumerate() {
                    go(&mut e, nest(d.pay(coin as u8, to), levels))
                }
                go(&mut e, nest(d.refund(), levels));
                empty(&e, &d, end);
                for (k, b) in who.into_iter().zip(before) {
                    let mut want = plus(b, gain(&d, end, payer, k));
                    if k == maker {
                        want[0] -= e.minimum(LEN) as i128
                    }
                    assert_eq!(money(&e, k), want, "{side}{kind} end {end} levels {levels}");
                }
            }
        }
    }
}
/// The features of the mainnet: five programs deep works there, six do not.
#[test]
fn the_depth_is_enough_on_mainnet() {
    let (mut e, v) = vault();
    e.vm = std::mem::take(&mut e.vm).with_mainnet_features();
    for (side, kind) in SHAPES {
        let d = Deal { id: (side * 2 + kind) as u64, ..v.deal(&e, true, side, kind) };
        e.ok(&[prepare(v.o, d.l())]);
        go(&mut e, nest(v.wrap(d.create()), 2));
        go(&mut e, nest(v.wrap(d.cancel()), 2));
        for (coin, (to, _)) in owed(&d, CANCEL).into_iter().enumerate() {
            go(&mut e, nest(d.pay(coin as u8, to), 3))
        }
        e.ok(&[v.settle(&d)]);
    }
    assert_eq!(v.free(&e), [F as i128; 2]);
    let d = Deal { id: 99, ..v.deal(&e, true, LENDER, USDC) };
    e.ok(&[prepare(v.o, d.l())]);
    network(&mut e, "CallDepth", nest(v.wrap(d.create()), 3));
}
/// A whole life in one instruction. The caller sees the new state and the new SOL of the loan, of
/// the parties and of the treasury right after each call.
#[test]
fn many_calls_and_reads_in_one_instruction() {
    for (side, kind) in SHAPES {
        for end in ENDS {
            let mut e = env();
            let [maker, taker] = [1, 2].map(|n| pda(n).0);
            let d = Deal { maker, taker, t: 0, ..e.deal(side, kind) };
            let l = d.l();
            let deposit = e.minimum(LEN);
            let before = [maker, taker].map(|k| money(&e, k));
            let number = |x: u64| x.to_le_bytes().to_vec();
            // Phase, deadline and end (T = 0, so both are now), sol_owed and the SOL in the loan.
            let sees = |phase: u8, owed: u64| {
                let deadline = if [1, CANCEL].contains(&phase) { 0 } else { NOW as u64 };
                let ended = if phase < REPAID { 0 } else { NOW as u64 };
                let times = [number(deadline), number(ended)].concat();
                [Bytes(l, 0, vec![phase]), Bytes(l, 31, times), Bytes(l, 120, number(owed)), Lamports(l, deposit + owed)]
            };
            let locked = owed(&d, CANCEL)[0].1;
            let mut steps = vec![Call(prepare(maker, l)), Call(d.create())];
            steps.extend(sees(1, locked));
            steps.push(Bytes(l, 47, [maker.to_bytes(), maker.to_bytes()].concat()));
            if end == CANCEL {
                steps.push(Call(d.cancel()));
                steps.extend(sees(CANCEL, locked));
            } else {
                steps.push(Call(d.accept()));
                let c = if kind == SOL { 0 } else { d.c };
                steps.extend(sees(ACTIVE, c));
                steps.push(Bytes(l, 47, [d.borrower().to_bytes(), d.lender().to_bytes()].concat()));
                if kind == SOL {
                    steps.push(Lamports(TREASURY, e.lamports(TREASURY) + d.fee()));
                }
                steps.push(Call(if end == REPAID { d.repay(taker) } else { d.claim() }));
                steps.extend(sees(end, owed(&d, end)[0].1));
            }
            let pays = owed(&d, end);
            steps.push(Call(d.pay(SOL, pays[0].0)));
            steps.extend(sees(end, 0));
            steps.push(Bytes(l, 128, vec![0]));
            steps.push(Call(d.pay(USDC, pays[1].0)));
            steps.extend([Bytes(l, 128, vec![1]), Lamports(l, deposit + e.minimum(165))]);
            steps.extend([Call(d.refund()), Lamports(l, deposit)]);
            // A caller that expects something else takes everything back.
            let mut wrong = steps.clone();
            wrong.push(Bytes(l, 0, vec![1]));
            no(&mut e, 301, relay(&wrong));
            go(&mut e, relay(&steps));
            empty(&e, &d, end);
            for (k, b) in [maker, taker].into_iter().zip(before) {
                let mut want = plus(b, gain(&d, end, taker, k));
                if k == maker {
                    want[0] -= deposit as i128
                }
                assert_eq!(money(&e, k), want, "{side}{kind} end {end}");
            }
        }
    }
}

// ---------------------------------------------------------------- the vault's book

/// The vault as maker and taker, in all shapes and with every end: caller, caller, vault, loan,
/// Token. The book follows the terms exactly, and in the end all money can be taken out.
#[test]
fn the_vault_lives_every_life() {
    for makes in [true, false] {
        for (side, kind) in SHAPES {
            for end in ENDS {
                for levels in 0..=2 {
                    for late_book in [false, true] {
                        vault_life(makes, side, kind, end, levels, late_book)
                    }
                }
            }
        }
    }
}
fn vault_life(makes: bool, side: u8, kind: u8, end: u8, levels: usize, late_book: bool) {
    let (mut e, v) = vault();
    let [o, x, stranger] = [0, 1, 2].map(|i| e.people()[i]);
    let d = v.deal(&e, makes, side, kind);
    let borrows = d.borrower() == v.hand;
    let me = |i: I| nest(if i.accounts[0].pubkey == v.hand { v.wrap(i) } else { i }, levels);
    let start = [F as i128; 2];
    let x_before = money(&e, x);

    go(&mut e, nest(prepare(o, d.l()), levels));
    go(&mut e, me(d.create()));
    let mut want = start;
    if makes {
        // The stake leaves the book, and the vault refuses its own offer.
        for (coin, (_, amount)) in owed(&d, CANCEL).into_iter().enumerate() {
            want[coin] -= amount as i128
        }
        no(&mut e, 205, me(Deal { taker: v.hand, ..d }.accept()));
        no(&mut e, 207, nest(v.settle(&d), levels));
    } else {
        no(&mut e, 206, nest(v.settle(&d), levels));
    }
    assert_eq!((v.free(&e), money(&e, v.hand)), (want, want));

    if end == CANCEL {
        go(&mut e, me(d.cancel()))
    } else {
        // Other terms than the owner signed are refused.
        no(&mut e, 106, me(Deal { r: d.r + 1, ..d }.accept()));
        go(&mut e, me(d.accept()));
        if borrows && !late_book {
            go(&mut e, nest(v.settle(&d), levels)) // P, once
        }
        if !borrows || !late_book {
            no(&mut e, 207, nest(v.settle(&d), levels))
        }
        e.time(NOW + 999);
        no(&mut e, 107, me(d.claim()));
        e.time(NOW + 1000);
        go(&mut e, me(if end == REPAID { d.repay(if borrows { v.hand } else { x }) } else { d.claim() }));
        if borrows && late_book {
            go(&mut e, nest(v.settle(&d), levels))
        }
    }
    let ours = makes || end != CANCEL;
    let pays = owed(&d, end);
    let waits = ours && pays.iter().any(|p| *p == (v.hand, p.1) && p.1 > 0);
    if waits {
        no(&mut e, 207, nest(v.settle(&d), levels))
    }
    // The payout to the hand is enough for the book; the other side and the refund do not matter.
    let first = pays.iter().position(|p| p.0 == v.hand && p.1 > 0).unwrap_or(0);
    go(&mut e, nest(d.pay(first as u8, pays[first].0), levels));
    if ours {
        go(&mut e, nest(v.settle(&d), levels))
    }
    no(&mut e, 206, nest(v.settle(&d), levels));
    let payer = if borrows { v.hand } else { x };
    let mine = if ours { gain(&d, end, payer, v.hand) } else { [0; 2] };
    assert_eq!(v.free(&e), plus(start, mine), "makes {makes} {side}{kind} end {end} levels {levels}");
    go(&mut e, nest(d.pay(1 - first as u8, pays[1 - first].0), levels));
    go(&mut e, nest(d.refund(), levels));
    empty(&e, &d, end);

    // The hand has the money of the book, plus the deposit that came back to it as the maker.
    let deposit = [e.minimum(165) as i128, 0];
    let extra = if makes { deposit } else { [0; 2] };
    assert_eq!(v.free(&e), plus(start, mine));
    assert_eq!(money(&e, v.hand), plus(v.free(&e), extra));
    let mut want = plus(x_before, gain(&d, end, payer, x));
    if !makes {
        want[0] += deposit[0] - e.minimum(LEN) as i128
    }
    assert_eq!(money(&e, x), want);
    v.drain(&mut e, stranger);
}

/// Strangers make the payouts, the refund and the booking in every order, each twice, and send stray
/// coins to the loan, to its USDC account and to the hand before every step. The book stays right.
#[test]
fn strangers_in_any_order_with_stray_coins() {
    let orders = (0..256usize).map(|n| [n & 3, n >> 2 & 3, n >> 4 & 3, n >> 6]);
    let orders: Vec<[usize; 4]> = orders.filter(|o| (0..4).all(|x| o.contains(&x))).collect();
    assert_eq!(orders.len(), 24);
    for makes in [true, false] {
        for (side, kind) in SHAPES {
            for end in if makes { &ENDS[..] } else { &ENDS[..2] } {
                let (mut e, v) = vault();
                let d = v.deal(&e, makes, side, kind);
                if *end == CANCEL {
                    e.ok(&[prepare(v.o, d.l()), v.wrap(d.create()), v.wrap(d.cancel())]);
                } else {
                    v.begin(&mut e, &d);
                    e.time(NOW + 1000);
                    let last = if *end == REPAID { d.repay(d.borrower()) } else { d.claim() };
                    e.ok(&[if last.accounts[0].pubkey == v.hand { v.wrap(last) } else { last }]);
                }
                for order in &orders {
                    any_order(&mut copy(&e), &v, &d, *end, order)
                }
            }
        }
    }
}
fn any_order(e: &mut Env, v: &Vault, d: &Deal, end: u8, order: &[usize; 4]) {
    let stranger = e.people()[2];
    let (l, pays) = (d.l(), owed(d, end));
    let mut paid = [pays[0].1 == 0, false];
    // What came to the hand and is not in the book.
    let mut extra = [0i128; 2];
    let mut in_u = 0;
    let borrows = d.borrower() == v.hand;
    let mut to_book = if borrows && end != CANCEL { 2 } else { 1 };
    for what in order.iter().flat_map(|x| [*x, *x]) {
        e.ok(&[sol(stranger, v.hand, 777), usdc(stranger, v.hand, 888), sol(stranger, l, 333)]);
        extra = plus(extra, [777, 888]);
        if !paid[1] {
            e.ok(&[usdc(stranger, l, 555)]);
            in_u += 555;
        }
        match what {
            0 => {
                go(e, relay(&[Call(d.pay(SOL, pays[0].0)), Call(d.pay(SOL, pays[0].0))]));
                paid[0] = true
            }
            1 if paid[1] => e.no(109, &[d.pay(USDC, pays[1].0)]),
            1 => {
                e.ok(&[d.pay(USDC, pays[1].0)]);
                paid[1] = true;
                if pays[1].0 == v.hand {
                    extra[1] += in_u
                }
            }
            2 if paid == [true; 2] => {
                let back = e.lamports(l) - e.minimum(LEN);
                e.ok(&[d.refund()]);
                if d.maker == v.hand {
                    extra[0] += back as i128
                }
            }
            2 => e.no(105, &[d.refund()]),
            _ => {
                let waits = (0..2).any(|c| pays[c].0 == v.hand && pays[c].1 > 0 && !paid[c]);
                match to_book {
                    0 => e.no(206, &[v.settle(d)]),
                    1 if waits => e.no(207, &[v.settle(d)]),
                    _ => {
                        e.ok(&[v.settle(d)]);
                        to_book -= 1
                    }
                }
            }
        }
    }
    for _ in 0..to_book {
        e.ok(&[v.settle(d)])
    }
    e.no(206, &[v.settle(d)]);
    let want = plus([F as i128; 2], gain(d, end, d.borrower(), v.hand));
    assert_eq!(v.free(e), want, "{d:?} end {end} order {order:?}");
    assert_eq!(money(e, v.hand), plus(want, extra), "{d:?} end {end} order {order:?}");
    v.drain(e, stranger);
}

/// The vault has borrowed, the deadline is long over and the lender never claims. All money in the book
/// can still be taken out. Only coins outside the book wait in this vault until the loan has ended, and
/// the owner can always end it with a late repayment.
#[test]
fn a_lender_who_never_claims() {
    for (side, kind) in SHAPES {
        let (mut e, v) = vault();
        let [o, x, stranger] = [0, 1, 2].map(|i| e.people()[i]);
        let makes = side == BORROWER;
        let d = v.deal(&e, makes, side, kind);
        v.begin(&mut e, &d);
        e.time(NOW + 1_000_000_000);
        e.ok(&[v.settle(&d), sol(stranger, v.hand, 1_000_000), usdc(stranger, v.hand, 1_000_000)]);
        let free = v.free(&e);
        for coin in [SOL, USDC] {
            let all = free[coin as usize] as u64;
            e.no(204, &[v.withdraw(coin, all + 1, o)]);
            e.ok(&[v.withdraw(coin, all, o)]);
        }
        assert_eq!((v.free(&e), money(&e, v.hand)), ([0; 2], [1_000_000; 2]));
        e.ok(&[v.deposit(kind, d.r), v.wrap(d.repay(v.hand)), d.pay(1 - kind, v.hand), v.settle(&d)]);
        e.ok(&[d.pay(kind, x), d.refund()]);
        empty(&e, &d, REPAID);
        v.drain(&mut e, o);
    }
}

/// SOL that somebody sent to the address before the vault's offer: only the stake leaves the hand and the
/// book, the owner pays only what is missing for the deposit, and the hand gets the rest at the end.
#[test]
fn early_sol_at_the_vaults_loan() {
    for (side, kind) in SHAPES {
        let (base, v) = vault();
        let (empty_wallet, full) = (base.minimum(0), base.minimum(LEN));
        for early in [empty_wallet, full - 1, full, full + 1, 5_000_000_000] {
            let mut e = copy(&base);
            let d = v.deal(&e, true, side, kind);
            e.vm.set_account(d.l(), Account { lamports: early, ..Account::default() }).unwrap();
            let issuer = e.issuer();
            e.ok(&[prepare(issuer, d.l())]);
            let (owner, deposit) = (e.lamports(v.o), e.minimum(LEN));
            e.ok(&[v.wrap(d.create())]);
            assert_eq!(e.lamports(v.o), owner - deposit.saturating_sub(early));
            let stake = owed(&d, CANCEL).map(|p| -(p.1 as i128));
            let want = plus([F as i128; 2], stake);
            assert_eq!((v.free(&e), money(&e, v.hand)), (want, want));
            e.ok(&[v.wrap(d.cancel()), d.pay(SOL, v.hand), d.pay(USDC, v.hand), d.refund(), v.settle(&d)]);
            let back = early.saturating_sub(deposit) + e.minimum(165);
            assert_eq!(v.free(&e), [F as i128; 2]);
            assert_eq!(money(&e, v.hand), [(F + back) as i128, F as i128]);
            empty(&e, &d, CANCEL);
        }
    }
}

/// What the vault itself refuses: other people, other accounts, too much money, a full list.
#[test]
fn the_vault_refuses() {
    let (mut e, v) = vault();
    let [o, x] = [0, 1].map(|i| e.people()[i]);
    let d = v.deal(&e, true, LENDER, SOL);
    e.no(0, &[v.start()]); // the System program: the book is there already
    e.ok(&[prepare(o, d.l()), v.wrap(d.create())]);
    e.no(204, &[v.withdraw(SOL, v.free(&e)[0] as u64 + 1, o)]);
    let mut c = v.wrap(d.cancel());
    c.accounts[0] = s(x);
    e.no(202, &[c.clone()]);
    c.accounts[0] = ro(o);
    e.no(203, &[c]);
    let mut c = v.wrap(d.cancel());
    c.accounts.push(ro(PROGRAM));
    e.no(102, &[c]);
    let mut c = v.deposit(USDC, 5);
    c.accounts[3] = w(at(x));
    e.no(202, &[c]);
    for data in [vec![], vec![9], vec![7, 0], vec![1, 0], vec![2; 30], vec![5, 2, 0, 0, 0, 0, 0, 0, 0, 0]] {
        e.no(201, &[v.call(&[w(at(v.hand)), w(at(o)), ro(SYSTEM), ro(TOKEN)], data)]);
    }
    // A perfect copy of a loan that belongs to another program is not read.
    let mut a = e.vm.get_account(&d.l()).unwrap();
    a.owner = RELAY;
    let mut c = v.settle(&d);
    c.accounts[1] = ro(pda(4).0);
    e.vm.set_account(pda(4).0, a).unwrap();
    e.no(202, &[c]);
    let q = Deal { id: 201, p: 50_000_000_000, ..d };
    e.no(204, &[prepare(o, q.l()), v.wrap(q.create())]);
    for id in 100..107 {
        let q = Deal { id, p: 100, ..d };
        e.ok(&[prepare(o, q.l()), v.wrap(q.create())]);
    }
    let q = Deal { id: 200, p: 100, ..d };
    e.no(205, &[prepare(o, q.l()), v.wrap(q.create())]);
}

/// A loan address is never used twice, so what the vault has stored always means the same loan. An
/// offer that its maker replaces cannot be taken with the old terms, nor the new one with them.
#[test]
fn a_replaced_offer_is_not_taken() {
    for (side, kind) in SHAPES {
        let (mut e, v) = vault();
        let d = v.deal(&e, false, side, kind);
        let new = Deal { id: d.id + 1, p: d.p * 2, r: d.r / 2, ..d };
        e.open(&d);
        e.ok(&[d.cancel(), prepare(d.maker, new.l()), new.create()]);
        e.no(105, &[v.wrap(d.accept())]);
        let old_terms = Deal { id: new.id, ..d };
        e.no(106, &[v.wrap(old_terms.accept())]);
        // The maker cannot put anything else at the old address, also after everything is paid.
        e.ok(&[d.pay(USDC, d.maker), d.pay(SOL, d.maker), d.refund()]);
        for again in [d, Deal { id: d.id, ..new }] {
            assert_eq!(e.try_(&[prepare(d.maker, d.l()), again.create()]), Err(No::Code(0)));
        }
        assert_eq!((v.free(&e), money(&e, v.hand)), ([F as i128; 2], [F as i128; 2]));
    }
}

// ---------------------------------------------------------------- the other side does its worst

const LOADER: K = K::from_str_const("BPFLoaderUpgradeab1e11111111111111111111111");
/// Person `k` deploys a program at its own wallet, for good. Real instructions; only the uploaded
/// code is put there by the test.
fn deploy(e: &mut Env, k: K) {
    let elf = relay_file();
    let buffer = K::new_from_array([99; 32]);
    let data = [&[1, 0, 0, 0, 1], k.as_ref(), &elf].concat();
    let lamports = e.minimum(data.len());
    e.vm.set_account(buffer, Account { lamports, data, owner: LOADER, ..Account::default() }).unwrap();
    let store = K::find_program_address(&[k.as_ref()], &LOADER).0;
    let sysvar = |name| ro(K::from_str_const(name));
    let accounts = vec![
        s(e.issuer()),
        w(store),
        w(k),
        w(buffer),
        sysvar("SysvarRent111111111111111111111111111111111"),
        sysvar("SysvarC1ock11111111111111111111111111111111"),
        ro(SYSTEM),
        sr(k),
    ];
    let size = [&[8, 0, 0, 0], &36u64.to_le_bytes()[..]].concat();
    let owner = [&[1, 0, 0, 0], LOADER.as_ref()].concat();
    let code = [&[2, 0, 0, 0], &(elf.len() as u64).to_le_bytes()[..]].concat();
    e.ok(&[ix(SYSTEM, vec![s(k)], size), ix(SYSTEM, vec![s(k)], owner), ix(LOADER, accounts, code)]);
    assert!(e.vm.get_account(&k).unwrap().executable);
}
const GIVEN: u8 = 0;
const CLOSED: u8 = 1;
const FROZEN: u8 = 2;
const PROGRAM_WALLET: u8 = 3;
fn hurt(e: &mut Env, k: K, how: u8) {
    let (issuer, rich) = (e.issuer(), e.people()[3]);
    match how {
        GIVEN => e.ok(&[give_account(k, k, rich)]),
        CLOSED => {
            let all = e.usdc(k);
            e.ok(&[usdc(k, rich, all), ix(TOKEN, vec![w(at(k)), w(k), s(k)], vec![9])])
        }
        FROZEN => e.ok(&[stop(issuer, k, 10)]),
        _ => deploy(e, k),
    }
}
/// The person repairs its account. A program at a wallet stays there.
fn heal(e: &mut Env, k: K, how: u8) {
    let (issuer, rich) = (e.issuer(), e.people()[3]);
    match how {
        GIVEN => e.ok(&[give_account(k, rich, k)]),
        CLOSED => e.ok(&[prepare(issuer, k)]),
        FROZEN => e.ok(&[stop(issuer, k, 11)]),
        _ => (),
    }
}
const LOST_SOL: &str = "ExternalAccountLamportSpend";

/// The other side breaks its USDC account or makes its wallet a program. The vault still repays,
/// claims, gets its own payout and books it, directly and through a program. The other side loses
/// nothing either: its payout waits, or must be sent directly.
#[test]
fn the_other_side_cannot_stop_the_vault() {
    for makes in [true, false] {
        for (side, kind) in SHAPES {
            for how in [GIVEN, CLOSED, FROZEN, PROGRAM_WALLET] {
                for end in [REPAID, DEFAULT] {
                    for levels in [0, 1] {
                        worst(makes, side, kind, how, end, levels)
                    }
                }
            }
        }
    }
}
fn worst(makes: bool, side: u8, kind: u8, how: u8, end: u8, levels: usize) {
    let (mut e, v) = vault();
    let d = v.deal(&e, makes, side, kind);
    let (x, stranger) = (e.people()[1], e.people()[2]);
    let borrows = d.borrower() == v.hand;
    v.begin(&mut e, &d);
    hurt(&mut e, x, how);
    let before = money(&e, x);
    let payer = if borrows { v.hand } else { stranger };
    e.time(NOW + 1000);
    let last = match end {
        REPAID => d.repay(payer),
        _ => d.claim(),
    };
    let last = if last.accounts[0].pubkey == v.hand { v.wrap(last) } else { last };
    // When the vault borrows and does not pay, the other side claims. A program wallet can sign too.
    go(&mut e, nest(last, levels));

    let pays = owed(&d, end);
    for coin in [SOL, USDC] {
        if pays[coin as usize].0 == v.hand {
            go(&mut e, nest(d.pay(coin, v.hand), levels))
        }
    }
    for _ in 0..1 + borrows as u8 {
        go(&mut e, nest(v.settle(&d), levels))
    }
    let want = plus([F as i128; 2], gain(&d, end, payer, v.hand));
    assert_eq!((v.free(&e), money(&e, v.hand)), (want, want), "{d:?} how {how} end {end}");

    // The other side.
    for coin in [SOL, USDC] {
        let (to, amount) = pays[coin as usize];
        if to != x {
            continue;
        }
        let call = d.pay(coin, x);
        if amount > 0 && coin == USDC && how != PROGRAM_WALLET {
            let code = if how == FROZEN { 17 } else { 109 };
            no(&mut e, code, call.clone());
            no(&mut e, code, relay(&[Call(call.clone())]));
        }
        if amount > 0 && coin == SOL && how == PROGRAM_WALLET {
            network(&mut e, LOST_SOL, relay(&[Call(call.clone())]));
        }
        heal(&mut e, x, how);
        go(&mut e, call);
        let mut want = before;
        want[coin as usize] += amount as i128;
        assert_eq!(money(&e, x), want, "{d:?} how {how} end {end}");
    }
    if !makes && how == PROGRAM_WALLET {
        network(&mut e, LOST_SOL, relay(&[Call(d.refund())]));
    }
    go(&mut e, d.refund());
    empty(&e, &d, end);
    v.drain(&mut e, stranger);
}
/// The offer of a borrower whose wallet is a program and who wants SOL: a program cannot accept it,
/// and loses nothing by trying. A person can. The same when the borrower is the one who accepts.
#[test]
fn a_borrower_with_a_program_wallet() {
    let (mut e, v) = vault();
    let d = v.deal(&e, false, BORROWER, SOL);
    e.open(&d);
    deploy(&mut e, d.maker);
    network(&mut e, LOST_SOL, v.wrap(d.accept()));
    assert_eq!((v.free(&e), money(&e, v.hand)), ([F as i128; 2], [F as i128; 2]));
    let direct = Deal { taker: e.people()[2], ..d };
    let before = e.lamports(d.maker);
    e.ok(&[direct.accept()]);
    assert_eq!(e.lamports(d.maker), before + d.p);

    let (mut e, v) = vault();
    let d = v.deal(&e, true, LENDER, SOL);
    e.ok(&[prepare(v.o, d.l()), v.wrap(d.create())]);
    deploy(&mut e, d.taker);
    network(&mut e, LOST_SOL, relay(&[Call(d.accept())]));
    let before = e.lamports(d.taker);
    e.ok(&[d.accept()]);
    assert_eq!(e.lamports(d.taker), before + d.p);

    // With USDC there is no such limit.
    let (mut e, v) = vault();
    let d = v.deal(&e, false, BORROWER, USDC);
    e.open(&d);
    deploy(&mut e, d.maker);
    e.ok(&[v.wrap(d.accept())]);
}

/// Why the guide forbids the payout of the other side inside a repay: the lender breaks its own
/// account, every bundled repayment fails until the deadline, and the lender takes the collateral.
#[test]
fn a_bundled_payout_loses_the_collateral() {
    for (kind, how) in [(USDC, GIVEN), (USDC, CLOSED), (USDC, FROZEN), (SOL, PROGRAM_WALLET)] {
        let mut e = env();
        let borrower = pda(1).0;
        let lender = e.people()[1];
        let d = Deal { maker: borrower, taker: lender, ..e.deal(BORROWER, kind) };
        go(&mut e, relay(&[Call(prepare(borrower, d.l())), Call(d.create())]));
        e.ok(&[d.accept()]);
        hurt(&mut e, lender, how);
        e.time(NOW + 999);
        let bundled = relay(&[Call(d.repay(borrower)), Call(d.pay(kind, lender))]);
        let before = money(&e, borrower);
        match how {
            GIVEN | CLOSED => no(&mut e, 109, bundled),
            FROZEN => no(&mut e, 17, bundled),
            _ => network(&mut e, LOST_SOL, bundled),
        }
        assert_eq!((money(&e, borrower), e.state(&d)[0]), (before, ACTIVE));
        // The right way, in a copy of the network: repay alone, and the collateral is safe.
        let mut right = copy(&e);
        go(&mut right, relay(&[Call(d.repay(borrower))]));
        go(&mut right, relay(&[Call(d.pay(1 - kind, borrower))]));
        assert_eq!(money(&right, borrower), plus(before, if kind == SOL { [-(d.r as i128), d.c as i128] } else { [d.c as i128, -(d.r as i128)] }));
        // The wrong way: the deadline comes.
        e.time(NOW + 1000);
        e.ok(&[d.claim()]);
        no(&mut e, 105, relay(&[Call(d.repay(borrower))]));
        let before = e.bal(lender, 1 - kind);
        e.ok(&[d.pay(1 - kind, lender)]);
        assert_eq!(e.bal(lender, 1 - kind), before + d.c as i128);
    }
}

// ---------------------------------------------------------------- callers that do it wrong

/// An account with data receives borrowed SOL, but cannot pay SOL: not as maker, not as payer. Nothing
/// is lost: somebody else repays, or the program moves the SOL to an address without data first.
#[test]
fn an_account_with_data_cannot_pay_sol() {
    let mut e = env();
    let (full, hand) = (pda(4).0, pda(1).0);
    let mut a = e.vm.get_account(&full).unwrap();
    (a.owner, a.data) = (RELAY, vec![1; 8]);
    e.vm.set_account(full, a).unwrap();
    let person = e.people()[1];
    let refuses = "InvalidArgument"; // the System program: `from` must not carry data

    // As a lender of SOL, and as a lender of USDC who should pay the storage deposit.
    for kind in [SOL, USDC] {
        let d = Deal { maker: full, taker: person, id: kind as u64, ..e.deal(LENDER, kind) };
        e.ok(&[prepare(person, d.l())]);
        network(&mut e, refuses, relay(&[Call(d.create())]));
        // The deposit is there already: then USDC works, SOL still does not.
        let deposit = e.minimum(LEN);
        e.ok(&[sol(person, d.l(), deposit)]);
        if kind == SOL {
            network(&mut e, refuses, relay(&[Call(d.create())]))
        } else {
            go(&mut e, relay(&[Call(d.create())]))
        }
    }
    // As a borrower of SOL.
    let d = Deal { maker: person, taker: full, ..e.deal(LENDER, SOL) };
    e.open(&d);
    let before = money(&e, full);
    go(&mut e, relay(&[Call(d.accept())]));
    assert_eq!(money(&e, full), plus(before, [d.p as i128, -(d.c as i128)]));
    network(&mut e, refuses, relay(&[Call(d.repay(full))]));
    let mut other = copy(&e);
    other.ok(&[d.repay(person)]);
    // The network wants to see both sides of a direct move in the next call, and the account lists of
    // the loan program have no room for them: a call to anything else that names both comes between. Or it is moved in an instruction before.
    let moved = Move(full, hand, d.r);
    network(&mut e, "UnbalancedInstruction", relay(&[moved.clone(), Call(d.repay(hand))]));
    let mut apart = copy(&e);
    apart.ok(&[budget(), relay(&[moved.clone()]), relay(&[Call(d.repay(hand))])]);
    let sum = [e.lamports(full) - d.r, e.lamports(hand) + d.r];
    let shown = Call(relay(&[Lamports(full, sum[0]), Lamports(hand, sum[1])]));
    go(&mut e, relay(&[moved, shown, Call(d.repay(hand))]));
    for e in [&mut e, &mut other, &mut apart] {
        e.ok(&[d.pay(USDC, full), d.pay(SOL, person), d.refund()]);
        empty(e, &d, REPAID);
        assert_eq!(e.usdc(full) as i128, before[1]);
    }
}

/// A program gives its own signing address as the loan, with a matching USDC account in place.
#[test]
fn a_programs_own_address_is_not_a_loan() {
    for (side, kind) in SHAPES {
        for lamports in [0, 1, 10_000_000] {
            let mut e = env();
            let (maker, own) = (pda(1).0, pda(2).0);
            let d = Deal { maker, ..e.deal(side, kind) };
            e.vm.set_account(own, Account { lamports, ..Account::default() }).unwrap();
            let mut call = d.create();
            call.accounts[1] = s(own);
            call.accounts[2] = w(at(own));
            no(&mut e, 102, relay(&[Call(call)]));
            // The true address is still free.
            go(&mut e, relay(&[Call(prepare(maker, d.l())), Call(d.create())]));
        }
    }
}
/// Every call a loan can take now, each with a signer.
fn signed_calls(d: &Deal) -> [Vec<I>; 3] {
    [vec![d.create()], vec![d.cancel(), d.accept()], vec![d.repay(d.taker), d.claim()]]
}
/// A program drops the signature: refused with 103, by the loan program itself, also when no money
/// moves. A program claims a signature or a right to write that it was not given: the network refuses.
#[test]
fn dropped_and_invented_flags() {
    for (side, kind) in SHAPES {
        for zero in [false, true] {
            let mut e = env();
            let mut d = e.deal(side, kind);
            if zero {
                (d.p, d.c, d.r) = (0, 0, 0)
            }
            e.ok(&[prepare(d.maker, d.l())]);
            for (step, calls) in signed_calls(&d).into_iter().enumerate() {
                for c in &calls {
                    let writable = (c.accounts[0].is_writable as u8) << 1;
                    no(&mut e, 103, relay(&[Odd(c.clone(), 0, writable)]));
                    // The person did not sign the transaction.
                    let mut unsigned = c.clone();
                    unsigned.accounts[0].is_signer = false;
                    network(&mut e, "PrivilegeEscalation", relay(&[Odd(unsigned, 0, writable | 1)]));
                    // The loan account is passed on as read-only.
                    let brings_sol = !zero && match c.data[0] {
                        2 => (side == BORROWER) == (kind == SOL),
                        3 => kind == SOL,
                        _ => false,
                    };
                    let why = if c.data[0] == 0 || brings_sol { "PrivilegeEscalation" } else { "ReadonlyDataModified" };
                    network(&mut e, why, relay(&[Odd(c.clone(), 1, 0)]));
                    let mut fixed = c.clone();
                    fixed.accounts[1].is_writable = false;
                    network(&mut e, "PrivilegeEscalation", relay(&[Odd(fixed, 1, 2)]));
                }
                match step {
                    0 => e.ok(&[d.create()]),
                    1 => e.ok(&[d.accept()]),
                    _ => (),
                }
                e.time(NOW + 1000 * (step as i64 + 1));
            }
        }
    }
}
/// Every account that receives or gives money, passed on as read-only: refused, nothing changes.
#[test]
fn read_only_accounts() {
    for (side, kind) in SHAPES {
        for end in ENDS {
            let mut e = env();
            let [maker, taker] = [1, 2].map(|n| pda(n).0);
            let d = Deal { maker, taker, t: 0, ..e.deal(side, kind) };
            go(&mut e, relay(&[Call(prepare(maker, d.l()))]));
            let mut calls = vec![d.create()];
            match end {
                CANCEL => calls.push(d.cancel()),
                REPAID => calls.extend([d.accept(), d.repay(taker)]),
                _ => calls.extend([d.accept(), d.claim()]),
            }
            for (coin, (to, _)) in owed(&d, end).into_iter().enumerate() {
                calls.push(d.pay(coin as u8, to))
            }
            calls.push(d.refund());
            for c in calls {
                let mut normal = copy(&e);
                go(&mut normal, relay(&[Call(c.clone())]));
                for (n, m) in c.accounts.iter().enumerate().filter(|(_, m)| m.is_writable) {
                    let twice = c.accounts.iter().filter(|x| x.pubkey == m.pubkey).count() > 1;
                    let odd = relay(&[Odd(c.clone(), n, m.is_signer as u8)]);
                    let passes = copy(&e).try_(&[budget(), odd]).is_ok();
                    // It passes only for an account with nothing to do in this case.
                    let used = e.vm.get_account(&m.pubkey) != normal.vm.get_account(&m.pubkey);
                    assert!(!(passes && used) || twice, "{side}{kind} end {end} action {} place {n}", c.data[0]);
                }
                e = normal;
            }
            empty(&e, &d, end);
        }
    }
}
/// The same call with another account in place of `from`.
fn swap(mut i: I, from: K, to: K) -> I {
    for m in i.accounts.iter_mut().filter(|m| m.pubkey == from) {
        m.pubkey = to
    }
    i
}
/// A program writes a perfect copy of a running loan into an account of its own, or into one of another
/// length: refused with 104 by every action, so no money can go in or out through it.
#[test]
fn a_false_loan_of_another_program() {
    for (side, kind) in SHAPES {
        let mut e = env();
        let d = e.deal(side, kind);
        e.open(&d);
        let offer = e.vm.get_account(&d.l()).unwrap();
        e.ok(&[d.accept()]);
        let active = e.vm.get_account(&d.l()).unwrap();
        e.time(NOW + 1000);
        let mut ended = copy(&e);
        ended.ok(&[d.repay(d.taker)]);
        let ended = ended.vm.get_account(&d.l()).unwrap();
        let fake = pda(4).0;
        let lives = [
            (offer, vec![d.cancel(), d.accept()]),
            (active, vec![d.repay(d.taker), d.claim()]),
            (ended, vec![d.pay(SOL, owed(&d, REPAID)[0].0), d.pay(USDC, owed(&d, REPAID)[1].0), d.refund()]),
        ];
        for (account, calls) in lives {
            for (owner, extra) in [(RELAY, 0), (SYSTEM, 0), (PROGRAM, 1)] {
                let mut a = Account { owner, ..account.clone() };
                a.data.resize(LEN + extra, 0);
                e.vm.set_account(fake, a).unwrap();
                for c in &calls {
                    let c = swap(swap(c.clone(), d.l(), fake), at(d.l()), at(fake));
                    no(&mut e, 104, relay(&[Call(c)]))
                }
            }
        }
    }
}
/// Two loans in one instruction with their accounts swapped: always refused, both loans end well.
#[test]
fn swapped_loans() {
    for (side, kind) in SHAPES {
        let mut e = env();
        let [me, other] = [1, 2].map(|n| pda(n).0);
        let person = e.people()[1];
        let a = Deal { maker: me, taker: person, id: 1, ..e.deal(side, kind) };
        let b = Deal { maker: person, taker: other, id: 2, r: a.r + 1, ..a };
        // The same call with the loan, or only its USDC account, of the other deal.
        let wrong_u = |i: I, x: &Deal, y: &Deal| swap(i, at(x.l()), at(y.l()));
        let wrong_loan = |i: I, x: &Deal, y: &Deal| swap(wrong_u(i, x, y), x.l(), y.l());
        go(&mut e, relay(&[Call(prepare(me, a.l())), Call(prepare(me, b.l()))]));
        no(&mut e, 102, relay(&[Call(wrong_u(a.create(), &a, &b))]));
        no(&mut e, 102, relay(&[Call(wrong_loan(a.create(), &a, &b))]));
        go(&mut e, relay(&[Call(a.create()), Call(b.create())]));
        no(&mut e, 102, relay(&[Call(wrong_loan(a.cancel(), &a, &b))]));
        no(&mut e, 102, relay(&[Call(wrong_u(b.accept(), &b, &a))]));
        no(&mut e, 106, relay(&[Call(wrong_loan(b.accept(), &b, &a))]));
        go(&mut e, relay(&[Call(a.accept()), Call(b.accept())]));
        e.time(NOW + 1000);
        no(&mut e, 102, relay(&[Call(wrong_u(a.repay(other), &a, &b))]));
        no(&mut e, 106, relay(&[Call(wrong_loan(a.repay(other), &a, &b))]));
        // The right terms with the borrower of the other loan.
        let mut c = b.repay(other);
        c.data[31..].copy_from_slice(a.borrower().as_ref());
        no(&mut e, 106, relay(&[Call(c)]));
        no(&mut e, 102, relay(&[Call(wrong_loan(a.claim(), &a, &b))]));
        go(&mut e, relay(&[Call(a.claim()), Call(b.repay(other))]));
        for (x, y, x_end, y_end) in [(a, b, DEFAULT, REPAID), (b, a, REPAID, DEFAULT)] {
            for coin in [SOL, USDC] {
                let (to, amount) = owed(&x, x_end)[coin as usize];
                let not = owed(&y, y_end)[coin as usize].0;
                if not != to && amount > 0 {
                    no(&mut e, 102, relay(&[Call(x.pay(coin, not))]))
                }
                if coin == USDC {
                    no(&mut e, 102, relay(&[Call(wrong_u(x.pay(coin, to), &x, &y))]))
                }
                let before = e.bal(to, coin);
                go(&mut e, relay(&[Call(x.pay(coin, to))]));
                assert_eq!(e.bal(to, coin), before + amount as i128);
            }
            no(&mut e, 102, relay(&[Call(swap(x.refund(), x.maker, y.maker))]));
            go(&mut e, relay(&[Call(x.refund())]));
            empty(&e, &x, x_end);
        }
    }
}
/// A bad program sends the principal or the fee of an accept to itself: refused, also when the taker
/// signed. Only the borrower and the treasury can be paid.
#[test]
fn a_program_cannot_redirect_an_accept() {
    for (side, kind) in SHAPES {
        let mut e = env();
        let thief = pda(3).0;
        let d = e.deal(side, kind);
        e.open(&d);
        for place in [4, 5] {
            let mut c = d.accept();
            c.accounts[place].pubkey = if kind == SOL { thief } else { at(thief) };
            no(&mut e, 102, relay(&[Call(c)]));
        }
        go(&mut e, relay(&[Call(d.accept())]));
    }
}
/// Create twice at one address in one instruction, also when the first offer has ended and is paid in
/// between: the System program refuses (its error 0), and the whole instruction is undone.
#[test]
fn create_twice_in_one_instruction() {
    for (side, kind) in SHAPES {
        let mut e = env();
        let maker = pda(1).0;
        let d = Deal { maker, ..e.deal(side, kind) };
        let start = [prepare(maker, d.l()), d.create()];
        let end = [d.cancel(), d.pay(SOL, maker), d.pay(USDC, maker), d.refund()];
        let all = |parts: &[&[I]]| relay(&parts.concat().into_iter().map(Call).collect::<Vec<_>>());
        let before = money(&e, maker);
        no(&mut e, 0, all(&[&start, &start]));
        no(&mut e, 0, all(&[&start, &end, &start]));
        assert_eq!((money(&e, maker), e.exists(d.l())), (before, false));
        go(&mut e, all(&[&start, &end]));
        no(&mut e, 0, all(&[&start]));
        empty(&e, &d, CANCEL);
    }
}
/// Between two calls the caller tries to change the loan itself: the network refuses every byte and
/// every lamport, so only the loan program can move the money of a loan.
#[test]
fn a_caller_cannot_touch_the_loan() {
    let mut e = env();
    let me = pda(1).0;
    let d = Deal { maker: me, ..e.deal(BORROWER, USDC) };
    let start = [Call(prepare(me, d.l())), Call(d.create())];
    let after = |x: Step| relay(&[&start[..], &[x]].concat());
    for at in [0, 47, 120, 128] {
        network(&mut e, "ExternalAccountDataModified", after(Write(d.l(), at, 99)));
    }
    network(&mut e, LOST_SOL, after(Move(d.l(), me, 1)));
    // The caller cannot sign for the loan either: a transfer of the collateral.
    let theft = ix(TOKEN, vec![w(at(d.l())), w(at(me)), ro(d.l())], [&[3], &1u64.to_le_bytes()[..]].concat());
    network(&mut e, "PrivilegeEscalation", after(Odd(theft, 2, 1)));
    go(&mut e, relay(&start));
}
/// A signature given to a program is good for everything in that one instruction. The person signs what
/// should be the accept of one offer; the program accepts a much worse one with it. The loan program
/// cannot see that, so the guide must say: sign only for programs you trust.
#[test]
fn a_bad_program_can_misuse_a_signature() {
    let mut e = env();
    let [bad, person] = [0, 1].map(|i| e.people()[i]);
    let good = Deal { maker: bad, taker: person, ..e.deal(BORROWER, SOL) };
    let worse = Deal { id: good.id + 1, p: good.p * 10, c: 0, r: 0, ..good };
    e.open(&good);
    e.open(&worse);
    let before = money(&e, person);
    go(&mut e, relay(&[Call(worse.accept())]));
    assert_eq!(money(&e, person), plus(before, [-((worse.p + worse.fee()) as i128), 0]));
}

// ---------------------------------------------------------------- random lives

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
    fn amount(&mut self) -> u64 {
        match self.to(12) {
            0 | 1 => self.of(&[0, 1, 99, 100, 101, 329_599, 329_600]),
            2 => 60_000_000_000, // more than the book has
            _ => self.next() % 3_000_000_000,
        }
    }
}
/// A loan as this test expects it. `phase` 0 = the create was refused.
#[derive(Clone, Debug)]
struct Life {
    d: Deal,
    phase: u8,
    deadline: i64,
    ended: i64,
    sol_owed: u64,
    /// SOL above the receipt that belongs to nobody but the maker.
    extra: u64,
    in_u: u64,
    u: bool,
    paid: bool,
}
/// What a call should do: the money of everybody, the loan, and the books.
#[derive(Clone)]
struct Expect {
    money: BTreeMap<K, [i128; 2]>,
    lives: Vec<Life>,
    free: [[i128; 2]; 2],
    /// Per vault: loans that are not booked yet, and whether P is booked.
    list: [Vec<(usize, bool)>; 2],
    /// Per vault: what the hand got that is not in the book, by the design.
    outside: [[i128; 2]; 2],
    now: i64,
}
struct Story {
    e: Env,
    r: Rng,
    v: [Vault; 2],
    /// Two hands, two people, one program address of the relay.
    who: [K; 5],
    x: Expect,
    broken: BTreeMap<K, u8>,
    program_wallet: Option<K>,
    count: BTreeMap<String, u64>,
}
/// One loan call, with everything needed to say what it should do.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Do {
    Create,
    Cancel,
    Accept,
    Repay(K),
    Claim,
    Pay(u8),
    Refund,
}
impl Story {
    fn new(seed: u64) -> Self {
        let mut e = env();
        let p = e.people();
        // Enough for the largest late repayments of `finish`.
        for o in [p[0], p[3]] {
            e.vm.airdrop(&o, 10_000_000_000_000).unwrap();
        }
        let v = [p[0], p[3]].map(|o| Vault::open(o, &mut e));
        let who = [v[0].hand, v[1].hand, p[1], p[2], pda(1).0];
        let known = who.iter().chain([&TREASURY, &p[0], &p[3]]);
        let x = Expect {
            money: known.map(|k| (*k, money(&e, *k))).collect(),
            lives: vec![],
            free: [[F as i128; 2]; 2],
            list: Default::default(),
            outside: Default::default(),
            now: NOW,
        };
        Self { e, r: Rng(seed), v, who, x, broken: BTreeMap::new(), program_wallet: None, count: BTreeMap::new() }
    }
    fn vault_of(&self, k: K) -> Option<usize> {
        self.v.iter().position(|v| v.hand == k)
    }
    /// The call as `signer` must send it: through its vault, through the relay, or directly.
    fn by(&self, signer: K, i: I, levels: usize) -> (I, usize) {
        match self.vault_of(signer) {
            Some(n) => (nest(self.v[n].wrap(i), levels), levels + 1),
            None if signer == self.who[4] => (nest(i, levels.max(1)), levels.max(1)),
            None => (nest(i, levels), levels),
        }
    }
    /// What should happen, or None if the call must be refused. `levels` 0 = sent directly.
    fn expect(&self, n: usize, what: Do, levels: usize) -> Option<Expect> {
        let mut x = self.x.clone();
        let Life { d, .. } = x.lives[n].clone();
        let receipt = self.e.minimum(LEN);
        let vault = |k: K| self.vault_of(k);
        let mut paid_by_cpi = vec![];
        // Money of a person moves only if its account works.
        let ok = |k: K, coin: u8, amount: u64| amount == 0 || coin == SOL || !self.broken.contains_key(&k);
        macro_rules! give {
            ($k:expr, $coin:expr, $amount:expr) => {
                let (k, coin, amount) = ($k, $coin, $amount);
                if !ok(k, coin, amount) {
                    return None;
                }
                if coin == SOL && amount > 0 {
                    paid_by_cpi.push(k)
                }
                x.money.get_mut(&k).unwrap()[coin as usize] += amount as i128;
            };
        }
        macro_rules! take {
            ($k:expr, $coin:expr, $amount:expr) => {
                let (k, coin, amount) = ($k, $coin, $amount);
                let have = &mut x.money.get_mut(&k).unwrap()[coin as usize];
                *have -= amount as i128;
                if !ok(k, coin, amount) || *have < 0 || (coin == SOL && amount > 0 && self.program_wallet == Some(k)) {
                    return None;
                }
                if let Some(i) = vault(k) {
                    x.free[i][coin as usize] -= amount as i128;
                    if x.free[i][coin as usize] < 0 {
                        return None;
                    }
                }
            };
        }
        let life = x.lives[n].clone();
        let stake = owed(&d, CANCEL);
        let remember = |list: &mut Vec<(usize, bool)>| {
            let fits = list.len() < 8 && list.iter().all(|l| l.0 != n);
            list.push((n, false));
            fits
        };
        match what {
            Do::Create => {
                if let Some(i) = vault(d.maker) {
                    if !remember(&mut x.list[i]) {
                        return None;
                    }
                    // The owner pays the storage deposit.
                    x.money.get_mut(&self.v[i].o).unwrap()[0] -= receipt as i128;
                } else {
                    take!(d.maker, SOL, receipt);
                }
                take!(d.maker, SOL, stake[0].1);
                take!(d.maker, USDC, stake[1].1);
                (x.lives[n].phase, x.lives[n].sol_owed) = (1, stake[0].1);
                (x.lives[n].in_u, x.lives[n].u) = (stake[1].1, true);
            }
            Do::Cancel => {
                if life.phase != 1 {
                    return None;
                }
                x.lives[n].phase = CANCEL
            }
            Do::Accept => {
                if life.phase != 1 {
                    return None;
                }
                if let Some(i) = vault(d.taker) {
                    if !remember(&mut x.list[i]) {
                        return None;
                    }
                }
                let c = 1 - d.kind;
                if d.side == LENDER {
                    take!(d.taker, c, d.c);
                } else {
                    take!(d.taker, d.kind, d.p + d.fee());
                }
                give!(d.borrower(), d.kind, d.p);
                give!(TREASURY, d.kind, d.fee());
                let strays = life.in_u - stake[1].1;
                x.lives[n].phase = ACTIVE;
                x.lives[n].deadline = x.now + d.t as i64;
                x.lives[n].sol_owed = if c == SOL { d.c } else { 0 };
                x.lives[n].in_u = strays + if c == USDC { d.c } else { 0 };
            }
            Do::Repay(payer) => {
                // A vault repays only its own loans.
                if life.phase != ACTIVE || (vault(payer).is_some() && payer != d.borrower()) {
                    return None;
                }
                take!(payer, d.kind, d.r);
                x.lives[n].phase = REPAID;
                if d.kind == SOL {
                    x.lives[n].sol_owed = d.r
                } else {
                    x.lives[n].in_u += d.r
                }
            }
            Do::Claim => {
                if life.phase != ACTIVE || x.now < life.deadline {
                    return None;
                }
                x.lives[n].phase = DEFAULT
            }
            Do::Pay(coin) => {
                if life.phase < REPAID || (coin == USDC && !life.u) {
                    return None;
                }
                let to = owed(&d, life.phase)[coin as usize].0;
                let amount = if coin == SOL { life.sol_owed } else { life.in_u };
                give!(to, coin, amount);
                // The part that the design does not owe: stray coins, or a payout made before.
                let due = if coin == USDC && life.paid { 0 } else { owed(&d, life.phase)[coin as usize].1 };
                if let (Some(i), USDC) = (vault(to), coin) {
                    x.outside[i][1] += (amount - due) as i128
                }
                let l = &mut x.lives[n];
                if coin == SOL {
                    l.sol_owed = 0
                } else {
                    (l.in_u, l.u, l.paid) = (0, false, true);
                    l.extra += self.e.minimum(165);
                }
            }
            Do::Refund => {
                if life.phase < REPAID || life.sol_owed > 0 || !life.paid {
                    return None;
                }
                give!(d.maker, SOL, life.extra);
                if let Some(i) = vault(d.maker) {
                    x.outside[i][0] += life.extra as i128
                }
                x.lives[n].extra = 0;
            }
        }
        if matches!(what, Do::Cancel | Do::Repay(_) | Do::Claim) {
            x.lives[n].ended = x.now
        }
        // A direct SOL credit to a wallet that is a program fails inside another program.
        if levels > 0 && paid_by_cpi.iter().any(|k| self.program_wallet == Some(*k)) {
            return None;
        }
        Some(x)
    }
    fn call(&self, n: usize, what: Do) -> (K, I) {
        let d = &self.x.lives[n].d;
        match what {
            Do::Create => (d.maker, d.create()),
            Do::Cancel => (d.maker, d.cancel()),
            Do::Accept => (d.taker, d.accept()),
            Do::Repay(k) => (k, d.repay(k)),
            Do::Claim => (d.lender(), d.claim()),
            Do::Pay(coin) => (TREASURY, d.pay(coin, owed(d, self.x.lives[n].phase)[coin as usize].0)),
            Do::Refund => (TREASURY, d.refund()),
        }
    }
    /// Sends one loan call and compares everything with what was expected. Returns whether it passed.
    fn act(&mut self, n: usize, what: Do, levels: usize) -> bool {
        let (signer, call) = self.call(n, what);
        let (call, depth) = self.by(signer, call, levels);
        let want = self.expect(n, what, depth);
        let got = self.e.try_(&[budget(), call]);
        let name = format!("{what:?}").split('(').next().unwrap().to_string();
        assert_eq!(got.is_ok(), want.is_some(), "{what:?} depth {depth} {got:?}\n{:?}", self.x.lives[n]);
        // Refused only for a reason that the design knows, never for a mistake of this test.
        match &got {
            Ok(_) | Err(No::Code(1 | 4 | 17 | 105..=107 | 109 | 204 | 205)) => (),
            Err(No::Other(text)) if text.contains(LOST_SOL) || text.contains("InvalidArgument") => (),
            other => panic!("{what:?}: {other:?}"),
        }
        *self.count.entry(format!("{name} {}", if got.is_ok() { "done" } else { "refused" })).or_default() += 1;
        if let Some(x) = want {
            self.x = x
        }
        self.check(n);
        got.is_ok()
    }
    /// Nobody else can be named as the one who is paid, while there is something to pay.
    fn wrong_receiver(&mut self, n: usize, what: Do) {
        let (life, right) = (self.x.lives[n].clone(), self.call(n, what).1);
        let amount = match what {
            Do::Pay(SOL) => life.sol_owed,
            Do::Pay(_) => life.in_u,
            _ => life.extra,
        };
        let coin = if what == Do::Pay(USDC) { USDC } else { SOL };
        let wrong = self.r.of(&self.who);
        let (wrong, right_one) = (if coin == SOL { wrong } else { at(wrong) }, right.accounts[1].pubkey);
        if amount == 0 || wrong == right_one || self.expect(n, what, 0).is_none() {
            return;
        }
        let mut call = right;
        call.accounts[1].pubkey = wrong;
        *self.count.entry("wrong receiver refused".into()).or_default() += 1;
        no(&mut self.e, 102, call)
    }
    /// Books loan `n` in vault `i`, if it is time.
    fn settle(&mut self, i: usize, n: usize) -> bool {
        let life = self.x.lives[n].clone();
        let hand = self.v[i].hand;
        let place = self.x.list[i].iter().position(|l| l.0 == n);
        let mut x = self.x.clone();
        let code = match place {
            _ if life.phase == 0 => 202,
            None => 206,
            Some(at) => {
                let borrows = life.phase >= ACTIVE && life.phase != CANCEL && life.d.borrower() == hand;
                let pays = owed(&life.d, life.phase);
                let open = [life.sol_owed > 0, !life.paid];
                if borrows && !x.list[i][at].1 {
                    x.list[i][at].1 = true;
                    x.free[i][life.d.kind as usize] += life.d.p as i128;
                    0
                } else if life.phase < REPAID || (0..2).any(|c| pays[c].0 == hand && pays[c].1 > 0 && open[c]) {
                    207
                } else {
                    for (c, (to, amount)) in pays.into_iter().enumerate() {
                        if to == hand {
                            x.free[i][c] += amount as i128
                        }
                    }
                    x.list[i].remove(at);
                    0
                }
            }
        };
        let call = self.v[i].settle(&life.d);
        if code == 0 {
            self.e.ok(&[call]);
            self.x = x
        } else {
            self.e.no(code, &[call])
        }
        *self.count.entry(format!("settle {}", if code == 0 { "done" } else { "refused" })).or_default() += 1;
        self.check(n);
        code == 0
    }
    /// All money, all books and loan `n` are exactly as expected.
    fn check(&self, n: usize) {
        for (k, want) in &self.x.money {
            assert_eq!(money(&self.e, *k), *want, "the money of {k}")
        }
        for i in 0..2 {
            assert_eq!(self.v[i].free(&self.e), self.x.free[i], "the book of vault {i}");
            for c in 0..2 {
                assert!(self.x.money[&self.v[i].hand][c] >= self.x.free[i][c], "vault {i} has less than its book")
            }
        }
        let Some(l) = self.x.lives.get(n).filter(|l| l.phase > 0) else { return };
        assert_eq!(self.e.state(&l.d), stored(&l.d, l.phase, [l.deadline, l.ended], l.sol_owed, l.paid));
        assert_eq!(self.e.lamports(l.d.l()), self.e.minimum(LEN) + l.sol_owed + l.extra);
        assert_eq!((self.e.usdc(l.d.l()), self.e.exists(at(l.d.l()))), (l.in_u, l.u));
    }
    fn step(&mut self) {
        let n = self.x.lives.len();
        let levels = self.r.of(&[0, 0, 1, 2]);
        if n == 0 || (n < 12 && self.r.chance(12)) {
            let (maker, taker) = (self.r.of(&self.who), self.r.of(&self.who));
            let (side, kind) = self.r.of(&SHAPES);
            let [p, c, r] = [0; 3].map(|_| self.r.amount());
            let d = Deal { maker, taker, side, kind, p, c, r, t: self.r.of(&[0, 1, 100, 10_000]), id: n as u64 };
            self.x.lives.push(Life { d, phase: 0, deadline: 0, ended: 0, sol_owed: 0, extra: 0, in_u: 0, u: false, paid: false });
            self.e.ok(&[prepare(self.e.issuer(), d.l())]);
            if !self.act(n, Do::Create, levels) {
                self.x.lives.pop();
                // The address stays free for the next offer with this number.
            }
            return;
        }
        let n = self.r.to(n);
        let life = self.x.lives[n].clone();
        match self.r.to(20) {
            0..=8 => {
                // Mostly what can be done now.
                let what = match life.phase {
                    _ if self.r.chance(15) => self.r.of(&[Do::Create, Do::Cancel, Do::Accept, Do::Repay(life.d.taker), Do::Claim, Do::Pay(0), Do::Pay(1), Do::Refund]),
                    1 if self.r.chance(25) => Do::Cancel,
                    1 => Do::Accept,
                    ACTIVE if self.r.chance(50) => Do::Repay(if self.r.chance(60) { life.d.borrower() } else { self.r.of(&self.who) }),
                    ACTIVE => Do::Claim,
                    _ => self.r.of(&[Do::Pay(SOL), Do::Pay(USDC), Do::Refund]),
                };
                // A second create is tested alone: the vault or the System program refuses it.
                if what == Do::Create {
                    let (signer, call) = self.call(n, what);
                    let call = self.by(signer, call, levels).0;
                    let got = self.e.try_(&[prepare(self.e.issuer(), life.d.l()), budget(), call]);
                    assert!([0, 204, 205].map(|c| Err(No::Code(c))).contains(&got), "{got:?}");
                    self.check(n)
                } else {
                    // Anybody may try to accept.
                    if what == Do::Accept && life.phase == 1 && self.r.chance(30) {
                        self.x.lives[n].d.taker = self.r.of(&self.who)
                    }
                    if let Do::Pay(_) | Do::Refund = what {
                        self.wrong_receiver(n, what)
                    }
                    self.act(n, what, levels);
                }
            }
            9..=11 => {
                self.settle(self.r.0 as usize & 1, n);
            }
            12 | 13 => self.stray(n),
            14 | 15 => {
                self.x.now += self.r.of(&[1, 99, 100, 10_000]);
                self.e.time(self.x.now)
            }
            16 | 17 => self.owner(n),
            _ => self.trouble(),
        }
    }
    /// A stranger sends coins to a hand or to a loan, or makes the USDC account of a loan again.
    fn stray(&mut self, n: usize) {
        let from = self.e.issuer();
        let x = 1 + self.r.next() % 1_000_000;
        let (l, u) = (self.x.lives[n].d.l(), self.x.lives[n].u);
        match self.r.to(5) {
            0 | 1 => {
                let i = self.r.to(2);
                let coin = self.r.to(2);
                let to = self.v[i].hand;
                self.e.ok(&[if coin == 0 { sol(from, to, x) } else { usdc(from, to, x) }]);
                self.x.money.get_mut(&to).unwrap()[coin] += x as i128;
                self.x.outside[i][coin] += x as i128;
            }
            2 => {
                self.e.ok(&[sol(from, l, x)]);
                self.x.lives[n].extra += x
            }
            3 if u => {
                self.e.ok(&[usdc(from, l, x)]);
                self.x.lives[n].in_u += x
            }
            _ => {
                self.e.ok(&[prepare(from, l)]);
                self.x.lives[n].u = true
            }
        }
        self.check(n)
    }
    /// An owner brings money, or takes out what the book allows.
    fn owner(&mut self, n: usize) {
        let i = self.r.to(2);
        let v = self.v[i];
        let coin = self.r.to(2);
        let x = self.r.amount().min(5_000_000_000);
        if self.r.chance(60) {
            self.e.ok(&[v.deposit(coin as u8, x)]);
            self.x.free[i][coin] += x as i128;
            self.x.money.get_mut(&v.hand).unwrap()[coin] += x as i128;
            self.x.money.get_mut(&v.o).unwrap()[coin] -= x as i128;
        } else {
            let (free, have) = (self.x.free[i][coin], self.x.money[&v.hand][coin]);
            // Money outside the book stays while a loan is not booked: it may be a payout.
            let booked = if self.x.list[i].is_empty() { free.min(x as i128) } else { x as i128 };
            let call = v.withdraw(coin as u8, x, v.o);
            if booked > free {
                self.e.no(204, &[call])
            } else if x as i128 > have {
                self.e.no(1, &[call]) // the hand has less
            } else {
                self.e.ok(&[call]);
                self.x.free[i][coin] -= booked;
                self.x.outside[i][coin] -= x as i128 - booked;
                self.x.money.get_mut(&v.hand).unwrap()[coin] -= x as i128;
                self.x.money.get_mut(&v.o).unwrap()[coin] += x as i128;
            }
        }
        self.check(n)
    }
    /// One of the two people breaks or repairs its USDC account, or makes its wallet a program.
    fn trouble(&mut self) {
        let k = self.who[2 + self.r.to(2)];
        if let Some(how) = self.broken.remove(&k) {
            heal(&mut self.e, k, how)
        } else if self.program_wallet.is_none() && self.r.chance(15) {
            deploy(&mut self.e, k);
            self.program_wallet = Some(k)
        } else {
            let how = self.r.of(&[GIVEN, FROZEN]);
            hurt(&mut self.e, k, how);
            self.broken.insert(k, how);
        }
    }
    /// The way out. First the vaults alone, while the others are still broken: every loan of a vault
    /// ends, everything it is owed arrives, and its money is its book. Then everybody else.
    fn finish(&mut self) {
        let hands = [self.v[0].hand, self.v[1].hand];
        let lives = self.x.lives.len();
        for alone in [true, false] {
            if !alone {
                for (k, how) in std::mem::take(&mut self.broken) {
                    heal(&mut self.e, k, how)
                }
            }
            for n in 0..lives {
                let d = self.x.lives[n].d;
                let mine = |k: K| !alone || hands.contains(&k);
                if self.x.lives[n].phase == 1 && mine(d.maker) {
                    assert!(self.act(n, Do::Cancel, 1))
                }
                if self.x.lives[n].phase == ACTIVE && mine(d.lender()) {
                    self.x.now = self.x.now.max(self.x.lives[n].deadline);
                    self.e.time(self.x.now);
                    assert!(self.act(n, Do::Claim, 1))
                }
                if self.x.lives[n].phase == ACTIVE && mine(d.borrower()) {
                    // Every borrower can repay late. The owner of a vault brings what is missing.
                    if let Some(i) = self.vault_of(d.borrower()) {
                        let coin = d.kind as usize;
                        self.e.ok(&[self.v[i].deposit(d.kind, d.r)]);
                        self.x.free[i][coin] += d.r as i128;
                        self.x.money.get_mut(&hands[i]).unwrap()[coin] += d.r as i128;
                        self.x.money.get_mut(&self.v[i].o).unwrap()[coin] -= d.r as i128;
                    }
                    assert!(self.act(n, Do::Repay(d.borrower()), 1))
                }
                let phase = self.x.lives[n].phase;
                if phase < REPAID {
                    continue;
                }
                for coin in if self.r.chance(50) { [SOL, USDC] } else { [USDC, SOL] } {
                    let l = &self.x.lives[n];
                    let waits = if coin == SOL { l.sol_owed > 0 } else { l.u };
                    if waits && mine(owed(&d, phase)[coin as usize].0) {
                        // Straight to the loan program, so that a program wallet is paid as well.
                        assert!(self.act(n, Do::Pay(coin), 0))
                    }
                }
                if !alone {
                    assert!(self.act(n, Do::Refund, 0));
                    empty(&self.e, &d, phase)
                }
            }
            for i in 0..2 {
                for n in 0..lives {
                    while self.settle(i, n) {}
                }
                assert!(self.x.list[i].is_empty(), "vault {i} still waits for {:?}", self.x.list[i]);
                // The money of the vault = its book, and the gifts and deposits that came on top.
                let have = money(&self.e, hands[i]);
                assert_eq!(have, plus(self.v[i].free(&self.e), self.x.outside[i]));
            }
        }
        for v in self.v {
            v.drain(&mut self.e, self.v[0].o)
        }
    }
}
/// Two vaults, two people and a program live with up to twelve loans at once. After every step the money
/// of everybody and both books are exact. LOAN_TRACES and LOAN_SEED set the size.
#[test]
fn random_lives_with_two_vaults() {
    let number = |name: &str, default| std::env::var(name).map_or(default, |x| x.parse().unwrap());
    let (traces, seed) = (number("LOAN_TRACES", 60), number("LOAN_SEED", 1));
    let mut count: BTreeMap<String, u64> = BTreeMap::new();
    for t in 0..traces {
        let seed = seed * 1_000_000 + t;
        let run = std::panic::catch_unwind(|| {
            let mut story = Story::new(seed);
            for _ in 0..120 {
                story.step()
            }
            story.finish();
            story.count
        });
        let Ok(run) = run else { panic!("trace {seed}: LOAN_SEED={} LOAN_TRACES={}", seed / 1_000_000, t + 1) };
        for (k, v) in run {
            *count.entry(k).or_default() += v
        }
    }
    println!("{count:#?}");
    assert!(traces < 60 || count.contains_key("wrong receiver refused"));
    for what in ["Create", "Cancel", "Accept", "Repay", "Claim", "Pay", "Refund", "settle"] {
        for how in ["done", "refused"] {
            // A cancel or a create is refused only by chance.
            assert!(traces < 60 || count.contains_key(&format!("{what} {how}")), "never seen: {what} {how}")
        }
    }
}
