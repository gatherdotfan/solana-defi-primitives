//! The plain life of a loan, in all shapes and with every end, and special cases of it.
use solana_keypair::Keypair;
use solana_signer::Signer;
use solo_loan_tests::*;

const SHAPES: [(u8, u8); 4] = [(0, 0), (0, 1), (1, 0), (1, 1)];
const CANCEL: u8 = 5;
const REPAID: u8 = 3;
const DEFAULT: u8 = 4;

struct Want<'a> {
    d: &'a Deal,
    phase: u8,
    deadline: i64,
    ended: i64,
    taken: bool,
    owed: u64,
    paid: u8,
}
/// The 129 bytes, written out from the table in the design.
fn record(x: Want, bump: u8) -> Vec<u8> {
    let d = x.d;
    let (b, l) = if x.taken { (d.borrower(), d.lender()) } else { (d.maker, d.maker) };
    let mut v = vec![x.phase];
    v.extend(d.terms());
    v.extend(x.deadline.to_le_bytes());
    v.extend(x.ended.to_le_bytes());
    v.extend(b.as_ref());
    v.extend(l.as_ref());
    v.extend(d.id.to_le_bytes());
    v.push(bump);
    v.extend(x.owed.to_le_bytes());
    v.push(x.paid);
    assert_eq!(v.len(), LEN);
    v
}
fn bump(d: &Deal) -> u8 {
    K::find_program_address(&[b"loan", d.maker.as_ref(), &d.id.to_le_bytes()], &PROGRAM).1
}

/// Every action that the phase forbids is refused with the right code.
fn refused_now(e: &mut Env, d: &Deal, phase: u8) {
    let other = e.people()[2];
    if phase != 1 {
        e.no(105, &[d.cancel()]);
        e.no(105, &[d.accept()]);
    }
    if phase != 2 {
        e.no(105, &[d.repay(other)]);
        e.no(105, &[d.claim()]);
    }
    if phase < 3 {
        for coin in [SOL, USDC] {
            e.no(105, &[d.pay(coin, d.maker)]);
        }
        e.no(105, &[d.refund()]);
    }
    // The address is never used twice.
    assert!(e.try_(&[prepare(d.maker, d.l()), d.create()]).is_err());
}

#[test]
fn every_shape_and_every_end() {
    for (side, kind) in SHAPES {
        for (end, late) in [(CANCEL, false), (REPAID, false), (REPAID, true), (DEFAULT, true)] {
            for sol_first in [true, false] {
                life(side, kind, end, late, sol_first)
            }
        }
    }
}
fn life(side: u8, kind: u8, end: u8, late: bool, sol_first: bool) {
    let mut e = Env::new();
    let d = e.deal(side, kind);
    let payer = e.people()[2];
    let coll = 1 - kind;
    let l = d.l();
    let who = [d.maker, d.taker, payer, TREASURY];
    let start: Vec<[i128; 2]> = who.iter().map(|k| [e.bal(*k, 0), e.bal(*k, 1)]).collect();
    // What everybody should have gained in the end, by the sentences of the design.
    let mut want = [[0i128; 2]; 4];
    let (b, n) = if side == 0 { (0, 1) } else { (1, 0) };
    let maker_coin = if side == 0 { coll } else { kind };
    let stake = if side == 0 { d.c } else { d.p + d.fee() };
    let b_ = bump(&d);

    e.open(&d);
    let deposit = e.minimum(LEN);
    let u_deposit = e.minimum(165);
    let owed = if maker_coin == SOL { stake } else { 0 };
    let mut x = record(Want { d: &d, phase: 1, deadline: 0, ended: 0, taken: false, owed, paid: 0 }, b_);
    assert_eq!(e.state(&d), x);
    assert_eq!(e.lamports(l), deposit + owed);
    assert_eq!(e.usdc(l), stake - owed);
    refused_now(&mut e, &d, 1);

    let mut owed = owed;
    let (mut deadline, taken) = (0, end != CANCEL);
    let mut ended = NOW + 5;
    e.time(NOW + 5);
    if end == CANCEL {
        e.ok(&[d.cancel()]);
    } else {
        e.ok(&[d.accept()]);
        deadline = NOW + 5 + d.t as i64;
        want[b][kind as usize] += d.p as i128;
        want[n][kind as usize] -= (d.p + d.fee()) as i128;
        want[3][kind as usize] += d.fee() as i128;
        want[b][coll as usize] -= d.c as i128;
        owed = if coll == SOL { d.c } else { 0 };
        x = record(Want { d: &d, phase: 2, deadline, ended: 0, taken, owed, paid: 0 }, b_);
        assert_eq!(e.state(&d), x);
        assert_eq!(e.lamports(l), deposit + owed);
        assert_eq!(e.usdc(l), d.c - owed);
        refused_now(&mut e, &d, 2);
        ended = if late { deadline } else { deadline - 1 };
        e.time(deadline - 1);
        e.no(107, &[d.claim()]);
        e.time(ended);
        if end == REPAID {
            e.ok(&[d.repay(payer)]);
            want[2][kind as usize] -= d.r as i128;
            want[n][kind as usize] += d.r as i128;
            want[b][coll as usize] += d.c as i128;
            if kind == SOL {
                owed = d.r
            }
        } else {
            e.ok(&[d.claim()]);
            want[n][coll as usize] += d.c as i128;
        }
    }
    let inside = [e.lamports(l) - deposit, e.usdc(l)];
    assert_eq!(e.state(&d), record(Want { d: &d, phase: end, deadline, ended, taken, owed, paid: 0 }, b_));
    assert_eq!(inside[0], owed);
    refused_now(&mut e, &d, end);
    e.time(ended + 1_000_000);

    // Who gets which coin.
    let (pr, co) = match end {
        REPAID => (d.lender(), d.borrower()),
        DEFAULT => (d.borrower(), d.lender()),
        _ => (d.maker, d.maker),
    };
    let to = |coin| if coin == kind { pr } else { co };
    let mut paid = [owed == 0, false];
    for coin in if sol_first { [SOL, USDC] } else { [USDC, SOL] } {
        if !(paid[0] && paid[1]) {
            e.no(105, &[d.refund()]);
        }
        let amount = inside[coin as usize];
        // Nobody else can be named as the receiver while there is something to pay.
        for wrong in [d.maker, d.taker, payer, TREASURY, l] {
            if wrong != to(coin) && amount > 0 {
                e.no(102, &[d.pay(coin, wrong)]);
            }
        }
        let before = e.bal(to(coin), coin);
        let l_before = e.lamports(l);
        e.ok(&[d.pay(coin, to(coin))]);
        assert_eq!(e.bal(to(coin), coin) - before, amount as i128);
        assert_eq!(e.lamports(l), if coin == SOL { l_before - amount } else { l_before + u_deposit });
        paid[coin as usize] = true;
    }
    assert!(!e.exists(at(l)));
    assert_eq!(e.state(&d), record(Want { d: &d, phase: end, deadline, ended, taken, owed: 0, paid: 1 }, b_));
    // A repeated SOL payout does nothing, a USDC payout without U is refused.
    let same = e.lamports(l);
    e.ok(&[d.pay(SOL, to(SOL))]);
    e.no(109, &[d.pay(USDC, to(USDC))]);
    assert_eq!(e.lamports(l), same);
    e.no(102, &[ix(PROGRAM, vec![w(l), w(d.taker)], vec![6])]);
    e.ok(&[d.refund()]);
    assert_eq!(e.lamports(l), deposit);
    e.ok(&[d.refund()]);
    assert_eq!(e.lamports(l), deposit);
    refused_now(&mut e, &d, end);

    if end == CANCEL {
        want = [[0; 2]; 4]
    }
    // The receipt's part of the deposit stays; nothing else is missing.
    want[0][0] -= deposit as i128;
    for (i, k) in who.iter().enumerate() {
        for coin in [0, 1] {
            assert_eq!(e.bal(*k, coin as u8) - start[i][coin], want[i][coin], "{side} {kind} {end} person {i} coin {coin}");
        }
    }
}

/// A maker passes its own signing key as the loan. With a matching USDC account in place, only the
/// comparison of the address can stop it.
#[test]
fn a_signing_key_is_not_a_loan() {
    for (side, kind) in SHAPES {
        for lamports in [0, 1, 10_000_000] {
            let mut e = Env::new();
            let d = e.deal(side, kind);
            let false_loan = Keypair::new();
            let f = false_loan.pubkey();
            e.ok(&[prepare(d.maker, f)]);
            if lamports > 0 {
                let a = solana_account::Account { lamports, ..Default::default() };
                e.vm.set_account(f, a).unwrap();
            }
            let mut call = d.create();
            call.accounts[1] = s(f);
            call.accounts[2] = w(at(f));
            assert_eq!(e.try_with(&[call], &[&false_loan]), Err(No::Code(102)));
            assert_eq!(e.usdc(f), 0);
            e.open(&d);
        }
    }
}
/// The loan address of another maker or of another id, and the maker's wallet itself.
#[test]
fn create_takes_only_its_own_address() {
    let mut e = Env::new();
    let d = e.deal(0, 1);
    let p = e.people();
    for wrong in [loan(p[1], d.id), loan(d.maker, d.id + 1), loan(d.maker, d.id.swap_bytes()), d.maker, at(d.l()), TREASURY] {
        e.ok(&[prepare(d.maker, wrong)]);
        let mut call = d.create();
        call.accounts[1] = w(wrong);
        call.accounts[2] = w(at(wrong));
        e.no(102, &[call]);
    }
}
/// Anyone can make an account of zeros that belongs to the program. No action takes it.
#[test]
fn an_account_of_zeros_is_not_a_loan() {
    for len in [LEN, LEN - 1, LEN + 1] {
        let mut e = Env::new();
        let mut d = e.deal(0, 1);
        let k = Keypair::new();
        let f = k.pubkey();
        let rent = e.minimum(len);
        let mut data = vec![0, 0, 0, 0];
        data.extend(rent.to_le_bytes());
        data.extend((len as u64).to_le_bytes());
        data.extend(PROGRAM.as_ref());
        e.try_with(&[ix(SYSTEM, vec![s(d.maker), s(f)], data)], &[&k]).unwrap();
        e.ok(&[prepare(d.maker, f)]);
        let code = if len == LEN { 105 } else { 104 };
        d.taker = e.people()[1];
        let l = d.l();
        for call in [d.cancel(), d.accept(), d.repay(d.taker), d.claim(), d.pay(0, d.maker), d.pay(1, d.maker), d.refund()] {
            let mut c = call.clone();
            for a in &mut c.accounts {
                if a.pubkey == l {
                    a.pubkey = f
                } else if a.pubkey == at(l) {
                    a.pubkey = at(f)
                }
            }
            e.no(code, &[c]);
        }
    }
}
/// SOL that lies at the address before create lowers only the deposit, never the maker's side.
#[test]
fn early_sol_is_not_the_makers_side() {
    for (side, kind) in SHAPES {
        for early in [1, 661_774, 661_775, 661_776, 50_000_000_000] {
            let mut e = Env::new();
            let d = e.deal(side, kind);
            let stranger = e.people()[3];
            let min = e.minimum(LEN);
            assert_eq!(min, 661_775);
            let a = solana_account::Account { lamports: early, ..Default::default() };
            e.vm.set_account(d.l(), a).unwrap();
            let _ = stranger;
            e.ok(&[prepare(d.maker, d.l())]);
            let before = [e.bal(d.maker, 0), e.bal(d.maker, 1)];
            e.ok(&[d.create()]);
            let coin = if side == 0 { 1 - kind } else { kind } as usize;
            let stake = if side == 0 { d.c } else { d.p + d.fee() };
            let mut want = [min.saturating_sub(early) as i128, 0];
            want[coin] += stake as i128;
            assert_eq!([before[0] - e.bal(d.maker, 0), before[1] - e.bal(d.maker, 1)], want);
        }
    }
}
/// The maker's wallet cannot hold up the other side: neither payout looks at it.
#[test]
fn an_empty_maker_does_not_hold_up_a_payout() {
    let mut e = Env::new();
    e.rent(696);
    let d = e.deal(0, 1);
    e.open(&d);
    e.ok(&[d.accept()]);
    e.time(NOW + 1000);
    e.ok(&[d.claim()]);
    e.rent(6960);
    let all = e.lamports(d.maker);
    e.ok(&[sol(d.maker, TREASURY, all)]);
    assert!(!e.exists(d.maker));
    e.ok(&[d.pay(USDC, d.borrower())]);
    let before = e.lamports(d.taker);
    // Rent has risen: the loan needs a little SOL, as the design says, and nothing at the maker.
    let helper = e.people()[2];
    let need = e.minimum(LEN);
    let have = e.lamports(d.l()) - d.c;
    assert!(have < need);
    e.ok(&[sol(helper, d.l(), need - have), d.pay(SOL, d.taker)]);
    assert_eq!(e.lamports(d.taker) - before, d.c);
}
/// The fee to the unit, from the smallest to the largest principals, each time with a very large id. The
/// lender owns exactly P + fee, so one unit too much or too little shows.
#[test]
fn the_fee_is_exact() {
    for (p, fee) in [
        (1, 1),
        (99, 1),
        (100, 1),
        (101, 2),
        (199, 2),
        (200, 2),
        (4_294_967_300, 42_949_673),
        (9_007_199_254_741_000, 90_071_992_547_410),
        (9_007_199_254_741_001, 90_071_992_547_411),
        (8_999_999_999_999_999_900, 89_999_999_999_999_999),
        (8_999_999_999_999_999_901, 90_000_000_000_000_000),
        (9_000_000_000_000_000_000, 90_000_000_000_000_000),
    ] {
        for side in [BORROWER, LENDER] {
            let mut e = Env::new();
            let d = Deal { p, id: !p, ..e.deal(side, USDC) };
            let (lender, borrower) = (d.lender(), d.borrower());
            let mut a = e.vm.get_account(&at(lender)).unwrap();
            a.data[64..72].copy_from_slice(&(p + fee).to_le_bytes());
            e.vm.set_account(at(lender), a).unwrap();
            let before = e.usdc(borrower);
            e.open(&d);
            e.ok(&[d.accept()]);
            assert_eq!([e.usdc(lender), e.usdc(borrower) - before, e.usdc(TREASURY), e.usdc(d.l())], [0, p, fee, 0]);
        }
    }
}
