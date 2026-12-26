//! Wrong people, wrong accounts and wrong call data are refused, and change nothing.
use solana_account::Account;
use solana_instruction::Instruction as I;
use solo_loan_tests::*;
use std::collections::BTreeMap;

const SHAPES: [(u8, u8); 4] = [(0, 0), (0, 1), (1, 0), (1, 1)];

/// The three open doors of a loan: an offer, an active loan after its deadline, and an ended one.
fn open(side: u8, kind: u8) -> (Env, Deal) {
    let mut e = Env::new();
    let d = e.deal(side, kind);
    e.open(&d);
    (e, d)
}
fn active(side: u8, kind: u8) -> (Env, Deal) {
    let (mut e, d) = open(side, kind);
    e.ok(&[d.accept()]);
    e.time(NOW + 1000);
    (e, d)
}

#[test]
fn only_the_right_person_may_act() {
    for (side, kind) in SHAPES {
        let (mut e, d) = open(side, kind);
        for k in e.people().into_iter().skip(1).chain([e.issuer()]) {
            let mut c = d.cancel();
            c.accounts[0].pubkey = k;
            e.no(102, &[c]);
        }
        let (mut e, d) = active(side, kind);
        for k in e.people().into_iter().chain([e.issuer()]).filter(|k| *k != d.lender()) {
            let mut c = d.claim();
            c.accounts[0].pubkey = k;
            e.no(102, &[c]);
        }
        e.ok(&[d.claim()]);
    }
}
#[test]
fn every_signature_is_needed() {
    for (side, kind) in SHAPES {
        // Also with amounts of zero, where no other program would ask for the signature.
        for zero in [false, true] {
            let mut e = Env::new();
            let mut d = e.deal(side, kind);
            if zero {
                (d.p, d.c, d.r) = (0, 0, 0)
            }
            let unsigned = |mut i: solana_instruction::Instruction| {
                i.accounts[0].is_signer = false;
                i
            };
            e.ok(&[prepare(d.maker, d.l())]);
            e.no(103, &[unsigned(d.create())]);
            e.ok(&[d.create()]);
            e.no(103, &[unsigned(d.cancel())]);
            e.no(103, &[unsigned(d.accept())]);
            e.ok(&[d.accept()]);
            e.time(NOW + 1000);
            e.no(103, &[unsigned(d.repay(d.taker))]);
            e.no(103, &[unsigned(d.claim())]);
            e.ok(&[d.repay(d.taker)]);
        }
    }
}
/// A signed accept or repay is good only for the terms and the borrower that were signed.
#[test]
fn terms_and_borrower_are_compared_byte_by_byte() {
    for (side, kind) in SHAPES {
        let (mut e, d) = open(side, kind);
        for i in 1..31 {
            let mut c = d.accept();
            c.data[i] ^= 1;
            e.no(106, &[c]);
        }
        e.ok(&[d.accept()]);
        for i in 1..63 {
            let mut c = d.repay(d.taker);
            c.data[i] ^= 1;
            e.no(106, &[c]);
        }
        e.ok(&[d.repay(d.taker)]);
    }
}
#[test]
fn call_data_must_fit_exactly() {
    let (mut e, d) = open(0, 1);
    let good = [d.create(), d.cancel(), d.accept(), d.repay(d.taker), d.claim(), d.pay(0, d.maker), d.pay(1, d.maker), d.refund()];
    for (i, len) in [39, 1, 31, 63, 1, 2, 2, 1].into_iter().enumerate() {
        assert_eq!(good[i].data.len(), len);
        for n in (0..len).chain([len + 1]) {
            let mut c = good[i].clone();
            c.data.resize(n, 0);
            e.no(101, &[c]);
        }
    }
    for action in 7..=255 {
        for n in [1, 2, 31, 39, 63] {
            let mut c = d.cancel();
            c.data = vec![0; n];
            c.data[0] = action;
            e.no(101, &[c]);
        }
    }
    for x in 2..=255 {
        for at in [9, 10] {
            let mut c = d.create();
            c.data[at] = x;
            e.no(101, &[c]);
        }
        let mut c = d.pay(0, d.maker);
        c.data[1] = x;
        e.no(101, &[c]);
    }
}
#[test]
fn the_number_of_accounts_must_fit_exactly() {
    let (mut e, d) = open(0, 1);
    for good in [d.create(), d.cancel(), d.accept(), d.repay(d.taker), d.claim(), d.pay(0, d.maker), d.pay(1, d.maker), d.refund()] {
        let mut more = good.clone();
        for _ in 0..12 {
            more.accounts.push(ro(MINT));
            e.no(102, &[more.clone()]);
        }
        let mut less = good.clone();
        while less.accounts.len() > 1 {
            less.accounts.pop();
            e.no(102, &[less.clone()]);
        }
    }
}
/// A copy of a real loan that belongs to another program, and the loan account of another deal.
#[test]
fn a_copied_loan_is_refused() {
    for (side, kind) in SHAPES {
        for phase in 1..=5u8 {
            let (mut e, d) = if phase == 1 || phase == 5 { open(side, kind) } else { active(side, kind) };
            let mut a = e.vm.get_account(&d.l()).unwrap();
            a.data[0] = phase;
            for owner in [SYSTEM, TOKEN, ATA, K::new_from_array([9; 32])] {
                e.vm.set_account(d.l(), Account { owner, ..a.clone() }).unwrap();
                let calls = [d.cancel(), d.accept(), d.repay(d.taker), d.claim(), d.pay(0, d.maker), d.pay(1, d.maker), d.refund()];
                for c in calls {
                    e.no(104, &[c]);
                }
            }
        }
    }
}
/// U is compared in every action that lists it, also when no USDC moves.
#[test]
fn the_loans_usdc_account_is_compared() {
    for (side, kind) in SHAPES {
        let mut e = Env::new();
        let d = e.deal(side, kind);
        let twin = Deal { id: 8, ..d };
        e.open(&twin);
        e.ok(&[prepare(d.maker, d.l())]);
        let others = [at(twin.l()), at(d.maker), at(d.taker), at(TREASURY), d.maker, MINT];
        let try_all = |e: &mut Env, good: solana_instruction::Instruction| {
            for k in others {
                let mut c = good.clone();
                let slot = c.accounts.iter().position(|a| a.pubkey == at(d.l())).unwrap();
                c.accounts[slot].pubkey = k;
                e.no(102, &[c]);
            }
            e.ok(&[good]);
        };
        try_all(&mut e, d.create());
        try_all(&mut e, d.accept());
        try_all(&mut e, d.repay(d.taker));
        try_all(&mut e, d.pay(1, if kind == 1 { d.lender() } else { d.borrower() }));
    }
    // Missing altogether at create.
    let mut e = Env::new();
    let d = e.deal(0, 0);
    e.no(109, &[d.create()]);
}
/// USDC goes only to an account that still belongs to its person.
#[test]
fn a_usdc_account_that_was_given_away_is_not_paid() {
    for victim in ["borrower", "treasury"] {
        let (mut e, d) = open(1, 1);
        let k = if victim == "borrower" { d.borrower() } else { TREASURY };
        let thief = e.people()[3];
        let mut a = e.vm.get_account(&at(k)).unwrap();
        let whole = a.clone();
        a.data[32..64].copy_from_slice(thief.as_ref());
        e.vm.set_account(at(k), a).unwrap();
        e.no(109, &[d.accept()]);
        e.vm.set_account(at(k), whole).unwrap();
        // The taker's own source is this account in one case, so the good call is tried again.
        e.ok(&[d.accept()]);
    }
    // A payout waits until the account is given back.
    let (mut e, d) = active(0, 1);
    let thief = e.people()[3];
    e.ok(&[give_account(d.lender(), d.lender(), thief)]);
    e.ok(&[d.repay(d.borrower())]);
    e.no(109, &[d.pay(USDC, d.lender())]);
    // The borrower is not held up by it.
    let before = e.lamports(d.borrower());
    e.ok(&[d.pay(SOL, d.borrower())]);
    assert_eq!(e.lamports(d.borrower()) - before, d.c);
    e.ok(&[give_account(d.lender(), thief, d.lender()), d.pay(USDC, d.lender()), d.refund()]);
}
/// Fee and principal at the edge of 64 bits, for every shape.
#[test]
fn the_largest_principal() {
    const MOST: u64 = 18_264_103_043_276_783_777;
    for (side, kind) in SHAPES {
        let mut e = Env::new();
        let mut d = e.deal(side, kind);
        e.ok(&[prepare(d.maker, d.l())]);
        d.p = MOST + 1;
        e.no(108, &[d.create()]);
        d.p = u64::MAX;
        e.no(108, &[d.create()]);
        d.p = MOST;
        if side == 0 {
            e.ok(&[d.create()]);
        } else {
            // Nobody has that much, so the transfer itself fails with code 1 of the other program.
            e.no(1, &[d.create()]);
        }
    }
}
/// Zero amounts work through a whole life, without any receiving account.
#[test]
fn zero_amounts() {
    for (side, kind) in SHAPES {
        for end in ["cancel", "repay", "claim"] {
            let mut e = Env::new();
            let mut d = e.deal(side, kind);
            (d.p, d.c, d.r, d.t) = (0, 0, 0, 0);
            for k in [d.maker, d.taker, TREASURY] {
                e.vm.set_account(at(k), Account::default()).unwrap();
            }
            e.open(&d);
            let l = d.l();
            if end == "cancel" {
                e.ok(&[d.cancel()]);
            } else {
                e.ok(&[d.accept()]);
                e.ok(&[if end == "repay" { d.repay(d.taker) } else { d.claim() }]);
            }
            e.ok(&[d.pay(USDC, MINT), d.pay(SOL, MINT), d.refund()]);
            assert_eq!(e.lamports(l), e.minimum(LEN));
            assert!(!e.exists(at(l)));
        }
    }
}

/// Every action number with every length from 1 to 256, and every number of accounts: the same error and the same
/// number of compute units. Code that was added behind an unknown input costs units, also when it answers like the rest.
fn units(e: &mut Env, c: I) -> (u32, u64) {
    e.vm.expire_blockhash();
    let payer = e.issuer();
    let mut m = solana_transaction::Transaction::new_with_payer(&[c], Some(&payer));
    m.message.recent_blockhash = e.vm.latest_blockhash();
    let r = e.vm.simulate_transaction(m).expect_err("a wrong call worked");
    match r.err {
        solana_transaction::TransactionError::InstructionError(_, solana_instruction_error::InstructionError::Custom(x)) => (x, r.meta.compute_units_consumed),
        x => panic!("{x:?}"),
    }
}
fn unsigned() -> (Env, Deal) {
    let mut e = Env::new();
    let vm = std::mem::take(&mut e.vm).with_sigverify(false);
    e.vm = vm;
    let d = e.deal(0, 1);
    e.open(&d);
    (e, d)
}
const LENS: [usize; 7] = [39, 1, 31, 63, 1, 2, 1];

#[test]
fn every_action_number_with_every_length() {
    let (mut e, d) = unsigned();
    let mut seen: BTreeMap<String, BTreeMap<u64, Vec<(usize, usize)>>> = BTreeMap::new();
    let mut n = 0;
    for action in 0..256usize {
        for len in 1..=256usize {
            if LENS.get(action) == Some(&len) { continue }
            let mut data = vec![0; len];
            data[0] = action as u8;
            let (code, cu) = units(&mut e, ix(PROGRAM, vec![w(d.l()), w(d.maker)], data));
            assert_eq!(code, 101, "action {action} length {len}");
            let class = if action < 7 { format!("action {action}") } else { "unknown".into() };
            seen.entry(class).or_default().entry(cu).or_default().push((action, len));
            n += 1;
        }
    }
    assert_eq!(n, 256 * 256 - 7);
    let mut bad = vec![];
    for (class, m) in &seen {
        if m.len() != 1 { bad.push(class.clone()) }
    }
    assert!(bad.is_empty(), "different work behind the same error: {bad:?}")
}

#[test]
fn every_number_of_accounts() {
    let (mut e, d) = unsigned();
    let mut bad = vec![];
    for (name, good) in [("create", d.create()), ("cancel", d.cancel()), ("accept", d.accept()), ("repay", d.repay(d.taker)), ("claim", d.claim()), ("pay SOL", d.pay(0, d.maker)), ("pay USDC", d.pay(1, d.maker)), ("refund", d.refund())] {
        let mut costs: BTreeMap<i64, Vec<usize>> = BTreeMap::new();
        for n in 0..=20usize {
            if n == good.accounts.len() { continue }
            let mut list = good.accounts.clone();
            list.truncate(n);
            while list.len() < n { list.push(w([at(d.l()), d.maker, d.l(), d.taker][list.len() % 4])) }
            let (code, cu) = units(&mut e, ix(PROGRAM, list.clone(), good.data.clone()));
            assert_eq!(code, 102, "{name} with {n} accounts");
            let mut data = vec![0; good.data.len()]; // the same list and length with an unknown action
            data[0] = 255;
            let (_, base) = units(&mut e, ix(PROGRAM, list, data));
            costs.entry(cu as i64 - base as i64).or_default().push(n);
        }
        if costs.len() != 1 { bad.push(name) }
    }
    assert!(bad.is_empty(), "different work behind the same error: {bad:?}")
}
