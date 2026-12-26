//! More tests of the compiled file, written after looking at the coverage of its instructions: every byte of large numbers and times, the largest principal, long lists of
//! different accounts, repeated accounts side by side, a program address whose 32 bytes differ, the highest
//! rent, and the exact number of every refusal to pay out. The last test reads the file.
use solana_account::Account;
use solana_instruction::{AccountMeta as M, Instruction as I};
use solo_loan_tests::*;

const SHAPES: [(u8, u8); 4] = [(0, 0), (0, 1), (1, 0), (1, 1)];
const REPAID: u8 = 3;
const DEFAULTED: u8 = 4;
const CANCELLED: u8 = 5;

/// The 129 bytes, from the table in the design.
fn record(d: &Deal, phase: u8, times: [i64; 2], sol_owed: u64, paid: u8) -> Vec<u8> {
    let taken = matches!(phase, 2..=4);
    let (borrower, lender) = if taken { (d.borrower(), d.lender()) } else { (d.maker, d.maker) };
    let (_, bump) = K::find_program_address(&[b"loan", d.maker.as_ref(), &d.id.to_le_bytes()], &PROGRAM);
    let mut v = vec![phase];
    v.extend(d.terms());
    v.extend(times.iter().flat_map(|t| t.to_le_bytes()));
    v.extend(borrower.as_ref());
    v.extend(lender.as_ref());
    v.extend(d.id.to_le_bytes());
    v.push(bump);
    v.extend(sol_owed.to_le_bytes());
    v.push(paid);
    assert_eq!(v.len(), LEN);
    v
}
/// Who receives a coin at the end, from the design.
fn receiver(d: &Deal, end: u8, coin: u8) -> K {
    match end {
        CANCELLED => d.maker,
        REPAID if coin == d.kind => d.lender(),
        DEFAULTED if coin != d.kind => d.lender(),
        _ => d.borrower(),
    }
}
/// The eight good calls, in the order of the actions, each in the state that it needs.
fn calls(d: &Deal, payer: K, end: u8) -> [I; 8] {
    let pay = |coin| d.pay(coin, receiver(d, end, coin));
    [d.create(), d.cancel(), d.accept(), d.repay(payer), d.claim(), pay(SOL), pay(USDC), d.refund()]
}
fn full(x: &[u8]) -> bool {
    x.iter().all(|b| *b != 0)
}

// ---------------------------------------------------------------- large numbers

/// A loan of amounts and times that fill all their bytes: every byte is stored, compared and paid out. The
/// times are once far in the future and once before 1970, and the duration is above the half of u32.
#[test]
fn every_byte_of_every_number() {
    let mut lives = 0;
    for (side, kind) in SHAPES {
        for end in [CANCELLED, REPAID, DEFAULTED] {
            for start in [0x1121_3141_5161_7181, -0x0102_0304_0506_0708] {
                large(side, kind, end, start);
                lives += 1
            }
        }
    }
    assert_eq!(lives, 24);
}
fn large(side: u8, kind: u8, end: u8, start: i64) {
    let mut e = Env::new();
    let payer = e.people()[2];
    let d = Deal {
        p: 0x1122_3344_5566_7788,
        c: 0x2132_4354_6576_8798,
        r: 0x3142_5364_7586_9718,
        t: 0xf1e2_d3c4,
        id: 0x8182_8384_8586_8788,
        ..e.deal(side, kind)
    };
    let who = [d.borrower(), d.lender(), payer, TREASURY];
    // Everybody gets exactly what the loan will ask for, on top of what everybody has.
    let issuer = e.issuer();
    for (k, coin, x) in [(who[0], 1 - kind, d.c), (who[1], kind, d.p + d.fee()), (payer, kind, d.r)] {
        if coin == SOL {
            let a = e.vm.get_account(&k).unwrap();
            e.vm.set_account(k, Account { lamports: a.lamports + x, ..a }).unwrap()
        } else {
            e.ok(&[ix(TOKEN, vec![w(MINT), w(at(k)), sr(issuer)], [&[7], &x.to_le_bytes()[..]].concat())])
        }
    }
    let has = |e: &Env| who.map(|k| [e.bal(k, SOL), e.bal(k, USDC)]);
    let before = has(&e);
    let (l, deposit) = (d.l(), e.minimum(LEN));

    e.time(start);
    e.open(&d);
    let mut owed = match (side, kind) {
        (0, USDC) => d.c,
        (1, SOL) => d.p + d.fee(),
        _ => 0,
    };
    assert_eq!(e.state(&d), record(&d, 1, [0, 0], owed, 0));
    let accepted = start + 0x0011_1111_1111;
    let deadline = accepted + 0xf1e2_d3c4;
    let mut ended = accepted;
    e.time(accepted);
    if end == CANCELLED {
        e.ok(&[d.cancel()]);
    } else {
        e.ok(&[d.accept()]);
        owed = if kind == USDC { d.c } else { 0 };
        assert_eq!(e.state(&d), record(&d, 2, [deadline, 0], owed, 0));
        assert_eq!((e.lamports(l) - deposit, e.usdc(l)), (owed, d.c - owed));
        // Too early by one second, by each byte of the time, and by so much that the clock is negative and the
        // deadline is not.
        for early in [1, 1 << 8, 1 << 16, 1 << 24, 1 << 32, 1 << 40, 1 << 48, 1 << 56, 1 << 62] {
            e.time(deadline - early);
            e.no(107, &[d.claim()]);
        }
        // On the deadline itself a claim works. The real end comes much later, at a time without one byte in
        // common with the deadline, so that nothing can take the one for the other.
        e.time(deadline);
        let there = e.vm.clone();
        e.ok(&[d.claim()]);
        assert_eq!(e.state(&d), record(&d, DEFAULTED, [deadline, deadline], owed, 0));
        e.vm = there;
        ended = deadline + 0x0203_0405_0607_0809;
        assert!(ended.to_le_bytes().iter().zip(deadline.to_le_bytes()).all(|(a, b)| *a != b));
        e.time(ended);
        if end == REPAID {
            e.ok(&[d.repay(payer)]);
            owed = if kind == SOL { d.r } else { d.c }
        } else {
            e.ok(&[d.claim()])
        }
    }
    let times = [if end == CANCELLED { 0 } else { deadline }, ended];
    assert!(full(&d.terms()[2..]) && full(&ended.to_le_bytes()) && full(&deadline.to_le_bytes()));
    assert_eq!(e.state(&d), record(&d, end, times, owed, 0));
    e.ok(&[d.pay(USDC, receiver(&d, end, USDC))]);
    e.ok(&[d.pay(SOL, receiver(&d, end, SOL))]);
    e.ok(&[d.refund()]);
    assert_eq!(e.state(&d), record(&d, end, times, 0, 1));
    assert_eq!(e.lamports(l), deposit);

    let (p, c, r, fee) = (d.p as i128, d.c as i128, d.r as i128, d.fee() as i128);
    // Borrower, lender, payer, treasury: the coin of the principal and the coin of the collateral.
    let want = match end {
        CANCELLED => [[0, 0]; 4],
        REPAID => [[p, 0], [r - p - fee, 0], [-r, 0], [fee, 0]],
        _ => [[p, -c], [-p - fee, c], [0, 0], [fee, 0]],
    };
    let after = has(&e);
    for i in 0..4 {
        for coin in [SOL, USDC] {
            let paid_deposit = if who[i] == d.maker && coin == SOL { deposit as i128 } else { 0 };
            let gain = after[i][coin as usize] - before[i][coin as usize] + paid_deposit;
            assert_eq!(gain, want[i][(coin != kind) as usize], "{side}{kind} end {end}: person {i}, coin {coin}");
        }
    }
}

/// A principal that divides by 100 has no rounding in its fee, and the machine code takes another way. Around the
/// largest possible principal it is refused or stored exactly like every other one.
#[test]
fn the_largest_principal_with_and_without_rounding() {
    const MOST: u64 = 18_264_103_043_276_783_777;
    let mut results = [0; 2];
    for kind in [SOL, USDC] {
        let mut e = Env::new();
        let mut d = e.deal(BORROWER, kind);
        for p in [MOST - 77, MOST - 78, MOST - 76, MOST, MOST + 1, MOST + 23, MOST + 24, u64::MAX - 15, u64::MAX] {
            (d.p, d.id) = (p, p);
            let fits = p as u128 + (p as u128).div_ceil(100) <= u64::MAX as u128;
            if fits {
                e.open(&d);
                assert_eq!(e.state(&d), record(&d, 1, [0, 0], if kind == USDC { d.c } else { 0 }, 0));
                e.ok(&[d.cancel()]);
            } else {
                e.no(108, &[prepare(d.maker, d.l()), d.create()]);
            }
            results[fits as usize] += 1;
        }
    }
    assert_eq!(results, [10, 8]);
}

/// Amounts whose lower four bytes are all zero: they are not nothing. SOL that is owed is refused a refund, is paid
/// to the last lamport, and early SOL at the address of the loan covers the whole deposit.
#[test]
fn amounts_with_an_empty_lower_half() {
    const HALF: u64 = 1 << 32;
    let mut held_back = 0;
    for (side, kind) in SHAPES {
        for end in [CANCELLED, REPAID, DEFAULTED] {
            for early in [0, HALF, 3 * HALF + 1] {
                let mut e = Env::new();
                let d = Deal { p: 5 * HALF, c: 2 * HALF, r: 7 * HALF, ..e.deal(side, kind) };
                let (l, deposit) = (d.l(), e.minimum(LEN));
                if early > 0 {
                    e.vm.set_account(l, Account { lamports: early, ..Default::default() }).unwrap()
                }
                e.ok(&[prepare(d.maker, l)]);
                let before = [e.bal(d.maker, SOL), e.bal(d.maker, USDC)];
                e.ok(&[d.create()]);
                let mut cost = [if early > 0 { 0 } else { deposit as i128 }, 0];
                cost[(if side == BORROWER { 1 - kind } else { kind }) as usize] += [d.c, d.p + d.fee()][side as usize] as i128;
                assert_eq!([before[0] - e.bal(d.maker, SOL), before[1] - e.bal(d.maker, USDC)], cost);
                if end == CANCELLED {
                    e.ok(&[d.cancel()])
                } else {
                    e.ok(&[d.accept()]);
                    e.time(NOW + d.t as i64);
                    e.ok(&[if end == REPAID { d.repay(d.borrower()) } else { d.claim() }])
                }
                e.ok(&[d.pay(USDC, receiver(&d, end, USDC))]);
                let owed = u64::from_le_bytes(e.state(&d)[120..128].try_into().unwrap());
                let to = receiver(&d, end, SOL);
                let before = e.lamports(to);
                if owed > 0 && !(end == CANCELLED && side == LENDER) {
                    assert_eq!(owed % HALF, 0);
                    e.no(105, &[d.refund()]);
                    held_back += 1
                }
                e.ok(&[d.pay(SOL, to)]);
                assert_eq!(e.lamports(to) - before, owed);
                assert_eq!(e.state(&d)[120..], [0, 0, 0, 0, 0, 0, 0, 0, 1]);
                e.ok(&[d.refund()]);
                assert_eq!((e.lamports(l), e.exists(at(l))), (deposit, false));
            }
        }
    }
    // SOL is owed after the cancel of a borrower's SOL, after every repayment and after a default on USDC.
    assert_eq!(held_back, 3 * (1 + 4 + 2));
}

/// Refuses `call` with `code` while the account `k` is `bad`, and puts everything back.
#[track_caller]
fn refused(e: &mut Env, k: K, bad: Account, code: u32, call: &I) {
    let good = e.vm.clone();
    e.vm.set_account(k, bad).unwrap();
    e.no(code, std::slice::from_ref(call));
    e.vm = good
}
/// The account with another number of lamports.
fn holding(e: &Env, k: K, lamports: u64) -> Account {
    Account { lamports, ..e.vm.get_account(&k).unwrap() }
}
/// A token account that is none. Two can really happen: it is missing, or somebody only sent SOL to its address.
/// The others cannot, and test the program's own check: four wrong lengths, and an owner that differs from the
/// token program in one byte of each quarter.
fn spoiled(e: &Env, k: K) -> Vec<Account> {
    let good = e.vm.get_account(&at(k)).unwrap();
    let real = [Account::default(), Account { lamports: 5_000_000, ..Default::default() }];
    let lengths = [0, 82, 164, 166].map(|n| {
        let mut a = good.clone();
        a.data.resize(n, 0);
        a
    });
    let owners = [3, 11, 19, 27].map(|i| {
        let mut owner = TOKEN.to_bytes();
        owner[i] ^= 1;
        Account { owner: K::new_from_array(owner), ..good.clone() }
    });
    [&real[..], &lengths, &owners].concat()
}
/// Money that cannot go out is refused by the program itself, with its own number. 109: the USDC account of the
/// loan or of a receiver is none, or it is closed already. 108: the loan has too little SOL, or the receiver
/// would have more lamports than a number holds. The network never lets 108 happen here; this is the second
/// lock. Nothing changes, and the good calls still work afterwards.
#[test]
fn money_that_cannot_go_out_names_the_reason() {
    let (mut sol_seen, mut usdc_seen, mut twice) = (0, 0, 0);
    for (side, kind) in SHAPES {
        for end in [CANCELLED, REPAID, DEFAULTED] {
            let mut e = Env::new();
            let payer = e.people()[2];
            let d = e.deal(side, kind);
            let l = d.l();
            e.ok(&[prepare(d.maker, l)]);
            for bad in spoiled(&e, l) {
                refused(&mut e, at(l), bad, 109, &d.create());
                usdc_seen += 1
            }
            e.ok(&[d.create()]);
            if end == CANCELLED {
                e.ok(&[d.cancel()])
            } else {
                // The principal goes to the borrower and the fee to the treasury.
                for (k, x) in [(d.borrower(), d.p), (TREASURY, d.fee())] {
                    if kind == SOL {
                        let rich = holding(&e, k, u64::MAX - x + 1);
                        refused(&mut e, k, rich, 108, &d.accept());
                        sol_seen += 1
                    } else {
                        for bad in spoiled(&e, k) {
                            refused(&mut e, at(k), bad, 109, &d.accept());
                            usdc_seen += 1
                        }
                    }
                }
                if (side, kind) == (1, SOL) {
                    let poor = holding(&e, l, d.p - 1);
                    refused(&mut e, l, poor, 108, &d.accept());
                    sol_seen += 1
                }
                e.ok(&[d.accept()]);
                e.time(NOW + d.t as i64);
                e.ok(&[if end == REPAID { d.repay(payer) } else { d.claim() }])
            }
            let to = [SOL, USDC].map(|coin| receiver(&d, end, coin));
            let [sol, usdc] = [SOL, USDC].map(|coin| d.pay(coin, to[coin as usize]));
            let owed = u64::from_le_bytes(e.state(&d)[120..128].try_into().unwrap());
            if owed > 0 {
                let (poor, rich) = (holding(&e, l, owed - 1), holding(&e, to[0], u64::MAX - owed + 1));
                refused(&mut e, l, poor, 108, &sol);
                refused(&mut e, to[0], rich, 108, &sol);
                sol_seen += 2
            }
            for k in [l, to[1]] {
                // Without USDC to pay out, the account of the receiver is not looked at.
                if k == l || e.usdc(l) > 0 {
                    for bad in spoiled(&e, k) {
                        refused(&mut e, at(k), bad, 109, &usdc);
                        usdc_seen += 1
                    }
                }
            }
            e.ok(&[usdc.clone(), sol]);
            e.no(109, &[usdc]);
            twice += 1;
            let rich = holding(&e, d.maker, u64::MAX - (e.lamports(l) - e.minimum(LEN)) + 1);
            refused(&mut e, d.maker, rich, 108, &d.refund());
            sol_seen += 1;
            e.ok(&[d.refund()]);
        }
    }
    // Accept: 4 loans in SOL with two receivers, 2 of them paid by the loan. SOL is owed after 2 cancels, 4
    // repayments and 2 defaults. A refund in each of the 12 ends.
    assert_eq!(sol_seen, 4 * 2 + 2 + 8 * 2 + 12);
    // Create: 12 loans. Accept: 4 loans in USDC with two receivers. Payout: 12 times the loan, 8 times the receiver.
    assert_eq!((usdc_seen, twice), (10 * (12 + 4 * 2 + 12 + 8), 12));
}

// ---------------------------------------------------------------- lists of accounts

/// A call with up to 200 accounts too many: different ones of every length, and repeated ones between them.
/// The program must step over all of them to find the call data. It finds good data there, so it does not
/// say 101 but 102, the wrong number of accounts.
#[test]
fn long_lists_of_different_accounts() {
    let mut e = Env::new();
    let d = e.deal(0, 1);
    e.open(&d);
    let lengths = [0, 1, 7, 8, 9, 15, 16, 82, 129, 165, 355, 1000, 10_001];
    let extra: Vec<K> = (0..26u8).map(|i| K::new_from_array(std::array::from_fn(|j| 100 + i + j as u8))).collect();
    for (i, k) in extra.iter().enumerate() {
        let data = vec![255; lengths[i % lengths.len()]];
        e.vm.set_account(*k, Account { lamports: 1_000_000_000, data, owner: ATA, ..Default::default() }).unwrap();
    }
    let mut tried = 0;
    for good in calls(&d, d.taker, CANCELLED) {
        for repeats in [0, 1, 3] {
            let mut call = good.clone();
            for k in &extra {
                call.accounts.push(ro(*k));
                call.accounts.extend(vec![ro(extra[0]); repeats]);
                e.no(102, &[call.clone()]);
                tried += 1;
            }
        }
        let mut call = good.clone();
        call.accounts.extend(extra.iter().cycle().take(200).map(|k| ro(*k)));
        e.no(102, &[call]);
    }
    assert_eq!(tried, 8 * 3 * 26);
    e.ok(&[d.accept()]);
}
/// Every list of one to nine accounts in which each account is new, the first one again, or the one before
/// it again. The number of accounts is wrong for the call, so it is refused with 102 whatever is repeated.
#[test]
fn repeated_accounts_in_every_pattern() {
    let mut e = Env::new();
    let d = e.deal(1, 0);
    e.open(&d);
    let state = e.state(&d);
    let new = [d.taker, d.l(), at(d.l()), at(d.taker), d.maker, TREASURY, SYSTEM, TOKEN, MINT];
    let mut tried = 0;
    for n in 1..=9 {
        // A cancel takes two accounts and a create takes six.
        let data = if n == 2 { d.create().data } else { d.cancel().data };
        for pattern in 0..3usize.pow(n - 1) {
            let mut list: Vec<M> = vec![s(new[0])];
            for i in 1..n as usize {
                let k = match pattern / 3usize.pow(i as u32 - 1) % 3 {
                    0 => new[i],
                    1 => new[0],
                    _ => list[i - 1].pubkey,
                };
                list.push(if k == new[0] { s(k) } else { w(k) })
            }
            e.no(102, &[ix(PROGRAM, list, data.clone())]);
            tried += 1;
        }
    }
    assert_eq!(tried, 9841);
    assert_eq!(e.state(&d), state);
}
/// The slots that a call does not use may repeat any account of the call, also side by side: the money still
/// moves exactly as always. Every other slot is still read from its right place.
#[test]
fn unused_slots_may_repeat_any_account() {
    let mut worked = 0;
    for (side, kind) in SHAPES {
        let mut e = Env::new();
        let d = e.deal(side, kind);
        e.ok(&[prepare(d.maker, d.l())]);
        // Create, accept and repay, with the slots that are free when SOL and when USDC comes in.
        let sol_in = [if side == 0 { kind == USDC } else { kind == SOL }, if side == 0 { kind == SOL } else { kind == USDC }, kind == SOL];
        let free: [Vec<usize>; 3] = [
            if sol_in[0] { vec![3, 5] } else { vec![] },
            if !sol_in[1] { vec![6] } else if kind == SOL { vec![3, 7] } else { vec![3] },
            if sol_in[2] { vec![3, 5] } else { vec![4] },
        ];
        for (good, free) in [d.create(), d.accept(), d.repay(d.taker)].into_iter().zip(free) {
            let start = e.vm.clone();
            let mut results = vec![];
            let n = good.accounts.len();
            for choice in 0..n.pow(free.len() as u32) {
                let mut call = good.clone();
                for (i, slot) in free.iter().enumerate() {
                    call.accounts[*slot] = good.accounts[choice / n.pow(i as u32) % n].clone()
                }
                e.vm = start.clone();
                e.ok(&[call]);
                // One of the choices is the good call itself, so all must end as it does.
                let keys = [d.maker, d.taker, TREASURY, d.l()].into_iter().flat_map(|k| [k, at(k)]);
                results.push(keys.map(|k| e.vm.get_account(&k)).collect::<Vec<_>>());
                worked += !free.is_empty() as usize
            }
            assert!(results.windows(2).all(|x| x[0] == x[1]), "{side}{kind}: another result");
            e.vm = start;
            e.ok(&[good]);
        }
    }
    assert_eq!(worked, 36 * 2 + (64 + 8 + 8 + 8) + (36 + 6) * 2);
}

// ---------------------------------------------------------------- another program address

/// The program at an address whose 32 bytes are all different, as a real one has. The usual test address
/// repeats one byte, so that a comparison of the wrong bytes would not be seen.
#[test]
fn a_program_address_with_different_bytes() {
    let home = K::new_from_array(std::array::from_fn(|i| 200 - 5 * i as u8));
    let file = std::fs::read(std::env::var("LOAN_PROGRAM").unwrap_or("../program/target/deploy/solo_loan.so".into())).unwrap();
    for (side, kind) in SHAPES {
        for end in [CANCELLED, REPAID, DEFAULTED] {
            let mut e = Env::new();
            e.vm.add_program(home, &file).unwrap();
            let d = e.deal(side, kind);
            let l = K::find_program_address(&[b"loan", d.maker.as_ref(), &d.id.to_le_bytes()], &home).0;
            let there = |mut i: I| {
                i.program_id = home;
                for m in &mut i.accounts {
                    if m.pubkey == d.l() {
                        m.pubkey = l
                    } else if m.pubkey == at(d.l()) {
                        m.pubkey = at(l)
                    }
                }
                i
            };
            let [create, cancel, accept, repay, claim, pay_sol, pay_usdc, refund] = calls(&d, d.taker, end).map(there);
            e.ok(&[prepare(d.maker, l)]);
            // The loan address of the other program is refused here, and this one there.
            let mut wrong = create.clone();
            wrong.accounts[1].pubkey = d.l();
            wrong.accounts[2].pubkey = at(d.l());
            e.no(102, &[wrong]);
            e.ok(&[create]);
            assert_eq!(e.vm.get_account(&l).unwrap().owner, home);
            for call in [cancel.clone(), accept.clone()] {
                e.no(104, &[I { program_id: PROGRAM, ..call }]);
            }
            // The same loan, but its owner differs in one byte.
            let real = e.vm.get_account(&l).unwrap();
            for byte in 0..32 {
                let mut owner = home.to_bytes();
                owner[byte] ^= 1;
                e.vm.set_account(l, Account { owner: K::new_from_array(owner), ..real.clone() }).unwrap();
                e.no(104, &[accept.clone()]);
            }
            e.vm.set_account(l, real).unwrap();
            if end == CANCELLED {
                e.ok(&[cancel])
            } else {
                e.ok(&[accept]);
                e.time(NOW + d.t as i64);
                e.ok(&[if end == REPAID { repay } else { claim }])
            }
            e.ok(&[pay_sol, pay_usdc, refund]);
            assert_eq!((e.lamports(l), e.exists(at(l))), (e.minimum(LEN), false));
            assert_eq!(e.vm.get_account(&l).unwrap().data[0], end);
        }
    }
}

/// Every address that the program compares, wrong in one bit of each of its 32 bytes. In a list it is another
/// account with a perfect copy of the right one; the owner of the loan, the owner and the holder of a USDC account
/// and the person in the record are changed in place.
#[test]
fn every_byte_of_every_address() {
    let mut tried = 0;
    for (side, kind) in SHAPES {
        for end in [CANCELLED, REPAID, DEFAULTED] {
            let mut e = Env::new();
            let d = e.deal(side, kind);
            let (l, payer) = (d.l(), e.people()[2]);
            e.ok(&[prepare(d.maker, l)]);
            let [create, cancel, accept, repay, claim, pay_sol, pay_usdc, refund] = calls(&d, payer, end);
            let person = |at: usize| (l, 102, at);
            // The call, the places in its list that are compared, and what is changed in place: account, code, place.
            // Place 0 is the owner of the account.
            let own = (l, 104, 0);
            let pays = |to: K| vec![(at(l), 109, 0), (at(to), 109, 0), (at(to), 109, 32)];
            let mut accept_in_place = vec![own];
            if kind == USDC {
                accept_in_place.extend(pays(d.borrower()).into_iter().chain(pays(TREASURY)).filter(|x| x.0 != at(l)))
            }
            let mut steps = vec![(create, vec![1, 2], vec![(at(l), 109, 0)])];
            if end == CANCELLED {
                steps.push((cancel, vec![], vec![own, person(if side == BORROWER { 47 } else { 79 })]))
            } else {
                steps.push((accept, vec![2, 4, 5], accept_in_place));
                steps.push(if end == REPAID { (repay, vec![2], vec![own]) } else { (claim, vec![], vec![own, person(79)]) })
            }
            let filled = pays_out(&d, end, USDC);
            let mut in_place = vec![own, (at(l), 109, 0)];
            if filled {
                in_place.extend(pays(receiver(&d, end, USDC)).split_off(1))
            }
            steps.push((pay_usdc, if filled { vec![1, 2] } else { vec![2] }, in_place));
            steps.push((pay_sol, if pays_out(&d, end, SOL) { vec![1] } else { vec![] }, vec![own]));
            steps.push((refund, vec![1], vec![own]));
            for (call, places, in_place) in steps {
                if call.data[0] == 3 || call.data[0] == 4 {
                    e.time(NOW + d.t as i64)
                }
                for byte in 0..32 {
                    let twin = |k: K| {
                        let mut k = k.to_bytes();
                        k[byte] ^= 1 << (byte % 8);
                        K::new_from_array(k)
                    };
                    for place in &places {
                        let mut wrong = call.clone();
                        let k = call.accounts[*place].pubkey;
                        wrong.accounts[*place].pubkey = twin(k);
                        if let Some(a) = e.vm.get_account(&k) {
                            e.vm.set_account(twin(k), a).unwrap()
                        }
                        if call.data[0] == 0 && *place == 1 {
                            // The wrong loan with its own USDC account, so that only the address itself is wrong.
                            let ready = e.vm.get_account(&at(l)).unwrap();
                            wrong.accounts[2].pubkey = at(twin(k));
                            e.vm.set_account(at(twin(k)), ready).unwrap()
                        }
                        e.no(102, &[wrong]);
                        tried += 1
                    }
                    for (k, code, at) in &in_place {
                        let good = e.vm.get_account(k).unwrap();
                        let mut bad = good.clone();
                        if *at == 0 {
                            bad.owner = twin(good.owner)
                        } else {
                            bad.data[at + byte] ^= 1 << (byte % 8)
                        }
                        e.vm.set_account(*k, bad).unwrap();
                        e.no(*code, std::slice::from_ref(&call));
                        e.vm.set_account(*k, good).unwrap();
                        tried += 1
                    }
                }
                e.ok(&[call])
            }
        }
    }
    assert_eq!(tried, 32 * 212)
}
/// Whether anything of `coin` is left to pay out at the end.
fn pays_out(d: &Deal, end: u8, coin: u8) -> bool {
    match end {
        CANCELLED => coin == if d.side == BORROWER { 1 - d.kind } else { d.kind },
        REPAID => true,
        _ => coin != d.kind,
    }
}

// ---------------------------------------------------------------- the highest rent

/// The highest rent per byte that Solana's own library can calculate with. A deposit is then about 450,000 SOL
/// and still exact: the maker pays it at create and gets back what the receipt does not need.
#[test]
fn the_highest_rent_that_can_exist() {
    const HIGHEST: u64 = 1_759_197_129_867;
    for (side, kind) in SHAPES {
        for end in [CANCELLED, REPAID, DEFAULTED] {
            let mut e = Env::new();
            let d = e.deal(side, kind);
            for k in e.people().into_iter().chain([e.issuer(), TREASURY]) {
                let a = e.vm.get_account(&k).unwrap();
                e.vm.set_account(k, Account { lamports: 1 << 60, ..a }).unwrap()
            }
            e.rent(HIGHEST);
            let deposit = 257 * HIGHEST;
            let u_deposit = 293 * HIGHEST;
            let before = e.lamports(d.maker);
            e.open(&d);
            let locked = if (side == BORROWER) == (kind == USDC) { [d.c, d.p + d.fee()][side as usize] } else { 0 };
            assert_eq!(before - e.lamports(d.maker), deposit + u_deposit + locked);
            assert_eq!(e.lamports(d.l()), deposit + locked);
            if end == CANCELLED {
                e.ok(&[d.cancel()])
            } else {
                e.ok(&[d.accept()]);
                e.time(NOW + d.t as i64);
                e.ok(&[if end == REPAID { d.repay(d.borrower()) } else { d.claim() }])
            }
            e.ok(&[d.pay(USDC, receiver(&d, end, USDC)), d.pay(SOL, receiver(&d, end, SOL))]);
            let before = e.lamports(d.maker);
            e.ok(&[d.refund()]);
            assert_eq!((e.lamports(d.l()), e.lamports(d.maker) - before), (deposit, u_deposit));
        }
    }
}

// ---------------------------------------------------------------- the file

/// The number by which the machine code names a system call: Murmur3 of its name.
fn murmur3(name: &str) -> u32 {
    let mut h = 0u32;
    let mix = |k: u32| k.wrapping_mul(0xcc9e_2d51).rotate_left(15).wrapping_mul(0x1b87_3593);
    let parts = name.as_bytes().chunks_exact(4);
    let rest = parts.remainder().iter().rev().fold(0, |x, b| x << 8 | *b as u32);
    for p in parts {
        h = (h ^ mix(u32::from_le_bytes(p.try_into().unwrap()))).rotate_left(13).wrapping_mul(5).wrapping_add(0xe654_6b64)
    }
    h ^= mix(rest) ^ name.len() as u32;
    h = (h ^ h >> 16).wrapping_mul(0x85eb_ca6b);
    h = (h ^ h >> 13).wrapping_mul(0xc2b2_ae35);
    h ^ h >> 16
}
/// The file has one part to read and one to run and none to write, calls only the system calls that it needs,
/// uses less than half of the stack that a function may use, and names no folder of the computer that built it.
#[test]
fn the_file_holds_only_what_it_needs() {
    let f = std::fs::read(std::env::var("LOAN_PROGRAM").unwrap_or("../program/target/deploy/solo_loan.so".into())).unwrap();
    let n = |at: usize, len: usize| f[at..at + len].iter().rev().fold(0, |x, b| x << 8 | *b as usize);
    assert_eq!(f[..5], *b"\x7fELF\x02");
    assert_eq!(n(48, 4), 3, "the version of the machine code");
    let parts: Vec<_> = (0..n(56, 2)).map(|i| n(32, 8) + 56 * i).filter(|at| n(*at, 4) == 1).collect();
    let rights: Vec<usize> = parts.iter().map(|at| n(at + 4, 4)).collect();
    assert_eq!(rights, [4, 1], "read only, then run only");
    let (start, size) = (n(parts[1] + 8, 8), n(parts[1] + 32, 8));
    assert_eq!(size, n(parts[1] + 40, 8));
    let names = n(40, 8) + 64 * n(62, 2);
    let sections: Vec<String> = (1..n(60, 2))
        .map(|i| f[n(names + 24, 8) + n(n(40, 8) + 64 * i, 4)..].iter().take_while(|b| **b != 0).map(|b| *b as char).collect())
        .collect();
    for x in &sections {
        assert!([".rodata", ".text", ".shstrtab"].contains(&x.as_str()), "a section {x}")
    }

    let needed = [
        "sol_get_sysvar", "sol_try_find_program_address", "sol_invoke_signed_c", "sol_memcpy_", "sol_memset_", "sol_panic_", "abort",
    ];
    let (mut calls, mut stack, mut wide) = (vec![], 0, false);
    for (i, x) in f[start..start + size].chunks_exact(8).enumerate() {
        if std::mem::replace(&mut wide, x[0] == 0x18) {
            wide = false;
            continue; // the second half of a wide number
        }
        let (into, from) = (x[1] & 15, x[1] >> 4);
        let (offset, number) = (i16::from_le_bytes([x[2], x[3]]), i32::from_le_bytes(x[4..].try_into().unwrap()));
        if x[0] == 0x85 && from == 0 {
            let name = needed.iter().find(|s| murmur3(s) == number as u32);
            calls.push(*name.unwrap_or_else(|| panic!("instruction {i} calls something else: {:#x}", number as u32)))
        }
        // Register 10 is the end of a function's 4096 bytes. It writes only inside them, except one word for the
        // next function. What it uses is counted from the start of them.
        let through = match x[0] & 7 {
            1 => from == 10,
            2 | 3 => into == 10,
            _ => false,
        };
        if through {
            let word = x[0] & 7 != 1 && offset == 0;
            assert!(word || (-4096..0).contains(&offset), "instruction {i} leaves its stack");
            stack = stack.max(if word { 0 } else { 4096 + offset as i32 + 8 })
        }
    }
    calls.sort();
    calls.dedup();
    for x in &needed[..3] {
        assert!(calls.contains(x), "never calls {x}")
    }
    assert!(stack > 500 && stack < 2048, "{stack} bytes of stack: less than half should be used");

    let has = |x: &[u8]| f.windows(x.len()).filter(|y| *y == x).count();
    for x in ["/Users/", "/home/", "/root/", "/private/", "/tmp/", ".cargo", "registry"] {
        assert_eq!(has(x.as_bytes()), 0, "the file names a folder: {x}")
    }
    // The two addresses that can never be changed again.
    // The compiler keeps one in a piece, or in four instructions that load 8 bytes each.
    let loads = |k: &[u8]| {
        let load = |w: &[u8]| f[start..start + size].windows(16).step_by(8).filter(|x| x[0] == 0x18 && x[4..8] == w[..4] && x[12..] == w[4..]).count();
        k.chunks_exact(8).map(load).min().unwrap()
    };
    for k in [MINT, TREASURY, ATA] {
        assert_eq!(has(k.as_ref()) + loads(k.as_ref()), 1, "the address {k}")
    }
}
