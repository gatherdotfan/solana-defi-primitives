//! What the other files leave out: every instruction of the network's own programs aimed at a loan, a Token
//! program that is replaced or stops working, the final file with a multisig vault as treasury, addresses made
//! dear on purpose, limits on loaded data, the frozen deployment, and mistakes with addresses and units.
//!
//! LOAN_PROGRAM, LOAN_TOKEN and LOAN_ATA name the program files; the other Token programs lie beside LOAN_TOKEN.
use solana_account::Account;
use solana_instruction::{AccountMeta as M, Instruction as I};
use solana_keypair::Keypair;
use solana_signer::Signer;
use solana_transaction::{Message, Transaction};
use solo_loan_tests::*;
use std::collections::BTreeMap;

const ACTIVE: u8 = 2;
const REPAID: u8 = 3;
const DEFAULTED: u8 = 4;
const CANCELLED: u8 = 5;
const LOADER: K = K::from_str_const("BPFLoaderUpgradeab1e11111111111111111111111");
const BUDGET: K = K::from_str_const("ComputeBudget111111111111111111111111111111");
const CLOCK: K = K::from_str_const("SysvarC1ock11111111111111111111111111111111");
const RENT: K = K::from_str_const("SysvarRent111111111111111111111111111111111");

// ---------------------------------------------------------------- a life and its book

fn scenes() -> Vec<(u8, u8, u8)> {
    let ends = [CANCELLED, REPAID, DEFAULTED];
    (0..12).map(|i| (i / 3 / 2, i / 3 % 2, ends[i as usize % 3])).collect()
}
fn receiver(d: &Deal, end: u8, coin: u8) -> K {
    match end {
        CANCELLED => d.maker,
        REPAID if coin == d.kind => d.lender(),
        DEFAULTED if coin != d.kind => d.lender(),
        _ => d.borrower(),
    }
}
/// The calls of a whole life, each with its name. The one that ends the loan needs the deadline.
fn steps(d: &Deal, end: u8, payer: K) -> Vec<(&'static str, Vec<I>)> {
    let mut v = vec![("create", vec![prepare(d.maker, d.l()), d.create()])];
    match end {
        CANCELLED => v.push(("cancel", vec![d.cancel()])),
        REPAID => v.extend([("accept", vec![d.accept()]), ("repay", vec![d.repay(payer)])]),
        _ => v.extend([("accept", vec![d.accept()]), ("claim", vec![d.claim()])]),
    }
    v.push(("pay USDC", vec![d.pay(USDC, receiver(d, end, USDC))]));
    v.push(("pay SOL", vec![d.pay(SOL, receiver(d, end, SOL))]));
    v.push(("refund", vec![d.refund()]));
    v
}
type Book = BTreeMap<(K, u8), i128>;
/// What everybody has gained or lost after a whole life, written from "Who gets what".
fn result(d: &Deal, end: u8, payer: K, deposit: u64) -> Book {
    let (p, c, r, fee) = (d.p as i128, d.c as i128, d.r as i128, d.fee() as i128);
    let mut b = Book::new();
    let mut add = |k: K, coin: u8, x: i128| *b.entry((k, coin)).or_default() += x;
    add(d.maker, SOL, -(deposit as i128));
    if end != CANCELLED {
        add(d.lender(), d.kind, -p - fee);
        add(d.borrower(), d.kind, p);
        add(TREASURY, d.kind, fee);
        add(d.borrower(), 1 - d.kind, -c);
        add(receiver(d, end, 1 - d.kind), 1 - d.kind, c);
        if end == REPAID {
            add(payer, d.kind, -r);
            add(d.lender(), d.kind, r)
        }
    }
    b
}
fn holds(e: &Env) -> Book {
    e.people().into_iter().chain([TREASURY]).flat_map(|k| [SOL, USDC].map(|c| ((k, c), e.bal(k, c)))).collect()
}
/// The loan is over, only its receipt is left, and everybody has exactly what the design says.
#[track_caller]
fn finished(e: &Env, d: &Deal, end: u8, payer: K, before: &Book) {
    let want = result(d, end, payer, e.minimum(LEN));
    for (who, now) in holds(e) {
        assert_eq!(now - before[&who], want.get(&who).copied().unwrap_or(0), "{who:?}, end {end}, {d:?}")
    }
    let l = e.state(d);
    assert_eq!((l[0], &l[120..], e.lamports(d.l()), e.lamports(at(d.l()))), (end, &[0, 0, 0, 0, 0, 0, 0, 0, 1][..], e.minimum(LEN), 0))
}
/// Runs the steps; at the one that ends an active loan the deadline has just come.
#[track_caller]
fn run(e: &mut Env, d: &Deal, list: &[(&'static str, Vec<I>)]) {
    for (name, calls) in list {
        if matches!(*name, "repay" | "claim") {
            e.time(NOW + d.t as i64)
        }
        let r = e.try_(calls);
        assert!(r.is_ok(), "{name}: {r:?}")
    }
}
fn file(name: &str, default: &str) -> Vec<u8> {
    let path = std::env::var(name).unwrap_or(default.into());
    std::fs::read(&path).unwrap_or_else(|x| panic!("{path}: {x}"))
}
fn program_file() -> Vec<u8> {
    file("LOAN_PROGRAM", "../program/target/deploy/solo_loan.so")
}
fn token_path() -> String {
    std::env::var("LOAN_TOKEN").unwrap_or("../artifacts/token-fixtures/p-token-1.0.0.so".into())
}
fn u64s(first: &[u8], x: u64) -> Vec<u8> {
    [first, &x.to_le_bytes()].concat()
}
/// One transaction, paid by the issuer: its compute units, or why it failed.
fn send(e: &mut Env, list: &[I], more: &[&Keypair]) -> Result<u64, String> {
    e.vm.expire_blockhash();
    let (payer, hash) = (e.issuer(), e.vm.latest_blockhash());
    let mut tx = Transaction::new_unsigned(Message::new_with_blockhash(list, Some(&payer), &hash));
    let need = tx.message.account_keys[..tx.message.header.num_required_signatures as usize].to_vec();
    let able: Vec<&Keypair> = e.keys.iter().chain(more.iter().copied()).filter(|k| need.contains(&k.pubkey())).collect();
    tx.sign(&able, hash);
    e.vm.send_transaction(tx).map(|m| m.compute_units_consumed).map_err(|x| format!("{:?}", x.err))
}

// ---------------------------------------------------------------- a thief tries everything

/// Everything of a loan that must not get worse: the SOL and the record of L, the USDC and the owner of U.
#[track_caller]
fn untouched(e: &Env, d: &Deal, before: &[Account; 2], what: &dyn Fn() -> String) {
    let [l, u] = [d.l(), at(d.l())].map(|k| e.vm.get_account(&k).unwrap_or_default());
    let coins = |x: &Account| u64::from_le_bytes(x.data[64..72].try_into().unwrap());
    let good = l.lamports >= before[0].lamports
        && (&l.data, l.owner, l.executable) == (&before[0].data, PROGRAM, false)
        && u.lamports >= before[1].lamports
        && u.owner == TOKEN
        && u.data.len() == 165
        && coins(&u) >= coins(&before[1])
        && u.data[..64] == before[1].data[..64]
        && u.data[72..] == before[1].data[72..];
    assert!(good, "{}", what())
}
/// A thief sends every instruction number of the Token, ATA, System, loader, stake, vote and lookup table
/// programs at a loan with money in both accounts, with many forms of data and orders of accounts, for the
/// Token program also inside its new batch instruction. Nothing ever leaves the loan or changes its owner.
#[test]
fn every_instruction_of_every_program_against_a_loan() {
    const OTHERS: [&str; 4] = [
        "BPFLoaderUpgradeab1e11111111111111111111111",
        "Stake11111111111111111111111111111111111111",
        "Vote111111111111111111111111111111111111111",
        "AddressLookupTab1e1111111111111111111111111",
    ];
    let (mut tried, mut worked, mut batches) = (0, BTreeMap::<String, u32>::new(), 0);
    // In both shapes one coin is in L and the other in U: SOL to be paid out, USDC to be paid out.
    for (kind, phase) in [(SOL, REPAID), (USDC, ACTIVE)] {
        let mut e = Env::new();
        let d = e.deal(BORROWER, kind);
        let [thief, friend] = [2, 3].map(|i| e.people()[i]);
        e.open(&d);
        e.ok(&[d.accept(), usdc(d.maker, d.l(), 5)]);
        if phase == REPAID {
            e.ok(&[d.repay(d.taker)])
        }
        let (l, u) = (d.l(), at(d.l()));
        let was = [l, u].map(|k| e.vm.get_account(&k).unwrap());
        assert!(was[0].lamports > e.minimum(LEN) && e.usdc(l) >= 5);
        let start = e.vm.clone();
        let mine = at(thief);
        let lists: Vec<Vec<M>> = vec![
            vec![w(u), w(mine), sr(thief)],
            vec![w(u), w(mine), ro(l), sr(thief)],
            vec![w(u), ro(MINT), w(mine), sr(thief)],
            vec![w(u), ro(MINT), sr(thief)],
            vec![w(u), w(MINT), ro(l), sr(thief)],
            vec![w(u), w(thief), sr(thief)],
            vec![w(u), sr(thief), ro(l)],
            vec![w(u), ro(MINT), ro(thief), ro(RENT)],
            vec![w(u), ro(thief)],
            vec![w(mine), w(u), sr(thief)],
            vec![w(MINT), w(u), sr(thief)],
            vec![w(l), w(thief), sr(thief)],
            vec![w(l), s(thief), ro(CLOCK), ro(RENT)],
            vec![s(thief), w(l), ro(l)],
            vec![s(thief), w(u), ro(thief), ro(MINT), ro(SYSTEM), ro(TOKEN)],
            vec![w(u), ro(MINT), w(mine), ro(l), ro(MINT), s(thief), ro(TOKEN)],
            vec![w(u), ro(MINT), w(mine), ro(mine), ro(MINT), s(thief), ro(TOKEN)],
            vec![w(l), w(u), w(mine), w(thief), ro(RENT), ro(CLOCK), sr(thief)],
        ];
        // The forms of data: nothing, an amount, amount and decimals, "authority kind, key", a key, two numbers and a key.
        let forms = |tag: &[u8]| -> Vec<Vec<u8>> {
            let key = thief.as_ref();
            let mut v = vec![tag.to_vec(), u64s(tag, 1), [tag, &1u64.to_le_bytes(), &[6]].concat(), [tag, key].concat()];
            v.extend((0..4).map(|kind| [tag, &[kind, 1], key].concat()));
            v.push([&u64s(tag, 1), &0u64.to_le_bytes()[..], key].concat());
            v.push([tag, &[1], &1u64.to_le_bytes()].concat()); // an optional amount
            v
        };
        let mut all: Vec<I> = vec![];
        for list in &lists {
            for tag in 0..=255u8 {
                all.extend(forms(&[tag]).into_iter().map(|x| ix(TOKEN, list.clone(), x)));
                // The batch: first a harmless transfer of nothing, then the attack.
                if tag < 60 {
                    for x in forms(&[tag]) {
                        let zero = u64s(&[3], 0);
                        let data = [&[255, 3, 9], &zero[..], &[list.len() as u8, x.len() as u8], &x].concat();
                        all.push(ix(TOKEN, [vec![w(mine), w(at(friend)), sr(thief)], list.clone()].concat(), data))
                    }
                }
            }
            for tag in 0..8u8 {
                all.extend(forms(&[tag]).into_iter().map(|x| ix(ATA, list.clone(), x)))
            }
            for program in OTHERS.map(K::from_str_const).into_iter().chain([SYSTEM]) {
                for tag in 0..24u8 {
                    all.extend(forms(&[tag, 0, 0, 0]).into_iter().map(|x| ix(program, list.clone(), x)))
                }
            }
        }
        for i in all {
            tried += 1;
            if e.try_(&[i.clone()]).is_ok() {
                untouched(&e, &d, &was, &|| format!("{} {:?} {:?}", i.program_id, i.data, i.accounts));
                *worked.entry(format!("{} {}", &i.program_id.to_string()[..5], i.data[0])).or_default() += 1;
                e.vm = start.clone()
            }
        }
        // The batch is really understood: the thief sends its own coins with it (only the newest Token program).
        let own = [&[255, 3, 9], &u64s(&[3], 7)[..], &[3, 9], &u64s(&[3], 8)].concat();
        let accounts = vec![w(mine), w(at(friend)), sr(thief), w(mine), w(u), sr(thief)];
        if e.try_(&[ix(TOKEN, accounts, own)]).is_ok() {
            batches += 1;
            assert_eq!(e.usdc(l), if kind == SOL { d.c + 5 + 8 } else { 5 + 8 })
        }
        // The loan still ends as it should.
        e.vm = start;
        if phase == ACTIVE {
            e.time(NOW + d.t as i64);
            e.ok(&[d.claim()])
        }
        let end = if phase == ACTIVE { DEFAULTED } else { REPAID };
        e.ok(&[d.pay(USDC, receiver(&d, end, USDC)), d.pay(SOL, receiver(&d, end, SOL)), d.refund()]);
        assert_eq!((e.lamports(l), e.lamports(u)), (e.minimum(LEN), 0))
    }
    println!("{tried} attempts; accepted, all harmless: {worked:?}; batch understood: {}", batches == 2);
    assert!(tried > 100_000 && worked.len() > 3, "{tried} {worked:?}");
    if token_path().contains("p-token") {
        assert_eq!(batches, 2)
    }
}
/// Somebody gives the loan itself an allowance over a USDC account, or hands such an account to it. Nobody can
/// use this: every action still takes USDC only from the signer's own rights, and pays only out of U.
#[test]
fn an_allowance_for_the_loan_is_worth_nothing() {
    let mut refused = 0;
    for (side, kind, end) in scenes() {
        let mut e = Env::new();
        let d = e.deal(side, kind);
        let [payer, victim] = [2, 3].map(|i| e.people()[i]);
        let theirs = at(victim);
        let before = holds(&e);
        for given in [vec![ix(TOKEN, vec![w(theirs), ro(d.l()), sr(victim)], u64s(&[4], u64::MAX))], vec![give_account(victim, victim, d.l())]] {
            e.vm.expire_blockhash();
            let fresh = e.vm.clone();
            e.ok(&given);
            let was = e.vm.get_account(&theirs);
            for (name, calls) in steps(&d, end, payer) {
                if matches!(name, "repay" | "claim") {
                    e.time(NOW + d.t as i64)
                }
                let good = calls.last().unwrap();
                for slot in 0..good.accounts.len() {
                    let mut bad = calls.clone();
                    bad.last_mut().unwrap().accounts[slot] = w(theirs);
                    let ready = e.vm.clone();
                    if e.try_(&bad).is_ok() {
                        // The slot was not used in this call.
                        assert_eq!(e.vm.get_account(&theirs), was, "{name} {slot}");
                        e.vm = ready
                    } else {
                        refused += 1
                    }
                }
                e.ok(&calls)
            }
            finished(&e, &d, end, payer, &before);
            assert_eq!(e.vm.get_account(&theirs), was);
            e.vm = fresh
        }
    }
    println!("{refused} refused");
    assert!(refused > 200, "{refused}")
}

// ---------------------------------------------------------------- the Token program changes

/// The network replaces the Token program in the middle of a loan, as it did in 2026: before every single step,
/// from every one of the three known versions to every other. No loan notices.
#[test]
fn the_token_program_is_replaced_in_the_middle() {
    let folder = std::path::PathBuf::from(token_path()).parent().unwrap().to_path_buf();
    let files = ["spl_token-3.5.0.so", "pinocchio_token_program.so", "p-token-1.0.0.so"].map(|n| std::fs::read(folder.join(n)).unwrap());
    let mut lives = 0;
    let mut e = Env::new();
    let fresh = e.vm.clone();
    let before = holds(&e);
    for (side, kind, end) in scenes() {
        let d = e.deal(side, kind);
        let payer = e.people()[2];
        let list = steps(&d, end, payer);
        for (old, new) in [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)] {
            for at_step in 1..list.len() {
                e.vm = fresh.clone();
                e.vm.add_program(TOKEN, &files[old]).unwrap();
                run(&mut e, &d, &list[..at_step]);
                e.vm.add_program(TOKEN, &files[new]).unwrap();
                run(&mut e, &d, &list[at_step..]);
                finished(&e, &d, end, payer, &before);
                lives += 1
            }
        }
    }
    assert_eq!(lives, 6 * 4 * (4 + 5 + 5))
}
/// The Token program refuses everything from some moment on, or between all steps: an outage, a pause, a bad
/// upgrade. Cancel, claim and every SOL payment still work. Only calls that move USDC wait, and when it works
/// again every coin comes out. A USDC loan cannot be repaid during the outage, so the lender can claim it.
#[test]
fn the_token_program_stops_working() {
    let (good, dead) = (std::fs::read(token_path()).unwrap(), program_file()); // the loan program refuses every Token call
    let (mut waited, mut worked) = (BTreeMap::<&str, u32>::new(), BTreeMap::<&str, u32>::new());
    for (side, kind, end) in scenes() {
        let mut e = Env::new();
        let d = e.deal(side, kind);
        let payer = e.people()[2];
        let before = holds(&e);
        e.ok(&[prepare(d.maker, d.l())]);
        for (name, mut calls) in steps(&d, end, payer) {
            calls.retain(|i| i.program_id == PROGRAM);
            if matches!(name, "repay" | "claim") {
                e.time(NOW + d.t as i64)
            }
            let moves_usdc = match name {
                "create" => (side == BORROWER) == (kind == SOL),
                "accept" => kind == USDC || side == LENDER,
                "repay" => kind == USDC,
                _ => name == "pay USDC",
            };
            e.vm.add_program(TOKEN, &dead).unwrap();
            if moves_usdc {
                e.no(101, &calls);
                *waited.entry(name).or_default() += 1;
                if name == "repay" {
                    let there = e.vm.clone();
                    e.ok(&[d.claim(), d.pay(SOL, d.lender())]);
                    e.vm = there
                }
                if name == "pay USDC" {
                    // The other coin does not wait, only the maker's deposit does.
                    let there = e.vm.clone();
                    e.ok(&[d.pay(SOL, receiver(&d, end, SOL))]);
                    e.no(105, &[d.refund()]);
                    e.vm = there
                }
                e.vm.add_program(TOKEN, &good).unwrap();
            } else {
                *worked.entry(name).or_default() += 1
            }
            e.ok(&calls);
            e.vm.add_program(TOKEN, &good).unwrap();
        }
        finished(&e, &d, end, payer, &before)
    }
    println!("waited {waited:?}, worked {worked:?}");
    let table = |v: &[(&'static str, u32)]| v.iter().copied().collect::<BTreeMap<_, _>>();
    assert_eq!(waited, table(&[("create", 6), ("accept", 6), ("repay", 2), ("pay USDC", 12)]));
    assert_eq!(worked, table(&[("create", 6), ("accept", 2), ("cancel", 4), ("repay", 2), ("claim", 4), ("pay SOL", 12), ("refund", 12)]))
}

// ---------------------------------------------------------------- the final file

/// Replaces an address in the program file, in one piece or in four instructions that load 8 bytes each.
/// It must be there exactly once.
fn replace(f: &mut [u8], old: K, new: K) {
    let mut found = 0;
    for i in 0..f.len() - 31 {
        if f[i..i + 32] == *old.as_ref() {
            f[i..i + 32].copy_from_slice(new.as_ref());
            found += 4
        }
    }
    for (a, b) in old.as_ref().chunks_exact(8).zip(new.as_ref().chunks_exact(8)) {
        for i in (0..f.len() - 15).step_by(8) {
            if f[i] == 0x18 && f[i + 4..i + 8] == a[..4] && f[i + 12..i + 16] == a[4..] {
                f[i + 4..i + 8].copy_from_slice(&b[..4]);
                f[i + 12..i + 16].copy_from_slice(&b[4..]);
                found += 1
            }
        }
    }
    assert_eq!(found, 4, "the address {old}")
}
/// A rehearsal of the mainnet file: this file with the USDC mint of the mainnet and a treasury that is the vault
/// of a Squads multisig, an address without a key. Whole lives of every shape; the fee arrives in the vault, and
/// the old treasury and coins of the old mint are refused.
#[test]
fn the_mainnet_mint_and_a_vault_as_treasury() {
    let mint = K::from_str_const(match option_env!("LOAN_TREASURY") {
        None => "EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v",
        Some(_) => "4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU", // this file has the mainnet mint already
    });
    let squads = K::from_str_const("SQDS4ep65T869zMMBKyuUq6aD6EgTu8psMjkvj52pCf");
    let vault = K::find_program_address(&[b"multisig", &[9; 32], b"vault", &[0]], &squads).0;
    let mut f = program_file();
    replace(&mut f, MINT, mint);
    replace(&mut f, TREASURY, vault);
    let usdc_of = |k: K| K::find_program_address(&[k.as_ref(), TOKEN.as_ref(), mint.as_ref()], &ATA).0;
    for (side, kind, end) in scenes() {
        let mut e = Env::new();
        e.vm.add_program(PROGRAM, &f).unwrap();
        let x = e.vm.get_account(&MINT).unwrap();
        e.vm.set_account(mint, x).unwrap();
        let d = e.deal(side, kind);
        let (payer, issuer) = (e.people()[2], e.issuer());
        // Every address of the old network becomes the one of the new network.
        let mut map = BTreeMap::from([(MINT, mint), (TREASURY, vault), (at(TREASURY), usdc_of(vault))]);
        map.extend(e.people().into_iter().chain([issuer, d.l()]).map(|k| (at(k), usdc_of(k))));
        let there = |list: &[I]| -> Vec<I> {
            let mut v = list.to_vec();
            v.iter_mut().flat_map(|i| &mut i.accounts).for_each(|m| m.pubkey = map.get(&m.pubkey).copied().unwrap_or(m.pubkey));
            v
        };
        e.ok(&[sol(issuer, vault, 1_000_000)]);
        for k in e.people().into_iter().chain([TREASURY]) {
            let mut calls = there(&[prepare(issuer, k)]);
            if k != TREASURY {
                calls.extend(there(&[ix(TOKEN, vec![w(MINT), w(at(k)), sr(issuer)], u64s(&[7], 1_000_000_000_000))]))
            }
            e.ok(&calls)
        }
        let new_usdc = |e: &Env, k: K| e.vm.get_account(&usdc_of(k)).map_or(0, |a| u64::from_le_bytes(a.data[64..72].try_into().unwrap()));
        let look = |e: &Env| -> Book {
            let one = |k: K| {
                let there = if k == TREASURY { vault } else { k };
                [((k, SOL), e.bal(there, SOL)), ((k, USDC), new_usdc(e, there) as i128)]
            };
            e.people().into_iter().chain([TREASURY]).flat_map(one).collect()
        };
        let before = look(&e);
        e.no(102, &[prepare(issuer, d.l()), d.create()]); // U of the old mint
        for (name, calls) in steps(&d, end, payer) {
            if matches!(name, "repay" | "claim") {
                e.time(NOW + d.t as i64)
            }
            if name == "accept" {
                let mut old = there(&calls);
                old[0].accounts[5] = d.accept().accounts[5].clone();
                e.no(102, &old) // the fee to the old treasury
            }
            e.ok(&there(&calls))
        }
        let want = result(&d, end, payer, e.minimum(LEN));
        for (who, now) in look(&e) {
            assert_eq!(now - before[&who], want.get(&who).copied().unwrap_or(0), "{who:?} {d:?} {end}")
        }
        assert_eq!((e.lamports(d.l()), e.lamports(usdc_of(d.l()))), (e.minimum(LEN), 0))
    }
}
/// The release itself, with the real loader: whoever may change the program gives that right up. Before that it
/// can replace or close the program, and running loans are locked; afterwards the same calls are all refused, for ever and
/// for everybody, and the loan ends as it should.
#[test]
fn a_frozen_program_cannot_be_changed_by_anybody() {
    let data_key = K::find_program_address(&[PROGRAM.as_ref()], &LOADER).0;
    for (side, kind, end) in scenes() {
        let mut e = Env::new();
        let d = e.deal(side, kind);
        let [payer, boss] = [2, 3].map(|i| e.people()[i]);
        // By force: the boss may still change the program, and has uploaded another one.
        let mut x = e.vm.get_account(&data_key).unwrap();
        assert_eq!(x.data[45..], program_file());
        x.data[12] = 1;
        x.data[13..45].copy_from_slice(boss.as_ref());
        x.lamports *= 2;
        e.vm.set_account(data_key, x).unwrap();
        let buffer = K::new_from_array([55; 32]);
        let data = [&[1, 0, 0, 0, 1], boss.as_ref(), &program_file()].concat();
        e.vm.set_account(buffer, Account { lamports: 9_000_000_000, owner: LOADER, data, ..Default::default() }).unwrap();
        e.vm.warp_to_slot(50);
        e.time(NOW);
        let before = holds(&e);
        let list = steps(&d, end, payer);
        run(&mut e, &d, &list[..1]);
        let call = |tag: u8, more: &[u8], accounts: Vec<M>| ix(LOADER, accounts, [&[tag, 0, 0, 0], more].concat());
        let attacks = [
            ("upgrade", call(3, &[], vec![w(data_key), w(PROGRAM), w(buffer), w(boss), ro(RENT), ro(CLOCK), sr(boss)])),
            ("new authority", call(4, &[], vec![w(data_key), sr(boss), ro(payer)])),
            ("new authority, checked", call(7, &[], vec![w(data_key), sr(boss), sr(payer)])),
            ("close", call(5, &[], vec![w(data_key), w(boss), sr(boss), w(PROGRAM)])),
            ("extend", call(6, &10_240u32.to_le_bytes(), vec![w(data_key), w(PROGRAM), ro(SYSTEM), s(boss)])),
        ];
        // The control: these are well-made calls, and they work as long as the program is not frozen.
        let there = e.vm.clone();
        for (name, attack) in &attacks {
            assert_eq!(send(&mut e, &[attack.clone()], &[]).map(|_| ()), Ok(()), "{name}");
            if *name == "close" {
                e.vm.warp_to_slot(60);
                assert!(e.try_(&list[1].1).is_err(), "a closed program still runs")
            }
            e.vm = there.clone()
        }
        e.ok(&[call(4, &[], vec![w(data_key), sr(boss)])]); // the freeze
        let frozen = e.vm.get_account(&data_key).unwrap();
        assert_eq!((&frozen.data[..4], frozen.data[12]), (&[3, 0, 0, 0][..], 0));
        for (name, attack) in &attacks {
            let why = send(&mut e, &[attack.clone()], &[]).unwrap_err();
            assert!(why.contains("Immutable"), "{name}: {why}");
            assert_eq!(e.vm.get_account(&data_key).unwrap(), frozen)
        }
        run(&mut e, &d, &list[1..]);
        finished(&e, &d, end, payer, &before)
    }
}

// ---------------------------------------------------------------- limits of a transaction

/// How many addresses `find_program_address` tries.
fn tries(k: K, seeds: &[&[u8]], program: &K) -> u64 {
    let (found, bump) = K::find_program_address(seeds, program);
    assert_eq!(found, k);
    256 - bump as u64
}
fn ata_tries(k: K) -> u64 {
    tries(at(k), &[k.as_ref(), TOKEN.as_ref(), MINT.as_ref()], &ATA)
}
fn loan_tries(maker: K, id: u64) -> u64 {
    tries(loan(maker, id), &[b"loan", maker.as_ref(), &id.to_le_bytes()], &PROGRAM)
}
/// An attacker searches for wallets and loan numbers whose addresses are as dear to calculate as possible, so
/// that the other side cannot pay for the calls. The cost of a call is a fixed part plus 1,500 units for each
/// try, and even with all 255 tries for each address every call fits into one transaction.
#[test]
fn addresses_made_dear_on_purpose() {
    const LIMIT: u64 = 1_400_000;
    let mut keys: Vec<(u64, Keypair)> = (0..40_000u64)
        .map(|i| {
            let mut seed = [3; 32];
            seed[..8].copy_from_slice(&i.to_le_bytes());
            let k = Keypair::new_from_array(seed);
            (ata_tries(k.pubkey()), k)
        })
        .collect();
    keys.sort_by_key(|x| x.0);
    let dear: Vec<&Keypair> = keys.iter().rev().take(2).map(|x| &x.1).collect();
    let cheap: Vec<&Keypair> = keys.iter().take(2).map(|x| &x.1).collect();
    let id = |m: K, worst: bool| {
        let cost = |i: &u64| loan_tries(m, *i) + ata_tries(loan(m, *i));
        if worst { (0..40_000).max_by_key(cost).unwrap() } else { (0..200).min_by_key(cost).unwrap() }
    };
    let mut fixed: BTreeMap<String, Vec<u64>> = BTreeMap::new();
    for (people, worst) in [(cheap, false), (dear, true)] {
        let [maker, taker] = [people[0].pubkey(), people[1].pubkey()];
        let id = id(maker, worst);
        let (own, u) = (loan_tries(maker, id), ata_tries(loan(maker, id)));
        println!("tries: maker {}, taker {}, L {own}, U {u}", ata_tries(maker), ata_tries(taker));
        assert!(!worst || (ata_tries(maker) > 12 && own + u > 14));
        for (side, kind, end) in scenes() {
            let mut e = Env::new();
            let (issuer, payer) = (e.issuer(), e.people()[2]);
            for k in [maker, taker] {
                e.ok(&[sol(issuer, k, 9_000_000_000), prepare(issuer, k), usdc(issuer, k, 9_000_000_000)])
            }
            let d = Deal { maker, taker, id, ..e.deal(side, kind) };
            for (name, calls) in steps(&d, end, payer) {
                if matches!(name, "repay" | "claim") {
                    e.time(NOW + d.t as i64)
                }
                let mut calls = calls;
                if name == "create" {
                    assert!(send(&mut e, &[calls.remove(0)], &people).is_ok())
                }
                let units = send(&mut e, &calls, &people).unwrap_or_else(|x| panic!("{name}: {x}"));
                // The addresses that this call calculates, from the source code.
                let to = receiver(&d, end, USDC);
                let empty = side == BORROWER && kind == USDC && end == CANCELLED
                    || side == LENDER && kind == SOL && end == CANCELLED
                    || kind == USDC && end == DEFAULTED;
                let (n, most) = match name {
                    "create" => (own + u, 2),
                    "accept" if kind == USDC => (u + ata_tries(d.borrower()) + ata_tries(TREASURY), 3),
                    "accept" | "repay" => (u, 1),
                    "pay USDC" if empty => (u, 1),
                    "pay USDC" => (u + ata_tries(to), 2),
                    _ => (0, 0),
                };
                let rest = units.checked_sub(1500 * n).unwrap_or_else(|| panic!("{name}: {units} for {n} tries"));
                assert!(rest + 1500 * 255 * most < LIMIT, "{name}: {rest}");
                fixed.entry(format!("{name} {side}{kind}{end}")).or_default().push(rest)
            }
        }
    }
    // The fixed part is really fixed: with cheap and with dear addresses it is nearly the same.
    let most = fixed.values().map(|v| v[0].abs_diff(v[1])).max().unwrap();
    println!("the fixed part of a call: at most {}, it differs by at most {most}", fixed.values().flatten().max().unwrap());
    assert_eq!(fixed.len(), 4 * 5 + 8 * 6);
    assert!(most < 1500, "{fixed:?}")
}
/// A transaction limits how much data it may load, or asks for more or less heap. It does everything or nothing,
/// and the same call works afterwards. The number is what an app must at least allow.
#[test]
fn too_little_loaded_data_does_nothing() {
    let limit = |x: u32| ix(BUDGET, vec![], [&[4], &x.to_le_bytes()[..]].concat());
    let heap = |x: u32| ix(BUDGET, vec![], [&[1], &x.to_le_bytes()[..]].concat());
    let mut needs: BTreeMap<&str, u32> = BTreeMap::new();
    for (side, kind, end) in scenes() {
        let mut e = Env::new();
        let d = e.deal(side, kind);
        let payer = e.people()[2];
        let before = holds(&e);
        for (name, calls) in steps(&d, end, payer) {
            if matches!(name, "repay" | "claim") {
                e.time(NOW + d.t as i64)
            }
            let ready = e.vm.clone();
            let (mut low, mut high) = (1, 4_000_000);
            while high - low > 1 {
                let x = (low + high) / 2;
                match e.try_(&[&[limit(x)][..], &calls].concat()) {
                    Ok(()) => high = x,
                    Err(why) => {
                        assert_eq!(why, No::Other("MaxLoadedAccountsDataSizeExceeded".into()), "{name}");
                        low = x
                    }
                }
                e.vm = ready.clone()
            }
            let most = needs.entry(name).or_default();
            *most = high.max(*most);
            for x in [32 * 1024, 256 * 1024] {
                e.ok(&[&[heap(x)][..], &calls].concat());
                e.vm = ready.clone()
            }
            e.ok(&[&[limit(high)][..], &calls].concat())
        }
        finished(&e, &d, end, payer, &before)
    }
    println!("bytes that must be allowed: {needs:?}");
    assert_eq!(needs.len(), 8);
    assert!(needs.values().all(|x| (10_000..2_000_000).contains(x)))
}

// ---------------------------------------------------------------- mistakes with addresses and units

/// Coins sent to the address of an offer that was never made. No stranger can get them. The one maker whose
/// address it is makes an offer of nothing there, cancels it, and has everything back.
#[test]
fn coins_at_an_address_without_an_offer() {
    for (side, kind, _) in scenes() {
        let mut e = Env::new();
        let d = Deal { p: 0, c: 0, r: 0, id: 1 << 40 | 7, ..e.deal(side, kind) };
        let [sender, stranger] = [2, 3].map(|i| e.people()[i]);
        let before = holds(&e);
        e.ok(&[sol(sender, d.l(), 3_000_000_000), prepare(sender, d.l()), usdc(sender, d.l(), 77), sol(sender, at(d.l()), 5_000_000)]);
        let paid = before[&(sender, SOL)] - e.bal(sender, SOL);
        let mut theirs = Deal { maker: stranger, ..d }.create();
        (theirs.accounts[1], theirs.accounts[2]) = (w(d.l()), w(at(d.l())));
        e.no(102, &[theirs]);
        for call in [d.pay(SOL, stranger), d.pay(USDC, stranger), d.refund(), Deal { taker: stranger, ..d }.accept()] {
            e.no(104, &[call])
        }
        e.ok(&[d.create(), d.cancel(), d.pay(USDC, d.maker), d.pay(SOL, d.maker), d.refund()]);
        let mut want = before.clone();
        *want.get_mut(&(sender, SOL)).unwrap() -= paid;
        *want.get_mut(&(sender, USDC)).unwrap() -= 77;
        *want.get_mut(&(d.maker, SOL)).unwrap() += paid - e.minimum(LEN) as i128;
        *want.get_mut(&(d.maker, USDC)).unwrap() += 77;
        assert_eq!(holds(&e), want)
    }
}
/// USDC sent one address too far: somebody takes U for a wallet, and the wallet app opens a USDC account for it.
/// Or somebody opens a second USDC account for L. These coins are lost, so the guide must warn. The loan itself
/// does not notice.
#[test]
fn usdc_sent_one_address_too_far_is_lost() {
    for (side, kind, end) in scenes() {
        let mut e = Env::new();
        let d = e.deal(side, kind);
        let [payer, sender] = [2, 3].map(|i| e.people()[i]);
        let (l, u) = (d.l(), at(d.l()));
        let lost = at(u);
        let nested = |wallet: M| ix(ATA, vec![w(lost), ro(MINT), w(u), ro(u), ro(MINT), wallet, ro(TOKEN)], vec![2]);
        let mut before = holds(&e);
        let list = steps(&d, end, payer);
        run(&mut e, &d, &list[..1]);
        e.ok(&[prepare(sender, u), usdc(sender, u, 1000)]);
        for k in [d.maker, d.taker, payer, sender] {
            assert!(e.try_(&[nested(s(k))]).is_err(), "RecoverNested by a person");
            assert!(e.try_(&[ix(TOKEN, vec![w(lost), w(at(k)), sr(k)], u64s(&[3], 1000))]).is_err())
        }
        assert_eq!(e.try_(&[nested(ro(l))]), Err(No::Other("InstructionError(0, MissingRequiredSignature)".into())));
        let deposit = e.lamports(lost) as i128;
        run(&mut e, &d, &list[1..]);
        *before.get_mut(&(sender, SOL)).unwrap() -= deposit;
        *before.get_mut(&(sender, USDC)).unwrap() -= 1000;
        finished(&e, &d, end, payer, &before);
        assert_eq!(e.usdc(u), 1000, "still there, and nobody can take it")
    }
}
/// An app writes the duration in milliseconds instead of seconds. 30 days become 82 years and still fit into the
/// field. For all that time only a full repayment can end the loan, so the lender's money may be gone for life.
#[test]
fn thirty_days_in_milliseconds() {
    const YEAR: i64 = 31_557_600;
    let t: u32 = 30 * 24 * 3600 * 1000;
    for (side, kind) in [(0, 0), (0, 1), (1, 0), (1, 1)] {
        for end in [REPAID, DEFAULTED] {
            let mut e = Env::new();
            let d = Deal { t, ..e.deal(side, kind) };
            let payer = e.people()[2];
            let before = holds(&e);
            e.open(&d);
            e.ok(&[d.accept()]);
            for years in [1, 10, 82] {
                e.time(NOW + years * YEAR);
                e.no(107, &[d.claim()]);
                e.no(105, &[d.pay(SOL, d.lender())]);
                e.no(105, &[d.pay(USDC, d.lender())]);
                e.no(105, &[d.refund()])
            }
            e.time(NOW + t as i64 - 1);
            e.no(107, &[d.claim()]);
            if end == DEFAULTED {
                e.time(NOW + t as i64)
            }
            let list = steps(&d, end, payer);
            let calls: Vec<I> = list[2..].iter().flat_map(|x| x.1.clone()).collect();
            e.ok(&calls);
            finished(&e, &d, end, payer, &before)
        }
    }
}
