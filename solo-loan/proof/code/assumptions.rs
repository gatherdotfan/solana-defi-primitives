//! Is what Solana.lean and History.lean assume about the System, Token and ATA programs true for the real programs? Run it in a COPY of tests
//! (another package name or target folder), as tests/assumptions.rs, once for each Token program in artifacts/token-fixtures:
//!   LOAN_TOKEN=.../p-token-1.0.0.so LOAN_ATA=.../spl_associated_token_account-1.1.1.so LOAN_PROGRAM=.../solo_loan.so cargo test --test assumptions
//! Every random case is predicted by the clause, in both directions, and the accounts after it are compared.
use solo_loan_tests::*;
use solana_account::Account;
use solana_keypair::Keypair;
use solana_signer::Signer;

struct Rng(u64);
impl Rng {
    fn n(&mut self, m: u64) -> u64 {
        self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17;
        (self.0.wrapping_mul(0x9E3779B97F4A7C15) >> 20) % m
    }
}
const WSOL: K = K::from_str_const("So11111111111111111111111111111111111111112");

/// `Token` of Solana.lean, with its coin.
#[derive(Clone, Debug, PartialEq)]
struct T { mint: K, holder: K, amount: u64, frozen: bool, delegate: Option<(K, u64)>, close: Option<K> }
impl T {
    fn closer(&self) -> K { self.close.unwrap_or(self.holder) }
    fn may_take(&self, who: K, x: u64) -> bool {
        match self.delegate { Some((d, rest)) if d == who => x <= rest, _ => self.holder == who }
    }
    fn take(&self, who: K, x: u64) -> T {
        let mut t = self.clone();
        t.amount -= x;
        t.delegate = match self.delegate {
            Some((d, rest)) if d == who => if rest == x { None } else { Some((d, rest - x)) },
            o => o,
        };
        t
    }
    fn bytes(&self) -> Vec<u8> {
        let mut b = vec![0; 165];
        b[..32].copy_from_slice(self.mint.as_ref());
        b[32..64].copy_from_slice(self.holder.as_ref());
        b[64..72].copy_from_slice(&self.amount.to_le_bytes());
        if let Some((d, r)) = self.delegate { b[72] = 1; b[76..108].copy_from_slice(d.as_ref()); b[121..129].copy_from_slice(&r.to_le_bytes()) }
        b[108] = if self.frozen { 2 } else { 1 };
        if self.mint == WSOL { b[109] = 1; b[113..121].copy_from_slice(&RENT.to_le_bytes()) }
        if let Some(c) = self.close { b[129] = 1; b[133..165].copy_from_slice(c.as_ref()) }
        b
    }
    fn read(a: &Account) -> T {
        assert_eq!((a.owner, a.data.len()), (TOKEN, 165));
        let k = |i: usize| K::new_from_array(a.data[i..i + 32].try_into().unwrap());
        let n = |i: usize| u64::from_le_bytes(a.data[i..i + 8].try_into().unwrap());
        T { mint: k(0), holder: k(32), amount: n(64), frozen: a.data[108] == 2, delegate: (a.data[72] == 1).then(|| (k(76), n(121))), close: (a.data[129] == 1).then(|| k(133)) }
    }
}
const RENT: u64 = 3_000_000;
fn put(e: &mut Env, k: K, t: &T) {
    let lamports = RENT + if t.mint == WSOL { t.amount } else { 0 };
    e.vm.set_account(k, Account { lamports, owner: TOKEN, data: t.bytes(), ..Account::default() }).unwrap()
}
fn get(e: &Env, k: K) -> T { T::read(&e.vm.get_account(&k).unwrap()) }
fn random(r: &mut Rng, p: &[K], mint: K) -> T {
    let any = |r: &mut Rng| p[r.n(p.len() as u64) as usize];
    T { mint, holder: any(r), amount: r.n(6), frozen: r.n(8) == 0, delegate: (r.n(2) == 0).then(|| (any(r), 1 + r.n(6))), close: (r.n(3) == 0).then(|| any(r)) }
}

/// Clauses `usdc_in`, `usdc_out`, `Token.mayTake`, `Token.take`, `Ledger.payUsdc`: exact in both directions.
#[test]
fn token_transfer() {
    let mut e = Env::new();
    let p = e.people();
    let other = K::new_from_array([55; 32]);
    let m = e.vm.get_account(&MINT).unwrap();
    e.vm.set_account(other, m).unwrap();
    // a multisig account of the Token program, 1 of 1
    let multi = K::new_from_array([56; 32]);
    let mut d = vec![0; 355]; d[0] = 1; d[1] = 1; d[2] = 1; d[3..35].copy_from_slice(p[0].as_ref());
    e.vm.set_account(multi, Account { lamports: 5_000_000, owner: TOKEN, data: d, ..Account::default() }).unwrap();
    let mut r = Rng(0x1234567);
    let (mut yes, mut no, mut selfs, mut coins, mut ended) = (0, 0, 0, 0, 0);
    for i in 0..40_000u32 {
        let to = at(p[3]);
        let from = if r.n(6) == 0 { to } else { K::new_from_array([57; 32]) };
        let mint = match r.n(12) { 0 => other, 1 => WSOL, _ => MINT };
        let b = random(&mut r, &p[..3], MINT);
        let mut a = random(&mut r, &p[..3], if from == to { MINT } else { mint });
        let s = if r.n(20) == 0 { a.holder = multi; a.delegate = None; multi } else { p[r.n(3) as usize] };
        put(&mut e, to, &b);
        put(&mut e, from, &a);
        let b = if from == to { a.clone() } else { b };
        let x = 1 + r.n(6);
        let sign = s != multi && r.n(15) != 0;
        let call = ix(TOKEN, vec![w(from), w(to), if sign { sr(s) } else { ro(s) }], [&[3], &x.to_le_bytes()[..]].concat());
        let can = a.mint == MINT && !a.frozen && !b.frozen && sign && a.may_take(s, x) && x <= a.amount;
        let got = e.try_(&[call]);
        assert_eq!(got.is_ok(), can, "{i}: {a:?} -> {b:?} by {s} x {x}: {got:?}");
        if can {
            yes += 1;
            if from == to { selfs += 1; assert_eq!(get(&e, to), a, "to itself") } else {
                let after = a.take(s, x);
                if a.delegate.is_some() && after.delegate.is_none() { ended += 1 }
                assert_eq!(get(&e, from), after);
                assert_eq!(get(&e, to), T { amount: b.amount + x, ..b });
            }
        } else { no += 1; if a.mint != MINT { coins += 1 } }
    }
    println!("transfer: {yes} accepted, {no} refused, {selfs} to itself, {coins} other coin or wrapped SOL, {ended} used up a delegate");
    assert!(yes > 2000 && selfs > 100 && coins > 1000 && ended > 100);
}

/// Clause `close`: exact in both directions; a freeze does not matter; all SOL goes to L; U is a plain empty address afterwards.
#[test]
fn token_close() {
    let mut e = Env::new();
    let p = e.people();
    let u = at(p[3]);
    let mut r = Rng(0x7654321);
    let (mut yes, mut no, mut frozen) = (0, 0, 0);
    for i in 0..15_000u32 {
        let mut t = random(&mut r, &p[..3], MINT);
        if r.n(2) == 0 { t.amount = 0 }
        put(&mut e, u, &t);
        let s = p[r.n(3) as usize];
        let sign = r.n(15) != 0;
        let l = if r.n(2) == 0 { s } else { K::new_from_array([58; 32]) };
        let before = e.lamports(l);
        let got = e.try_(&[ix(TOKEN, vec![w(u), w(l), if sign { sr(s) } else { ro(s) }], vec![9])]);
        let can = t.amount == 0 && t.closer() == s && sign;
        assert_eq!(got.is_ok(), can, "{i}: {t:?} by {s}: {got:?}");
        if can {
            yes += 1; if t.frozen { frozen += 1 }
            assert_eq!(e.lamports(l), before + RENT);
            assert!(e.lamports(u) == 0 && e.vm.get_account(&u).is_none_or(|a| a.data.is_empty() && a.owner == SYSTEM));
        } else { no += 1 }
    }
    println!("close: {yes} accepted ({frozen} frozen), {no} refused");
    assert!(yes > 1000 && frozen > 100);
}

/// `Possible.own`: the ATA program makes U for a loan address that does not exist yet, with and without SOL there before; it belongs to L, without delegate or
/// closer. Nobody without L's signature can change that, take from it, or close it. Also not with RecoverNested of the ATA program.
#[test]
fn the_account_of_a_loan() {
    let mut e = Env::new();
    let p = e.people();
    let strangers: Vec<K> = p.clone();
    for id in 0..300u64 {
        let l = loan(p[0], id);
        let u = at(l);
        if id % 3 == 1 { e.ok(&[sol(p[1], u, 1_000_000)]) }
        if id % 3 == 2 { e.ok(&[sol(p[1], u, 9_000_000)]) }
        let mut create = prepare(p[1], l);
        if id % 2 == 0 { create.data = vec![0] }
        e.ok(&[create.clone()]);
        let t = get(&e, u);
        assert_eq!(t, T { mint: MINT, holder: l, amount: 0, frozen: false, delegate: None, close: None });
        assert!(e.lamports(u) >= e.minimum(165));
        // again: the strict one refuses, the idempotent one changes nothing
        assert_eq!(e.try_(&[create]).is_ok(), id % 2 == 1);
        assert_eq!(get(&e, u), t);
        e.ok(&[usdc(p[0], l, 5)]);
        let before = e.vm.get_account(&u).unwrap();
        for s in &strangers[..2] {
            let s = *s;
            let five = 5u64.to_le_bytes();
            let mut tries = vec![
                ix(TOKEN, vec![w(u), w(at(s)), sr(s)], [&[3], &five[..]].concat()),          // Transfer
                ix(TOKEN, vec![w(u), ro(MINT), w(at(s)), sr(s)], [&[12], &five[..], &[6]].concat()), // TransferChecked
                ix(TOKEN, vec![w(u), ro(s), sr(s)], [&[4], &five[..]].concat()),              // Approve
                ix(TOKEN, vec![w(u), sr(s)], [&[6, 2, 1], s.as_ref()].concat()),              // SetAuthority: holder
                ix(TOKEN, vec![w(u), sr(s)], [&[6, 3, 1], s.as_ref()].concat()),              // SetAuthority: closer
                ix(TOKEN, vec![w(u), w(MINT), sr(s)], [&[8], &five[..]].concat()),            // Burn
                ix(TOKEN, vec![w(u), w(s), sr(s)], vec![9]),                                  // Close
                ix(TOKEN, vec![w(u), w(s), sr(s)], vec![38]),                                 // WithdrawExcessLamports (p-token)
                ix(TOKEN, vec![w(u), ro(MINT)], [&[18], s.as_ref()].concat()),                // InitializeAccount3 again
            ];
            // the same with L named as the authority, but not signed
            for i in 0..tries.len() - 1 {
                let mut x = tries[i].clone();
                let n = x.accounts.len() - 1;
                x.accounts[n] = ro(l);
                tries.push(x)
            }
            // RecoverNested: nested = U, wallet = s, "owner" = s's own USDC account
            tries.push(ix(ATA, vec![w(u), ro(MINT), w(at(s)), ro(at(s)), ro(MINT), s_(s), ro(TOKEN)], vec![2]));
            tries.push(ix(ATA, vec![w(u), ro(MINT), w(at(s)), ro(l), ro(MINT), s_(s), ro(TOKEN)], vec![2]));
            for (i, x) in tries.into_iter().enumerate() {
                assert!(e.try_(&[x]).is_err(), "attack {i} passed");
                assert_eq!(e.vm.get_account(&u).unwrap(), before, "attack {i}");
            }
        }
    }
}
fn s_(k: K) -> solana_instruction::AccountMeta { s(k) }

/// Clauses `create_loan` and `sol_in` against the System program, exact in both directions.
#[test]
fn system() {
    let mut e = Env::new();
    let min = e.minimum(LEN);
    let mut r = Rng(0xabcdef);
    let (mut yes, mut no, mut none) = (0, 0, 0);
    for i in 0..8_000u32 {
        let (lk, pk) = (Keypair::new(), Keypair::new());
        let (l, p) = (lk.pubkey(), if r.n(12) == 0 { lk.pubkey() } else { pk.pubkey() });
        let owner = |r: &mut Rng| if r.n(8) == 0 { TOKEN } else { SYSTEM };
        let data = |r: &mut Rng| if r.n(8) == 0 { vec![0; 1 + r.n(200) as usize] } else { vec![] };
        let have = match r.n(5) { 0 => 0, 1 => min, 2 => min + 5, 3 => min - 1, _ => { let z = e.minimum(0); z + r.n(min - z) } };
        let (lo, ld, po, pd) = (owner(&mut r), data(&mut r), owner(&mut r), data(&mut r));
        e.vm.set_account(l, Account { lamports: have, owner: lo, data: ld.clone(), ..Account::default() }).unwrap();
        let x = min.saturating_sub(have);
        let rich = if r.n(5) == 0 { x.saturating_sub(1) } else { x + if r.n(2) == 0 { 0 } else { 10_000_000 } };
        if p != l { e.vm.set_account(p, Account { lamports: rich, owner: po, data: pd.clone(), ..Account::default() }).unwrap() }
        // an account without lamports does not exist: its owner and data are gone
        let wallet = |n: u64, o: K, d: &[u8]| n == 0 || (o == SYSTEM && d.is_empty());
        let l_ok = wallet(have, lo, &ld);
        let p_ok = if p == l { l_ok } else { wallet(rich, po, &pd) };
        let (sl, sp) = (r.n(12) != 0, r.n(12) != 0);
        let meta = |k: K, y: bool| if y { s(k) } else { w(k) };
        let mut acc = vec![meta(l, sl)];
        if x > 0 { acc.push(meta(p, sp || (p == l && sl))) }
        let sl = sl || (p == l && x > 0 && sp);
        let d = [&[13, 0, 0, 0], &x.to_le_bytes()[..], &(LEN as u64).to_le_bytes(), PROGRAM.as_ref()].concat();
        let got = e.try_with(&[ix(SYSTEM, acc, d)], &[&lk, &pk]);
        let can = l_ok && sl && (x == 0 || (p_ok && sp && x <= rich && p != l));
        assert_eq!(got.is_ok(), can, "{i}: have {have} {lo} {} payer {rich} {po} {}: {got:?}", ld.len(), pd.len());
        if can {
            yes += 1; if x == 0 { none += 1 }
            let a = e.vm.get_account(&l).unwrap();
            assert_eq!((a.lamports, a.owner, a.data), (have + x, PROGRAM, vec![0; LEN]));
            if x > 0 { assert_eq!(e.lamports(p), rich - x) } else { assert_eq!(e.lamports(p), if p == l { have } else { rich }) }
        } else { no += 1 }
    }
    println!("create: {yes} accepted ({none} without payer), {no} refused");
    assert!(yes > 1000 && no > 1000 && none > 300);
    let (mut yes, mut no) = (0, 0);
    for i in 0..6_000u32 {
        let (fk, l) = (Keypair::new(), K::new_unique());
        let f = fk.pubkey();
        let to = if r.n(8) == 0 { f } else { l };
        e.vm.set_account(l, Account { lamports: 5_000_000, owner: PROGRAM, data: vec![7; LEN], ..Account::default() }).unwrap();
        let (o, d) = (if r.n(6) == 0 { PROGRAM } else { SYSTEM }, if r.n(6) == 0 { vec![0; 80] } else { vec![] });
        let have = 20_000_000;
        e.vm.set_account(f, Account { lamports: have, owner: o, data: d.clone(), ..Account::default() }).unwrap();
        let x = match r.n(4) { 0 => have, 1 => have + 1, _ => 1 + r.n(10_000_000) };
        let sign = r.n(10) != 0;
        let got = e.try_with(&[ix(SYSTEM, vec![if sign { s(f) } else { w(f) }, w(to)], [&[2, 0, 0, 0], &x.to_le_bytes()[..]].concat())], &[&fk]);
        let can = o == SYSTEM && d.is_empty() && sign && x <= have;
        assert_eq!(got.is_ok(), can, "{i}: {o} {} {x} {sign}: {got:?}", d.len());
        if can { yes += 1; assert_eq!((e.lamports(f), e.lamports(l)), if to == f { (have, 5_000_000) } else { (have - x, 5_000_000 + x) }) } else { no += 1 }
    }
    println!("transfer of SOL: {yes} accepted, {no} refused");
    assert!(yes > 1000 && no > 1000);
}

/// `Others.data`: an account of the loan program WITHOUT lamports lives only until the end of its transaction. One with lamports stays.
#[test]
fn an_account_without_lamports_disappears() {
    let mut e = Env::new();
    let k = Keypair::new();
    let payer = e.issuer();
    let min = e.minimum(LEN);
    let make = |x: u64| ix(SYSTEM, vec![s(payer), s(k.pubkey())], [&[0, 0, 0, 0], &x.to_le_bytes()[..], &(LEN as u64).to_le_bytes(), PROGRAM.as_ref()].concat());
    assert!(e.try_with(&[make(0), make(0)], &[&k]).is_err(), "within one transaction it is there: created twice is refused");
    e.try_with(&[make(0)], &[&k]).unwrap();
    e.try_with(&[make(0)], &[&k]).expect("it was gone, so it can be created again");
    e.try_with(&[make(min)], &[&k]).unwrap();
    assert!(e.try_with(&[make(min)], &[&k]).is_err());
    assert_eq!(e.vm.get_account(&k.pubkey()).unwrap().data, vec![0; LEN]);
}
