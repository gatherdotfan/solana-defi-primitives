use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address as K;
use solana_clock::Clock;
use solana_instruction::Instruction as I;
use solana_keypair::Keypair;
use solana_signer::Signer;
use solana_transaction::Transaction;
use solo_loan::*;
use solo_loan_tests::*;
use std::fs::read;
struct Env {
    vm: LiteSVM,
    keys: [Keypair; 5],
    d: Deal,
}
impl Env {
    fn new(pt: bool, ct: bool) -> Self {
        let mut vm = LiteSVM::new();
        let token_path = std::env::var("LOAN_TOKEN")
            .unwrap_or_else(|_| "../artifacts/token-fixtures/spl_token-3.5.0.so".into());
        for (k, file) in [
            (PROGRAM, "../program/target/deploy/solo_loan.so"),
            (TOKEN, token_path.as_str()),
            (
                ATA,
                "../artifacts/token-fixtures/spl_associated_token_account-1.1.1.so",
            ),
        ] {
            vm.add_program(k, &read(file).unwrap()).unwrap()
        }
        let keys = std::array::from_fn(|_| Keypair::new());
        let [fee, b, n, f, other] = keys.each_ref().map(Signer::pubkey);
        for k in [fee, b, n, f, other, REV, REC] {
            vm.airdrop(&k, 2_000_000_000).unwrap();
        }
        // Genesis fixture: initialized local six-decimal mint with test authority.
        let mut data = vec![0; 82];
        data[0] = 1;
        data[4..36].copy_from_slice(f.as_ref());
        data[44] = 6;
        data[45] = 1;
        data[46] = 1;
        data[50..].copy_from_slice(f.as_ref());
        vm.set_account(
            MINT,
            Account {
                lamports: 2_000_000,
                owner: TOKEN,
                data,
                ..Account::default()
            },
        )
        .unwrap();
        let d = Deal {
            b,
            n,
            f,
            id: 21,
            pt,
            ct,
            deadline: 200,
            duration: 20,
            allowed: SYSTEM,
        };
        let mut e = Self { vm, keys, d };
        e.time(100);
        if pt || ct {
            for k in [b, n, f, other, REV, REC, d.l(), d.h()] {
                e.send(vec![prepare(f, k)], true)
            }
            for k in [b, n, other] {
                e.send(vec![mint_to(f, k, 100_000_000)], true)
            }
        }
        e
    }
    fn time(&mut self, t: i64) {
        let mut c = self.vm.get_sysvar::<Clock>();
        c.unix_timestamp = t;
        self.vm.set_sysvar(&c)
    }
    fn send(&mut self, ix: Vec<I>, ok: bool) {
        self.vm.expire_blockhash();
        let signers: Vec<_> = self
            .keys
            .iter()
            .filter(|k| {
                k.pubkey() == self.keys[0].pubkey()
                    || ix
                        .iter()
                        .flat_map(|i| &i.accounts)
                        .any(|a| a.is_signer && a.pubkey == k.pubkey())
            })
            .collect();
        let tx = Transaction::new_signed_with_payer(
            &ix,
            Some(&self.keys[0].pubkey()),
            &signers,
            self.vm.latest_blockhash(),
        );
        let snap = || {
            ix.iter()
                .flat_map(|i| &i.accounts)
                .filter(|a| a.is_writable)
                .map(|a| a.pubkey)
                .collect::<Vec<_>>()
        };
        let before: Vec<_> = snap().iter().map(|k| self.vm.get_account(k)).collect();
        let result = self.vm.send_transaction(tx);
        assert_eq!(result.is_ok(), ok, "op {:?} {result:?}", ix[0].data);
        if !ok {
            assert_eq!(
                before,
                snap()
                    .iter()
                    .map(|k| self.vm.get_account(k))
                    .collect::<Vec<_>>()
            )
        }
    }
    fn run(&mut self, op: u8, arg: u8, ok: bool) {
        self.send(vec![self.d.call(op, arg, self.d.b)], ok)
    }
    fn bal(&self, k: K, t: bool) -> u64 {
        if t {
            u64::from_le_bytes(
                self.vm.get_account(&at(k)).unwrap().data[64..72]
                    .try_into()
                    .unwrap(),
            )
        } else {
            self.vm.get_balance(&k).unwrap_or(0)
        }
    }
    fn state(&self) -> Vec<u8> {
        self.vm.get_account(&self.d.l()).unwrap().data
    }
}
#[test]
fn matrix() {
    for pt in [false, true] {
        for ct in [false, true] {
            for end in [1, 2, 4, 5] {
                let mut e = Env::new(pt, ct);
                let d = e.d;
                let collateral = e.bal(d.b, ct);
                e.run(0, 0, true);
                assert_eq!(e.bal(d.b, ct), collateral - C);
                assert_eq!(e.state().len(), LEN);
                assert_eq!(&e.state()[16..48], d.b.as_ref());
                e.run(0, 0, false);
                if end >= 4 {
                    let revenue = e.bal(REV, pt);
                    let n = e.bal(d.n, pt);
                    let b = e.bal(d.b, pt);
                    e.time(199);
                    e.run(3, 0, true);
                    assert_eq!(e.bal(REV, pt), revenue + 100001);
                    assert_eq!(e.bal(d.n, pt), n - P - 100001);
                    assert_eq!(e.bal(d.b, pt), b + P);
                    e.run(3, 0, false);
                    e.run(1, 0, false);
                    e.time(218);
                    e.run(5, 0, false);
                    if end == 5 {
                        e.time(219);
                        e.run(4, 0, false)
                    }
                } else if end == 2 {
                    e.run(2, 0, false);
                    e.time(200);
                    e.run(3, 0, false);
                    e.run(1, 0, false)
                }
                let to = if end == 5 { d.n } else { d.b };
                let before = e.bal(to, ct);
                let lender = e.bal(d.n, pt);
                e.run(end, 0, true);
                assert_eq!(
                    e.bal(to, ct),
                    before + C - if end == 4 && pt == ct { R } else { 0 }
                );
                if end == 4 {
                    assert_eq!(e.bal(d.n, pt), lender + R)
                }
                let v = e.state();
                assert_eq!(v.len(), END);
                assert_eq!(v[9], if end <= 2 { end + 1 } else { end });
                assert_eq!(&v[96..128], d.f.as_ref());
                e.run(end, 0, false);
                e.run(0, 0, false);
                let f = e.bal(d.f, false);
                e.run(7, 0, true);
                assert_eq!(
                    e.bal(d.f, false) - f,
                    u64::from_le_bytes(v[128..136].try_into().unwrap())
                );
                e.run(7, 0, false);
                if ct {
                    e.run(8, 1, true);
                    e.run(8, 1, false)
                }
            }
        }
    }
}
#[test]
fn fallback_and_freeze() {
    for ct in [true, false] {
        let mut e = Env::new(true, ct);
        let d = e.d;
        let other = e.keys[4].pubkey();
        e.run(0, 0, true);
        e.run(3, 0, true);
        e.run(4, 1, false);
        let freeze = |tag| ix(TOKEN, vec![w(at(d.n)), ro(MINT), s(d.f)], vec![tag]);
        e.send(vec![freeze(10)], true);
        e.run(4, 0, false);
        e.run(4, 1, false);
        e.send(vec![freeze(11)], true);
        e.send(vec![change(d.n, d.n, other)], true);
        e.run(4, 0, false);
        e.send(vec![freeze(10)], true);
        e.run(4, 1, false);
        e.send(vec![freeze(11)], true);
        e.send(vec![mint_to(d.f, d.h(), 33)], true);
        let b = e.bal(d.b, ct);
        e.send(vec![d.call(4, 1, other)], true);
        assert_eq!(e.bal(d.b, ct), b + C);
        assert_eq!(e.bal(other, true), 100_000_000 - R);
        assert_eq!(e.bal(d.h(), true), R + 33);
        e.run(9, 0, false);
        e.run(8, 2, false);
        e.run(6, 2, true);
        assert_eq!(e.bal(REC, true), 33);
        e.run(6, 2, false);
        e.run(7, 0, true);
        e.time(999);
        e.run(5, 0, false);
        e.send(vec![change(d.n, other, d.n)], true);
        let before = e.bal(d.n, true);
        e.run(9, 0, true);
        assert_eq!(e.bal(d.n, true), before + R);
        e.run(9, 0, false);
        e.run(8, 2, true);
        e.send(vec![prepare(other, d.h())], true);
        let rent = e.bal(at(d.h()), false);
        let f = e.bal(d.f, false);
        e.send(
            vec![solana_system_interface::instruction::transfer(
                &other,
                &at(d.h()),
                2_000_000,
            )],
            true,
        );
        e.run(8, 2, true);
        assert_eq!(e.bal(d.f, false), f + rent);
        let rec = e.bal(REC, false);
        e.run(6, 0, true);
        assert_eq!(e.bal(REC, false), rec + 2_000_000);
    }
}
#[test]
fn adverse() {
    let mut e = Env::new(true, true);
    e.d.allowed = e.d.n;
    let d = e.d;
    let k = e.keys[4].pubkey();
    for i in 0..8 {
        let mut x = d.call(0, 0, d.b);
        x.accounts[i].pubkey = k;
        if i != 2 {
            e.send(vec![x], false)
        }
    }
    let mut malformed = d.call(0, 0, d.b);
    malformed.data.push(1);
    e.send(vec![malformed], false);
    let mut no = d.call(0, 0, d.b);
    no.accounts[2].is_signer = false;
    e.send(vec![no], false);
    let mut dup = d.call(0, 0, d.b);
    dup.accounts[5] = dup.accounts[4].clone();
    e.send(vec![dup], false);
    e.run(0, 0, true);
    let mut bad = d.call(1, 0, d.b);
    bad.accounts[1].is_signer = false;
    e.send(vec![bad], false);
    e.send(vec![mint_to(d.f, d.l(), 123)], true);
    e.run(6, 1, true);
    assert_eq!(e.bal(REC, true), 123);
    assert_eq!(e.bal(d.l(), true), C);
    e.run(8, 1, false);
    for i in [1, 2, 3, 4, 5, 6, 7, 8, 9] {
        let mut x = d.call(3, 0, d.b);
        x.accounts[i].pubkey = k;
        e.send(vec![x], false)
    }
    let mut wrong = d;
    wrong.n = k;
    e.send(vec![wrong.call(3, 0, k)], false);
    let mut stale = d.call(3, 0, k);
    stale.data[11] ^= 1;
    e.send(vec![stale], false);
    let mut no = d.call(3, 0, k);
    no.accounts[1].is_signer = false;
    e.send(vec![no], false);
    e.send(vec![d.call(3, 0, k), d.call(1, 0, k)], false);
    assert_eq!(e.state()[9], 0);
    e.run(3, 0, true);
    e.run(4, 1, false);
    e.send(vec![d.call(4, 0, d.n)], false);
    let mut no = d.call(4, 0, k);
    no.accounts[1].is_signer = false;
    e.send(vec![no], false);
    e.send(vec![d.call(4, 0, k), d.call(4, 0, k)], false);
    assert_eq!(e.state()[9], 1);
    e.send(vec![d.call(4, 0, k)], true);
    let mut wrong = d.call(7, 0, k);
    wrong.accounts[1] = w(k);
    e.send(vec![wrong], false);
    e.run(6, 0, false);
    e.run(7, 0, true);
}
#[test]
fn limits_and_prefunding() {
    let mut e = Env::new(false, false);
    e.d.f = e.d.b;
    let d = e.d;
    for (i, x) in [
        (11, 0u64),
        (19, 0),
        (27, 0),
        (35, 100),
        (43, 0),
        (11, u64::MAX),
    ] {
        let mut ix = d.call(0, 0, d.b);
        ix.data[i..i + 8].copy_from_slice(&x.to_le_bytes());
        e.send(vec![ix], false)
    }
    e.send(
        vec![solana_system_interface::instruction::transfer(
            &d.b,
            &d.l(),
            10_000_000,
        )],
        true,
    );
    e.run(0, 0, true);
    e.run(6, 0, true);
    assert_eq!(
        e.bal(d.l(), false),
        C + e.vm.minimum_balance_for_rent_exemption(LEN)
    );
    e.run(1, 0, true);
    e.run(7, 0, false);
    e.run(6, 0, true);
    e.d.id += 1;
    e.d.duration = i64::MAX;
    e.run(0, 0, true);
    e.run(3, 0, false);
    e.run(1, 0, true)
}
#[test]
fn nested() {
    for spl in [false, true] {
        let mut e = Env::new(spl, spl);
        let caller = K::new_from_array([88; 32]);
        e.vm.add_program(
            caller,
            &read("cpi-caller/target/deploy/solo_loan_cpi_caller.so").unwrap(),
        )
        .unwrap();
        let pda = K::find_program_address(&[b"authority", &[0]], &caller).0;
        e.vm.airdrop(&pda, 1_000_000_000).unwrap();
        if spl {
            e.send(vec![prepare(e.d.f, pda), mint_to(e.d.f, pda, R)], true)
        }
        e.run(0, 0, true);
        e.run(3, 0, true);
        let d = e.d;
        let forward = |mode| {
            let mut x = d.call(4, 0, pda);
            x.program_id = caller;
            x.accounts.push(ro(PROGRAM));
            x.accounts[1].is_signer = false;
            if mode == 9 {
                x.accounts[0].is_writable = false
            }
            x.data.insert(0, mode);
            x
        };
        for mode in [0, 4, 9] {
            e.send(vec![forward(mode)], false)
        }
        let n = e.bal(d.n, spl);
        e.send(vec![forward(1)], true);
        assert_eq!(e.bal(d.n, spl), n + R)
    }
}
#[test]
fn mock_squads() {
    let mut e = Env::new(false, false);
    e.vm.add_program(
        SQUADS,
        &read("cpi-caller/target/deploy/solo_loan_cpi_caller.so").unwrap(),
    )
    .unwrap();
    let create = e.d.f;
    let (q, bump) = K::find_program_address(&[b"multisig", b"multisig", create.as_ref()], &SQUADS);
    let custody = K::find_program_address(&[b"multisig", q.as_ref(), b"vault", &[0]], &SQUADS).0;
    let mut data = vec![0; 133];
    data[..8].copy_from_slice(&0xec4fa144ba7974e0u64.to_le_bytes());
    data[8..40].copy_from_slice(create.as_ref());
    data[72] = 1;
    data[95] = bump;
    data[96] = 1;
    data[100..132].copy_from_slice(create.as_ref());
    data[132] = 7;
    e.vm.set_account(
        q,
        Account {
            owner: SQUADS,
            data,
            lamports: 10_000_000,
            ..Account::default()
        },
    )
    .unwrap();
    e.vm.airdrop(&custody, 1_000_000_000).unwrap();
    let forward = |mut x: I, index: u8| {
        x.program_id = SQUADS;
        x.data[83] = 1;
        x.data[84] = index;
        x.data.insert(0, 16);
        x.accounts[1].is_signer = false;
        x.accounts.extend([ro(q), ro(PROGRAM)]);
        x
    };
    let orig = e.d.b;
    e.d.b = custody;
    let x = e.d.call(0, 0, orig);
    e.send(vec![forward(x.clone(), 1)], false);
    e.send(vec![forward(x, 0)], true);
    e.time(201);
    e.run(2, 0, true);
    e.time(100);
    e.d.b = orig;
    e.d.n = custody;
    e.run(0, 0, true);
    e.send(vec![forward(e.d.call(3, 0, orig), 0)], true);
    e.run(4, 0, true)
}
#[test]
fn sequence_oracle() {
    let mut seed = 20261220u64;
    let mut rand = || {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        seed >> 32
    };
    let mut covered = [0; 6];
    for seq in 0..64 {
        let mut e = Env::new(seq & 1 != 0, seq & 2 != 0);
        let d = e.d;
        let other = e.keys[4].pubkey();
        let mut phase = 0;
        let mut now = if seq % 5 == 0 { 199 } else { 100 };
        let mut maturity = 0;
        e.run(0, 0, true);
        let snapshot = |e: &Env| {
            [
                e.bal(d.b, false),
                e.bal(d.b, d.pt),
                e.bal(d.n, false),
                e.bal(d.n, d.pt),
                e.bal(REV, d.pt),
                e.bal(REC, d.pt),
                e.bal(other, d.pt),
            ]
        };
        let initial = e.state();
        for _ in 0..24 {
            now += (rand() % 13) as i64;
            e.time(now);
            let op = (rand() % 6) as u8;
            let corrupt = rand() % 4 == 0;
            let mut ix = d.call(op, 0, other);
            if corrupt {
                if matches!(op, 0 | 1 | 3 | 4) {
                    ix.accounts[1].is_signer = false
                } else {
                    ix.accounts[1] = w(other)
                }
            }
            let ok = !corrupt
                && match op {
                    1 | 3 => phase == 0 && now < 200,
                    2 => phase == 0 && now >= 200,
                    4 => phase == 1 && now < maturity,
                    5 => phase == 1 && now >= maturity,
                    _ => false,
                };
            let before = snapshot(&e);
            let money =
                |e: &Env, t: bool| [d.b, d.n, d.f, other, REV, REC, d.l()].map(|k| e.bal(k, t));
            let mut sol = money(&e, false);
            let mut usdc = if d.pt || d.ct {
                money(&e, true)
            } else {
                [0; 7]
            };
            e.send(vec![ix], ok);
            if ok {
                covered[op as usize] += 1;
                let principal = if d.pt { &mut usdc } else { &mut sol };
                match op {
                    3 => {
                        principal[1] -= P + 100001;
                        principal[0] += P;
                        principal[4] += 100001;
                        maturity = now + 20;
                        phase = 1
                    }
                    _ => {
                        if op == 4 {
                            principal[3] -= R;
                            principal[1] += R
                        }
                        let collateral = if d.ct { &mut usdc } else { &mut sol };
                        collateral[6] -= C;
                        collateral[if op == 5 { 1 } else { 0 }] += C;
                        phase = if op <= 2 { op + 1 } else { op };
                    }
                }
            } else {
                assert_eq!(before, snapshot(&e))
            }
            assert_eq!(money(&e, false), sol);
            if d.pt || d.ct {
                assert_eq!(money(&e, true), usdc)
            }
            let state = e.state();
            assert_eq!(state[9], phase);
            for range in [10..48, 80..88] {
                assert_eq!(state[range.clone()], initial[range])
            }
            if phase < 2 {
                for range in [88..128, 144..224] {
                    assert_eq!(state[range.clone()], initial[range])
                }
            }
        }
    }
    assert!(covered[1..].iter().all(|n| *n > 0), "{covered:?}")
}

// Defensive injections only. No ordinary transaction can write these bytes.
#[test]
fn malformed_state() {
    let mut e = Env::new(false, false);
    let l = e.d.l();
    e.run(0, 0, true);
    let good = e.vm.get_account(&l).unwrap();
    for i in [0, 8, 9, 10, 11, 12, 16, 48, 80, 128, 136, 152] {
        let mut bad = good.clone();
        bad.data[i] ^= 255;
        e.vm.set_account(l, bad).unwrap();
        e.run(3, 0, false)
    }
    let mut bad = good.clone();
    bad.data[192..224].fill(0);
    e.vm.set_account(l, bad).unwrap();
    e.run(3, 0, false);
    e.vm.set_account(l, good).unwrap();
    e.run(1, 0, true);
    let mut bad = e.vm.get_account(&l).unwrap();
    bad.data[96..128].copy_from_slice(l.as_ref());
    e.vm.set_account(l, bad).unwrap();
    e.send(
        vec![solana_system_interface::instruction::transfer(
            &e.d.b, &l, 1_000_000,
        )],
        true,
    );
    e.run(6, 0, false)
}
#[test]
fn live_destination_changes_and_retries() {
    let mut e = Env::new(true, true);
    let d = e.d;
    let other = e.keys[4].pubkey();
    e.run(0, 0, true);
    e.send(vec![change(d.b, d.b, other)], true);
    e.run(3, 0, false);
    e.run(1, 0, false);
    e.send(vec![change(d.b, other, d.b)], true);
    e.run(3, 0, true);
    e.send(vec![change(d.b, d.b, other)], true);
    e.send(vec![d.call(4, 0, other)], false);
    e.send(vec![change(d.b, other, d.b)], true);
    let mut bad = d.call(4, 0, other);
    bad.accounts[7].is_writable = false;
    e.send(vec![bad], false);
    e.send(vec![d.call(4, 0, other)], true);
}
#[test]
fn serialization_and_aliases() {
    let mut e = Env::new(false, false);
    let d = e.d;
    let mut denied = d;
    denied.allowed = d.b;
    e.send(vec![denied.call(0, 0, d.b)], false);
    e.run(0, 0, true);
    let mut v = vec![0; LEN];
    v[..8].copy_from_slice(b"SOLOLOAN");
    v[8] = loan(&PROGRAM, &d.b, d.id).unwrap().1;
    v[16..48].copy_from_slice(d.b.as_ref());
    v[192..].copy_from_slice(d.f.as_ref());
    for (i, x) in [
        (80, d.id),
        (88, P),
        (96, C),
        (104, R),
        (112, 200),
        (120, 20),
        (144, e.vm.minimum_balance_for_rent_exemption(LEN)),
    ] {
        v[i..i + 8].copy_from_slice(&x.to_le_bytes())
    }
    assert_eq!(e.state(), v);
    denied = d;
    denied.n = d.b;
    e.send(vec![denied.call(3, 0, d.b)], false);
    let mut x = d.call(3, 0, d.b);
    x.accounts[3] = w(REC);
    e.send(vec![x], false);
    e.run(3, 0, true);
    e.run(4, 0, true);
    let mut t = vec![0; END];
    t[..8].copy_from_slice(b"SOLOEND1");
    t[8..88].copy_from_slice(&v[8..88]);
    t[9] = 4;
    t[48..80].copy_from_slice(d.n.as_ref());
    t[88] = 100;
    t[96..128].copy_from_slice(d.f.as_ref());
    t[128..136].copy_from_slice(
        &(e.vm.minimum_balance_for_rent_exemption(LEN)
            - e.vm.minimum_balance_for_rent_exemption(END))
        .to_le_bytes(),
    );
    assert_eq!(e.state(), t)
}

#[test]
fn separate_refund_and_sweep() {
    let mut e = Env::new(false, false);
    let d = e.d;
    e.run(0, 0, true);
    e.run(1, 0, true);
    let saved = e.state();
    let owed = u64::from_le_bytes(saved[128..136].try_into().unwrap());
    assert!(owed > 0);
    e.send(
        vec![solana_system_interface::instruction::transfer(
            &d.b,
            &d.l(),
            2_000_000,
        )],
        true,
    );
    let mut x = d.call(6, 0, d.b);
    x.accounts[1] = w(REV);
    e.send(vec![x], false);
    let old = e.bal(REC, false);
    e.run(6, 0, true);
    assert_eq!(e.bal(REC, false), old + 2_000_000);
    assert_eq!(e.state(), saved);
    let old = e.bal(d.f, false);
    e.run(7, 0, true);
    assert_eq!(e.bal(d.f, false), old + owed);
    e.run(7, 0, false);
}

#[test]
fn one_second_and_replacement() {
    let mut e = Env::new(true, false);
    e.d.duration = 1;
    let stale = e.d.call(3, 0, e.d.n);
    e.run(0, 0, true);
    e.run(1, 0, true);
    e.d.id += 1;
    e.run(0, 0, true);
    e.send(vec![stale], false);
    e.run(3, 0, true);
    e.run(5, 0, false);
    e.time(101);
    e.run(4, 0, false);
    e.run(5, 0, true);
}

#[test]
fn malformed_wire_runtime() {
    let mut e = Env::new(false, false);
    for op in 0..=9 {
        let mut x = e.d.call(op, if op == 8 { 1 } else { 0 }, e.d.b);
        let mut short = x.clone();
        short.data.pop();
        e.send(vec![short], false);
        x.data.push(1);
        e.send(vec![x], false)
    }
    let mut x = e.d.call(0, 0, e.d.b);
    x.accounts.push(ro(TOKEN));
    e.send(vec![x.clone()], false);
    x.accounts.truncate(3);
    e.send(vec![x], false)
}

#[path = "support/differential.rs"]
mod reference;
#[test]
fn differential() {
    reference::campaign()
}
