// Audit rerun of committed sequence oracle against an explicitly selected Token ELF.
use proptest::prelude::*;
use solo_spl_vault_tests::*;
fn campaign(seed: u64, steps: usize) {
    let mut h = Harness::default();
    let path = std::env::var("AUDIT_CLASSIC_TOKEN_SO").expect("set AUDIT_CLASSIC_TOKEN_SO");
    h.svm
        .add_program(solo_spl_vault::TOKEN, &std::fs::read(path).unwrap())
        .unwrap();
    let mut rng = seed;
    let mut initialized = false;
    let mut v = 0u64;
    let mut r = 0u64;
    let mut d = 1_000_000u64;
    let mut bytes = None;
    for _ in 0..steps {
        rng = rng
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        let op = (rng >> 32) % 5;
        let amount = (rng >> 40) % 300;
        let before = [
            h.account(h.vault),
            h.account(h.custody),
            h.account(h.recipient),
            h.account(h.donor),
        ];
        if op == 0 {
            let result = h.send(h.create_ix(0, true), &[0, 1]);
            if initialized {
                assert!(result.is_err());
                assert_eq!(
                    before,
                    [
                        h.account(h.vault),
                        h.account(h.custody),
                        h.account(h.recipient),
                        h.account(h.donor)
                    ]
                );
            } else {
                result.unwrap();
                initialized = true;
                bytes = Some(h.account(h.vault).data);
            }
        } else if op == 1 && amount <= d {
            h.deposit(amount);
            v += amount;
            d -= amount;
        } else {
            let key = if op == 4 { 2 } else { (op % 2) as u8 };
            let result = h.send(h.withdraw_ix(amount, key), &[key]);
            if initialized && key < 2 && amount > 0 && amount <= v {
                result.unwrap();
                v -= amount;
                r += amount;
            } else {
                assert!(result.is_err());
                assert_eq!(
                    before,
                    [
                        h.account(h.vault),
                        h.account(h.custody),
                        h.account(h.recipient),
                        h.account(h.donor)
                    ]
                );
            }
        }
        assert_eq!(
            (
                h.balance(h.custody),
                h.balance(h.recipient),
                h.balance(h.donor)
            ),
            (v, r, d)
        );
        assert_eq!(v + r + d, 1_000_000);
        if let Some(ref bytes) = bytes {
            assert_eq!(&h.account(h.vault).data, bytes);
        }
    }
}
#[test]
fn deterministic_campaign() {
    for seed in [0, 1, 42, 0xdeadbeef, u64::MAX] {
        campaign(seed, 200);
    }
}
proptest! { #![proptest_config(ProptestConfig { cases: 16, ..ProptestConfig::default() })] #[test] fn seeded_sequences(seed in any::<u64>()){campaign(seed,50);} }
