//! Deterministic stateful fuzz campaign. Replay with SOLO_FUZZ_SEED and SOLO_FUZZ_CASES.
use solana_signer::Signer;
use solo_vault_tests::*;
fn next(s: &mut u64) -> u64 {
    *s ^= *s << 13;
    *s ^= *s >> 7;
    *s ^= *s << 17;
    *s
}
#[test]
fn randomized_sequences() {
    let seed = std::env::var("SOLO_FUZZ_SEED")
        .ok()
        .map(|x| x.parse().unwrap())
        .unwrap_or(20261220u64);
    let cases = std::env::var("SOLO_FUZZ_CASES")
        .ok()
        .map(|x| x.parse().unwrap())
        .unwrap_or(32usize);
    campaign(seed, cases);
}
fn campaign(seed: u64, cases: usize) {
    assert!(seed != 0 && cases > 0);
    for case in 0..cases {
        let mut rng = seed.wrapping_add(case as u64);
        if rng == 0 {
            rng = 1;
        }
        let backup = next(&mut rng) & 1 == 1;
        let mut h = Harness::default();
        h.deposit(h.reserve + 1000);
        let mut initialized = false;
        let mut immutable = None;
        for step in 0..100 {
            let n = next(&mut rng);
            let op = n % 8;
            let amount = match (n >> 8) % 10 {
                0 => 0,
                1 => u64::MAX,
                _ => (n >> 16) % 300,
            };
            let before = h.account(h.vault);
            let recipient = h.account(h.recipient);
            let donor = h.account(h.stranger.pubkey());
            let primary = h.account(h.primary.pubkey());
            let backup_account = h.account(h.backup.pubkey());
            let expected;
            let result;
            if op == 0 {
                let amount = amount % 300;
                expected = true;
                result = h.send(
                    solana_system_interface::instruction::transfer(
                        &h.stranger.pubkey(),
                        &h.vault,
                        amount,
                    ),
                    &[2],
                );
            } else if op <= 2 {
                let id = if op == 1 { 0 } else { 1 };
                expected = !initialized && id == 0;
                result = h.send(h.create_ix(id, backup), if backup { &[0, 1] } else { &[0] });
                if expected {
                    initialized = true;
                }
            } else {
                let key = if op == 3 {
                    0
                } else if op == 4 {
                    1
                } else {
                    2
                };
                let mut ix = h.withdraw_ix(amount, key);
                if op == 6 {
                    ix.data.push(0);
                }
                if op == 7 {
                    ix.accounts[1].pubkey = h.stranger.pubkey();
                }
                expected = initialized
                    && op < 6
                    && (key == 0 || (key == 1 && backup))
                    && amount > 0
                    && amount <= before.lamports - h.reserve;
                result = h.send(ix, &[key]);
            }
            assert_eq!(
                result.is_ok(),
                expected,
                "seed={seed} case={case} step={step} op={op}: {result:?}"
            );
            let after = h.account(h.vault);
            let r_after = h.account(h.recipient);
            let d_after = h.account(h.stranger.pubkey());
            assert_eq!(
                before.lamports as u128 + recipient.lamports as u128 + donor.lamports as u128,
                after.lamports as u128 + r_after.lamports as u128 + d_after.lamports as u128,
                "seed={seed} case={case} step={step}"
            );
            assert_eq!(primary, h.account(h.primary.pubkey()));
            assert_eq!(backup_account, h.account(h.backup.pubkey()));
            if !expected {
                assert_eq!(before, after);
                assert_eq!(recipient, r_after);
                assert_eq!(donor, d_after);
            }
            if expected {
                // Independent exact-effect oracle: conservation alone permits wrong amounts.
                let expected_balances = match op {
                    0 => {
                        let deposited = amount % 300;
                        assert_eq!(recipient, r_after);
                        assert_eq!(before.data, after.data);
                        (
                            before.lamports.checked_add(deposited).unwrap(),
                            recipient.lamports,
                            donor.lamports.checked_sub(deposited).unwrap(),
                        )
                    }
                    1 | 2 => {
                        assert_eq!(recipient, r_after);
                        assert_eq!(donor, d_after);
                        (before.lamports, recipient.lamports, donor.lamports)
                    }
                    _ => {
                        assert_eq!(donor, d_after);
                        (
                            before.lamports.checked_sub(amount).unwrap(),
                            recipient.lamports.checked_add(amount).unwrap(),
                            donor.lamports,
                        )
                    }
                };
                assert_eq!(
                    (after.lamports, r_after.lamports, d_after.lamports),
                    expected_balances,
                    "exact balance effects: seed={seed} case={case} step={step} op={op} amount={amount}"
                );
            }
            if initialized {
                assert!(after.lamports >= h.reserve && after.lamports > 0);
                if let Some(ref bytes) = immutable {
                    assert_eq!(&after.data, bytes);
                } else {
                    immutable = Some(after.data.clone());
                }
            }
        }
    }
}

proptest::proptest! {
    #![proptest_config(proptest::test_runner::Config::with_cases(16))]
    #[test]
    fn generated_sequence_seeds(seed in 1u64..u64::MAX) { campaign(seed,1); }
}
