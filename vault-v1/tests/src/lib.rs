//! Executes the exact on-disk Vault ELF. Squads state below is a synthetic,
//! authenticated-schema fixture installed by the test harness; these tests do
//! not execute Squads or certify its external policy, history, or deployment.
//! No test silently skips when the ELF is absent.

#[cfg(test)]
mod tests {
    mod fuzz;
    use litesvm::{types::TransactionResult, LiteSVM};
    use solana_account::Account;
    use solana_address::{address, Address};
    use solana_instruction::{account_meta::AccountMeta, Instruction};
    use solana_keypair::Keypair;
    use solana_message::Message;
    use solana_signer::Signer;
    use solana_transaction::Transaction;

    const SYSTEM: Address = address!("11111111111111111111111111111111");
    const SQUADS: Address = address!("SQDS4ep65T869zMMBKyuUq6aD6EgTu8psMjkvj52pCf");
    const INSTRUCTIONS: Address = address!("Sysvar1nstructions1111111111111111111111111");
    const STATE_SIZE: usize = 144;
    const MAGIC: u64 = 0x003156544c554156;
    const CAPITAL: u64 = 10_000_000_000;

    struct Fixture {
        svm: LiteSVM,
        payer: Keypair,
        keys: Vec<Keypair>,
        outsider: Keypair,
        program: Address,
        create_key: Address,
        multisig: Address,
        multisig_bump: u8,
        owner: Address,
        vault: Address,
        vault_bump: u8,
        reserve: u64,
    }

    fn system_account(lamports: u64) -> Account {
        Account {
            lamports,
            data: vec![],
            owner: SYSTEM,
            executable: false,
            rent_epoch: u64::MAX,
        }
    }

    impl Fixture {
        fn new() -> Self {
            Self::seeded(0x5641_554c_545f_5631)
        }

        // Deterministic test-only keys make every fuzz seed replayable.
        fn seeded(mut seed: u64) -> Self {
            let mut bytes = || {
                let mut out = [0_u8; 32];
                for chunk in out.chunks_exact_mut(8) {
                    seed = seed.wrapping_add(0x9e37_79b9_7f4a_7c15);
                    let mut word = seed;
                    word = (word ^ (word >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
                    word = (word ^ (word >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
                    chunk.copy_from_slice(&(word ^ (word >> 31)).to_le_bytes());
                }
                out
            };
            let mut svm = LiteSVM::new();
            let payer = Keypair::new_from_array(bytes());
            svm.airdrop(&payer.pubkey(), 100_000_000_000).unwrap();
            let mut keys = (0..3)
                .map(|_| Keypair::new_from_array(bytes()))
                .collect::<Vec<_>>();
            keys.sort_by_key(|key| key.pubkey().to_bytes());
            let outsider = Keypair::new_from_array(bytes());
            for key in keys.iter().chain(std::iter::once(&outsider)) {
                svm.set_account(key.pubkey(), system_account(1_000_000))
                    .unwrap();
            }
            let program = Address::new_from_array(bytes());
            let elf = std::env::var_os("VAULT_V1_ELF")
                .map(std::path::PathBuf::from)
                .unwrap_or_else(|| {
                    std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../build/vault-v1.so")
                });
            svm.add_program_from_file(program, &elf)
                .unwrap_or_else(|error| panic!("load exact ELF {}: {error:?}", elf.display()));
            let create_key = Address::new_from_array(bytes());
            let (multisig, multisig_bump) = Address::find_program_address(
                &[b"multisig", b"multisig", create_key.as_ref()],
                &SQUADS,
            );
            let (owner, _) = Address::find_program_address(
                &[b"multisig", multisig.as_ref(), b"vault", &[0]],
                &SQUADS,
            );
            let (vault, vault_bump) =
                Address::find_program_address(&[b"vault-v1", owner.as_ref()], &program);
            let reserve = svm.minimum_balance_for_rent_exemption(STATE_SIZE);
            svm.set_account(owner, system_account(1_000_000)).unwrap();
            // Legitimate prefunded PDA: System-owned, empty data, no authority.
            svm.set_account(vault, system_account(reserve + CAPITAL))
                .unwrap();
            let mut fixture = Self {
                svm,
                payer,
                keys,
                outsider,
                program,
                create_key,
                multisig,
                multisig_bump,
                owner,
                vault,
                vault_bump,
                reserve,
            };
            fixture.set_multisig(false);
            fixture
        }

        fn set_multisig(&mut self, collector: bool) {
            let mut data = vec![0; 231];
            data[..8].copy_from_slice(&[224, 116, 121, 186, 68, 161, 79, 236]);
            data[8..40].copy_from_slice(self.create_key.as_ref());
            data[72..74].copy_from_slice(&2_u16.to_le_bytes());
            // Existing Squads account, not a fresh-only fixture.
            data[78..86].copy_from_slice(&321_u64.to_le_bytes());
            data[86..94].copy_from_slice(&300_u64.to_le_bytes());
            data[94] = u8::from(collector);
            let bump = if collector {
                data[95..127].copy_from_slice(self.outsider.pubkey().as_ref());
                127
            } else {
                95
            };
            data[bump] = self.multisig_bump;
            data[bump + 1..bump + 5].copy_from_slice(&3_u32.to_le_bytes());
            for (index, key) in self.keys.iter().enumerate() {
                let start = bump + 5 + index * 33;
                data[start..start + 32].copy_from_slice(key.pubkey().as_ref());
                data[start + 32] = 7;
            }
            let lamports = self.svm.minimum_balance_for_rent_exemption(data.len());
            self.svm
                .set_account(
                    self.multisig,
                    Account {
                        lamports,
                        data,
                        owner: SQUADS,
                        executable: false,
                        rent_epoch: u64::MAX,
                    },
                )
                .unwrap();
        }

        fn create_ix(&self) -> Instruction {
            Instruction {
                program_id: self.program,
                accounts: vec![
                    AccountMeta::new(self.vault, false),
                    AccountMeta::new_readonly(self.owner, false),
                    AccountMeta::new_readonly(self.multisig, false),
                    AccountMeta::new_readonly(self.keys[0].pubkey(), true),
                    AccountMeta::new_readonly(self.keys[1].pubkey(), true),
                    AccountMeta::new_readonly(self.keys[2].pubkey(), true),
                    AccountMeta::new_readonly(SYSTEM, false),
                    AccountMeta::new_readonly(INSTRUCTIONS, false),
                ],
                data: vec![0, 0],
            }
        }

        fn withdraw_ix(&self, authority: Address, recipient: Address, amount: u64) -> Instruction {
            let mut data = vec![1];
            data.extend_from_slice(&amount.to_le_bytes());
            Instruction {
                program_id: self.program,
                accounts: vec![
                    AccountMeta::new_readonly(authority, true),
                    AccountMeta::new(self.vault, false),
                    AccountMeta::new(recipient, false),
                ],
                data,
            }
        }

        fn send(
            &mut self,
            instructions: &[Instruction],
            signer_indices: &[usize],
        ) -> TransactionResult {
            self.svm.expire_blockhash();
            let mut signers = vec![&self.payer];
            for index in signer_indices {
                signers.push(if *index == 3 {
                    &self.outsider
                } else {
                    &self.keys[*index]
                });
            }
            let tx = Transaction::new(
                signers.as_slice(),
                Message::new(instructions, Some(&self.payer.pubkey())),
                self.svm.latest_blockhash(),
            );
            self.svm.send_transaction(tx)
        }

        fn create(&mut self) {
            let ix = self.create_ix();
            self.send(&[ix], &[0, 1, 2])
                .expect("three-key creation succeeds");
        }

        fn snapshot(&self) -> Vec<Account> {
            [self.vault, self.owner, self.multisig]
                .iter()
                .map(|address| self.svm.get_account(address).unwrap())
                .collect()
        }

        fn assert_rejected(&mut self, instructions: &[Instruction], signers: &[usize]) {
            let before = self.snapshot();
            let error = self.send(instructions, signers).expect_err("must reject");
            assert!(
                !error.meta.logs.is_empty(),
                "must reach transaction processing"
            );
            // Fees are paid separately; all custody/configuration accounts must roll back.
            assert_eq!(
                self.snapshot(),
                before,
                "failed transaction mutated custody or configuration"
            );
        }
    }

    #[test]
    fn prefunded_creation_accepts_existing_squads_and_sets_exact_immutable_state() {
        let mut f = Fixture::new();
        let initial_balance = f.svm.get_account(&f.vault).unwrap().lamports;
        f.create();
        let account = f.svm.get_account(&f.vault).unwrap();
        assert_eq!(account.owner, f.program);
        assert_eq!(account.lamports, initial_balance);
        assert_eq!(account.data.len(), STATE_SIZE);
        assert_eq!(&account.data[..8], &MAGIC.to_le_bytes());
        for (index, key) in f.keys.iter().enumerate() {
            assert_eq!(
                &account.data[8 + 32 * index..40 + 32 * index],
                key.pubkey().as_ref()
            );
        }
        assert_eq!(&account.data[104..136], f.owner.as_ref());
        assert_eq!(account.data[136], f.vault_bump);
        assert!(account.data[137..].iter().all(|byte| *byte == 0));
    }

    #[test]
    fn existing_squads_with_rent_collector_and_extra_allocated_space_is_accepted() {
        let mut f = Fixture::new();
        f.set_multisig(true);
        let mut account = f.svm.get_account(&f.multisig).unwrap();
        account.data.resize(330, 0);
        account.lamports = f.svm.minimum_balance_for_rent_exemption(account.data.len());
        f.svm.set_account(f.multisig, account).unwrap();
        f.create();
    }

    #[test]
    fn every_original_key_can_authorize_partial_withdrawal_to_fixed_owner() {
        let mut f = Fixture::new();
        f.create();
        for index in 0..3 {
            let amount = (index as u64 + 1) * 1_000_000;
            let before = f.snapshot();
            let ix = f.withdraw_ix(f.keys[index].pubkey(), f.owner, amount);
            f.send(&[ix], &[index])
                .expect("partial withdrawal succeeds");
            let after = f.snapshot();
            assert_eq!(after[0].lamports, before[0].lamports - amount);
            assert_eq!(after[1].lamports, before[1].lamports + amount);
            assert_eq!(after[0].data, before[0].data);
        }
    }

    #[test]
    fn exact_full_withdrawal_preserves_reserve_and_later_native_deposits_remain_usable() {
        let mut f = Fixture::new();
        f.create();
        let state = f.svm.get_account(&f.vault).unwrap().data;
        let ix = f.withdraw_ix(f.keys[0].pubkey(), f.owner, CAPITAL);
        f.send(&[ix], &[0])
            .expect("full spendable withdrawal succeeds");
        assert_eq!(f.svm.get_account(&f.vault).unwrap().lamports, f.reserve);
        assert_eq!(f.svm.get_account(&f.vault).unwrap().data, state);
        let ix = f.withdraw_ix(f.keys[0].pubkey(), f.owner, 1);
        f.assert_rejected(&[ix], &[0]);
        let mut deposit_data = 2_u32.to_le_bytes().to_vec();
        deposit_data.extend_from_slice(&123_456_u64.to_le_bytes());
        let deposit = Instruction {
            program_id: SYSTEM,
            data: deposit_data,
            accounts: vec![
                AccountMeta::new(f.payer.pubkey(), true),
                AccountMeta::new(f.vault, false),
            ],
        };
        f.send(&[deposit], &[])
            .expect("ordinary native deposit succeeds");
        let ix = f.withdraw_ix(f.keys[2].pubkey(), f.owner, 123_456);
        f.send(&[ix], &[2])
            .expect("later deposit withdrawable without reinitialization");
        assert_eq!(f.svm.get_account(&f.vault).unwrap().lamports, f.reserve);
    }

    #[test]
    fn missing_creation_signature_rejects_each_key_position() {
        for missing in 0..3 {
            let mut f = Fixture::new();
            let mut ix = f.create_ix();
            ix.accounts[3 + missing].is_signer = false;
            let remaining: Vec<usize> = (0..3).filter(|index| *index != missing).collect();
            f.assert_rejected(&[ix], &remaining);
        }
    }

    #[test]
    fn wrong_destination_unregistered_key_and_missing_withdrawal_signature_reject() {
        let mut f = Fixture::new();
        f.create();
        let wrong_destination = f.withdraw_ix(f.keys[0].pubkey(), f.outsider.pubkey(), 1);
        f.assert_rejected(&[wrong_destination], &[0]);
        let unregistered = f.withdraw_ix(f.outsider.pubkey(), f.owner, 1);
        f.assert_rejected(&[unregistered], &[3]);
        let mut unsigned = f.withdraw_ix(f.keys[0].pubkey(), f.owner, 1);
        unsigned.accounts[0].is_signer = false;
        f.assert_rejected(&[unsigned], &[]);
    }

    #[test]
    fn invalid_current_squads_fields_reject_creation() {
        for case in 0..9 {
            let mut f = Fixture::new();
            let mut account = f.svm.get_account(&f.multisig).unwrap();
            match case {
                0 => account.owner = f.outsider.pubkey(),
                1 => account.data[0] ^= 1,
                2 => account.data[40] = 1,
                3 => account.data[72] = 1,
                4 => account.data[94] = 2,
                5 => account.data[96..100].copy_from_slice(&2_u32.to_le_bytes()),
                6 => account.data[132] = 5,  // First member lacks Vote.
                7 => account.data[132] = 15, // Unknown permission bits.
                8 => account.data.truncate(198),
                _ => unreachable!(),
            }
            f.svm.set_account(f.multisig, account).unwrap();
            let ix = f.create_ix();
            f.assert_rejected(&[ix], &[0, 1, 2]);
        }
    }

    #[test]
    fn reinitialization_rejects_without_changing_original_keys_or_balance() {
        let mut f = Fixture::new();
        f.create();
        let ix = f.create_ix();
        f.assert_rejected(&[ix], &[0, 1, 2]);
    }

    #[test]
    fn every_two_member_pair_must_have_initiate_and_execute_permissions() {
        for masks in [[7, 2, 2], [3, 6, 2]] {
            let mut f = Fixture::new();
            let mut account = f.svm.get_account(&f.multisig).unwrap();
            for (index, mask) in masks.into_iter().enumerate() {
                account.data[132 + 33 * index] = mask;
            }
            f.svm.set_account(f.multisig, account).unwrap();
            let ix = f.create_ix();
            f.assert_rejected(&[ix], &[0, 1, 2]);
        }
        for masks in [[3, 6, 7], [7, 7, 2]] {
            let mut f = Fixture::new();
            let mut account = f.svm.get_account(&f.multisig).unwrap();
            for (index, mask) in masks.into_iter().enumerate() {
                account.data[132 + 33 * index] = mask;
            }
            f.svm.set_account(f.multisig, account).unwrap();
            f.create();
        }
    }

    #[test]
    fn malformed_instruction_encodings_reject() {
        let mut f = Fixture::new();
        f.create();
        for data in [
            vec![],
            vec![255],
            vec![1],
            vec![0],
            vec![0, 0, 0],
            vec![1; 10],
        ] {
            let mut ix = f.withdraw_ix(f.keys[0].pubkey(), f.owner, 1);
            ix.data = data;
            f.assert_rejected(&[ix], &[0]);
        }
    }

    #[test]
    fn aliased_or_readonly_withdrawal_accounts_reject() {
        let mut f = Fixture::new();
        f.create();
        let alias = f.withdraw_ix(f.keys[0].pubkey(), f.vault, 1);
        f.assert_rejected(&[alias], &[0]);
        let mut readonly = f.withdraw_ix(f.keys[0].pubkey(), f.owner, 1);
        readonly.accounts[1].is_writable = false;
        f.assert_rejected(&[readonly], &[0]);
    }

    #[test]
    fn a_later_failed_instruction_rolls_back_an_earlier_valid_withdrawal() {
        let mut f = Fixture::new();
        f.create();
        let first = f.withdraw_ix(f.keys[0].pubkey(), f.owner, 1_000_000);
        let second = f.withdraw_ix(f.keys[0].pubkey(), f.owner, u64::MAX);
        f.assert_rejected(&[first, second], &[0]);
    }

    #[test]
    fn zero_rent_full_withdrawal_retains_one_lamport() {
        let mut f = Fixture::new();
        let mut rent = f.svm.get_sysvar::<solana_rent::Rent>();
        rent.lamports_per_byte = 0;
        f.svm.set_sysvar(&rent);
        f.create();
        let balance = f.svm.get_account(&f.vault).unwrap().lamports;
        let ix = f.withdraw_ix(f.keys[0].pubkey(), f.owner, balance - 1);
        f.send(&[ix], &[0]).unwrap();
        assert_eq!(f.svm.get_account(&f.vault).unwrap().lamports, 1);
        let close = f.withdraw_ix(f.keys[0].pubkey(), f.owner, 1);
        f.assert_rejected(&[close], &[0]);
    }

    #[test]
    fn randomized_transaction_sequences_preserve_custody_and_accounting() {
        let mut f = Fixture::new();
        f.create();
        let initial = f.snapshot();
        let initial_total = u128::from(initial[0].lamports) + u128::from(initial[1].lamports);
        let mut deposits = 0_u128;
        let mut seed = 0x5641_554c_545f_5631_u64;
        let mut cases = [0_usize; 6];
        for _ in 0..768 {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            let case = (seed % 6) as usize;
            cases[case] += 1;
            let key = ((seed >> 8) % 3) as usize;
            let before = f.snapshot();
            let available = before[0].lamports - f.reserve;
            match case {
                0 => {
                    let amount = 1 + (seed >> 16) % 1_000_000;
                    let mut data = 2_u32.to_le_bytes().to_vec();
                    data.extend_from_slice(&amount.to_le_bytes());
                    let deposit = Instruction {
                        program_id: SYSTEM,
                        accounts: vec![
                            AccountMeta::new(f.payer.pubkey(), true),
                            AccountMeta::new(f.vault, false),
                        ],
                        data,
                    };
                    f.send(&[deposit], &[]).expect("native deposit succeeds");
                    deposits += u128::from(amount);
                }
                1 | 2 => {
                    let amount = if case == 2 {
                        available
                    } else {
                        (seed >> 16) % (available + 1)
                    };
                    let ix = f.withdraw_ix(f.keys[key].pubkey(), f.owner, amount);
                    f.send(&[ix], &[key]).expect("authorized amount succeeds");
                    let after = f.snapshot();
                    assert_eq!(
                        u128::from(after[0].lamports) + u128::from(amount),
                        u128::from(before[0].lamports)
                    );
                    assert_eq!(
                        u128::from(after[1].lamports),
                        u128::from(before[1].lamports) + u128::from(amount)
                    );
                }
                3 => {
                    let ix = f.withdraw_ix(f.keys[key].pubkey(), f.owner, available + 1);
                    f.assert_rejected(&[ix], &[key]);
                }
                4 => {
                    let ix = f.withdraw_ix(f.keys[key].pubkey(), f.outsider.pubkey(), available);
                    f.assert_rejected(&[ix], &[key]);
                }
                5 => {
                    let ix = f.withdraw_ix(f.outsider.pubkey(), f.owner, available);
                    f.assert_rejected(&[ix], &[3]);
                }
                _ => unreachable!(),
            }
            let after = f.snapshot();
            assert_eq!(after[0].data, initial[0].data);
            assert_eq!(after[0].owner, f.program);
            assert!(!after[0].executable);
            assert!(after[0].lamports >= f.reserve);
            assert_eq!(
                u128::from(after[0].lamports) + u128::from(after[1].lamports),
                initial_total + deposits
            );
        }
        assert!(cases.iter().all(|count| *count > 0));
    }
}
