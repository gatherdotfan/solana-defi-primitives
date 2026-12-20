use solana_address::Address;
use solana_signer::Signer;
use solo_spl_vault::{Error, State};
use solo_spl_vault_tests::*;

#[test]
fn lifecycle_single_and_dual() {
    for backup in [false, true] {
        let mut h = Harness::default();
        h.deposit(1000);
        h.create(0, backup);
        let state = h.account(h.vault).data;
        h.send(h.withdraw_ix(400, 0), &[0]).unwrap();
        let key = u8::from(backup);
        h.send(h.withdraw_ix(600, key), &[key]).unwrap();
        assert_eq!(h.balance(h.custody), 0);
        assert_eq!(h.balance(h.recipient), 1000);
        assert_eq!(h.balance(h.donor), 999000);
        assert_eq!(h.account(h.vault).data, state);
        h.reject(
            h.create_ix(0, backup),
            if backup { &[0, 1] } else { &[0] },
            Error::AlreadyInitialized as u32,
        );
        h.deposit(200);
        h.send(h.withdraw_ix(200, 0), &[0]).unwrap();
    }
}
#[test]
fn negative_withdrawals_and_rollback() {
    let mut h = Harness::default();
    h.create(0, false);
    h.deposit(100);
    for (amount, key, error) in [
        (0, 0, Error::ZeroAmount),
        (101, 0, Error::InsufficientFunds),
        (1, 1, Error::Unauthorized),
        (1, 2, Error::Unauthorized),
    ] {
        h.reject(h.withdraw_ix(amount, key), &[key], error as u32);
    }
    let mut ix = h.withdraw_ix(1, 0);
    ix.accounts[4].is_signer = false;
    h.reject(ix, &[], Error::MissingSignature as u32);
    for (index, error) in [
        (1, Error::InvalidRecipient),
        (2, Error::InvalidMint),
        (3, Error::InvalidVaultTokenAccount),
    ] {
        let mut ix = h.withdraw_ix(1, 0);
        ix.accounts[index].pubkey = Address::new_unique();
        h.reject(ix, &[0], error as u32);
    }
    let mut ix = h.withdraw_ix(1, 0);
    ix.accounts[1].pubkey = ix.accounts[3].pubkey;
    h.reject(ix, &[0], Error::Duplicate as u32);
    let mut ix = h.withdraw_ix(1, 0);
    ix.data.push(0);
    h.reject(ix, &[0], Error::InvalidInstruction as u32);
    let saved = h.account(h.vault);
    for (offset, error) in [
        (42, Error::DecimalsMismatch),
        (179, Error::InvalidPda),
        (0, Error::InvalidState),
    ] {
        let mut account = saved.clone();
        account.data[offset] ^= 1;
        h.svm.set_account(h.vault, account).unwrap();
        h.reject(h.withdraw_ix(1, 0), &[0], error as u32);
    }
    h.svm.set_account(h.vault, saved).unwrap();
}
#[test]
fn custody_rechecks_all_three_backdoors() {
    for create in [true, false] {
        for offset in [72, 121, 129] {
            let mut h = Harness::default();
            if !create {
                h.create(0, false);
            }
            h.deposit(10);
            let mut a = h.account(h.custody);
            a.data[offset] = 1;
            h.svm.set_account(h.custody, a).unwrap();
            let ix = if create {
                h.create_ix(0, false)
            } else {
                h.withdraw_ix(1, 0)
            };
            h.reject(ix, &[0], Error::InvalidVaultTokenAccount as u32);
        }
    }
}
#[test]
fn creation_constraints_and_token2022() {
    for case in 0..8 {
        let mut h = Harness::default();
        let mut ix = h.create_ix(0, false);
        let error = match case {
            0 => {
                ix.data[9] = 2;
                Error::InvalidInstruction
            }
            1 => {
                ix.data.push(0);
                Error::InvalidInstruction
            }
            2 => {
                ix.accounts[4].is_signer = false;
                Error::MissingSignature
            }
            3 => {
                let mut a = h.account(h.mint);
                a.owner = Address::from_str_const("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb");
                h.svm.set_account(h.mint, a).unwrap();
                Error::InvalidMint
            }
            4 => {
                let mut a = h.account(h.recipient);
                a.data[32..64].copy_from_slice(h.primary.pubkey().as_ref());
                h.svm.set_account(h.recipient, a).unwrap();
                Error::InvalidRecipient
            }
            5 => {
                let mut a = h.account(h.custody);
                a.data[109] = 1;
                h.svm.set_account(h.custody, a).unwrap();
                Error::InvalidVaultTokenAccount
            }
            6 => {
                ix.data[1] = 1;
                Error::InvalidPda
            }
            _ => {
                ix.accounts.pop();
                Error::AccountCount
            }
        };
        h.reject(ix, if case == 2 { &[] } else { &[0] }, error as u32);
    }
}
#[test]
fn freeze_rollback_thaw() {
    let mut h = Harness::default();
    h.create(0, false);
    h.deposit(100);
    for address in [h.custody, h.recipient] {
        let operation = |tag| solana_instruction::Instruction {
            program_id: solo_spl_vault::TOKEN,
            accounts: vec![
                solana_instruction::AccountMeta::new(address, false),
                solana_instruction::AccountMeta::new_readonly(h.mint, false),
                solana_instruction::AccountMeta::new_readonly(h.stranger.pubkey(), true),
            ],
            data: vec![tag],
        };
        let freeze = operation(10);
        let thaw = operation(11);
        h.send(freeze, &[2]).unwrap();
        h.reject(
            h.withdraw_ix(10, 0),
            &[0],
            if address == h.custody {
                Error::InvalidVaultTokenAccount
            } else {
                Error::InvalidRecipient
            } as u32,
        );
        h.send(thaw, &[2]).unwrap();
        h.send(h.withdraw_ix(10, 0), &[0]).unwrap();
    }
}
#[test]
fn multiple_ids_same_recipient_and_mint() {
    let mut h = Harness::default();
    h.create(0, false);
    let first = h.vault;
    let state = h.account(first);
    h.vault = solo_spl_vault::pda(&PROGRAM, h.recipient.as_array(), h.mint.as_array(), 1)
        .unwrap()
        .0;
    h.svm
        .set_account(
            h.vault,
            solana_account::Account {
                lamports: h.reserve,
                ..Default::default()
            },
        )
        .unwrap();
    h.custody = Address::new_unique();
    let mut a = h.account(Address::new_from_array([90; 32]));
    a.data[32..64].copy_from_slice(h.vault.as_ref());
    h.svm.set_account(h.custody, a).unwrap();
    h.create(1, true);
    h.deposit(50);
    h.send(h.withdraw_ix(50, 1), &[1]).unwrap();
    assert_ne!(first, h.vault);
    assert_eq!(h.account(first), state);
    assert_eq!(State::decode(&state.data).unwrap().id, 0);
}

#[test]
fn real_token_initialization_and_atomic_rollback() {
    use solana_instruction::{AccountMeta, Instruction};
    let mut h = Harness::default();
    // Allocate a fresh token account using System, then InitializeAccount3 through
    // the executable classic token program. No PDA signature is needed to initialize.
    let fresh = solana_keypair::Keypair::new();
    let allocate = solana_system_interface::instruction::create_account(
        &h.payer.pubkey(),
        &fresh.pubkey(),
        h.svm.minimum_balance_for_rent_exemption(165),
        165,
        &solo_spl_vault::TOKEN,
    );
    let mut data = vec![18];
    data.extend(h.vault.as_ref());
    let initialize = Instruction {
        program_id: solo_spl_vault::TOKEN,
        accounts: vec![
            AccountMeta::new(fresh.pubkey(), false),
            AccountMeta::new_readonly(h.mint, false),
        ],
        data,
    };
    h.custody = fresh.pubkey();
    let create = h.create_ix(0, false);
    let tx = solana_transaction::Transaction::new_signed_with_payer(
        &[allocate, initialize, create],
        Some(&h.payer.pubkey()),
        &[&h.payer, &fresh, &h.primary],
        h.svm.latest_blockhash(),
    );
    h.svm.send_transaction(tx).unwrap();
    assert_eq!(&h.account(h.custody).data[32..64], h.vault.as_ref());
    h.deposit(50);
    let before = [
        h.account(h.vault),
        h.account(h.custody),
        h.account(h.recipient),
        h.account(h.donor),
    ];
    h.svm.expire_blockhash();
    let tx = solana_transaction::Transaction::new_signed_with_payer(
        &[h.withdraw_ix(20, 0), h.withdraw_ix(31, 0)],
        Some(&h.payer.pubkey()),
        &[&h.payer, &h.primary],
        h.svm.latest_blockhash(),
    );
    assert!(h.svm.send_transaction(tx).is_err());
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

#[test]
fn exact_counts_privileges_program_and_native_mint() {
    for create in [true, false] {
        for case in 0..5 {
            let mut h = Harness::default();
            if !create {
                h.create(0, false);
                h.deposit(10);
            }
            let mut ix = if create {
                h.create_ix(0, false)
            } else {
                h.withdraw_ix(1, 0)
            };
            let error = match case {
                0 => {
                    ix.accounts
                        .push(solana_instruction::AccountMeta::new_readonly(
                            Address::new_unique(),
                            false,
                        ));
                    Error::AccountCount
                }
                1 => {
                    ix.accounts[if create { 0 } else { 3 }].is_writable = false;
                    Error::NotWritable
                }
                2 => {
                    ix.accounts[5].pubkey = Address::new_unique();
                    Error::InvalidTokenProgram
                }
                3 => {
                    let mut mint = h.account(h.mint);
                    mint.data[45] = 0;
                    h.svm.set_account(h.mint, mint).unwrap();
                    Error::InvalidMint
                }
                _ => {
                    let mut recipient = h.account(h.recipient);
                    recipient.data[108] = 2;
                    h.svm.set_account(h.recipient, recipient).unwrap();
                    Error::InvalidRecipient
                }
            };
            h.reject(ix, &[0], error as u32);
        }
    }
    let mut h = Harness::default();
    let mut ix = h.create_ix(0, false);
    ix.accounts[2].pubkey = solo_spl_vault::NATIVE_MINT;
    h.reject(ix, &[0], Error::InvalidMint as u32);
}
