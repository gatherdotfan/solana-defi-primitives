use solana_address::Address;
use solana_signer::Signer;
use solo_vault::{Error as E, State};
use solo_vault_tests::*;
fn ready(backup: bool) -> Harness {
    let mut h = Harness::default();
    h.deposit(h.reserve + 1000);
    h.create(0, backup);
    h
}
#[test]
fn lifecycle_and_backup() {
    for backup in [false, true] {
        let mut h = ready(backup);
        let bytes = h.account(h.vault).data;
        let r = h.account(h.recipient).lamports;
        assert_eq!(
            h.state().backup,
            backup.then(|| h.backup.pubkey().to_bytes())
        );
        h.send(h.withdraw_ix(400, 0), &[0]).unwrap();
        if !backup {
            h.reject(h.withdraw_ix(1, 1), &[1], E::Unauthorized as u32);
        }
        let key = if backup { 1 } else { 0 };
        h.send(h.withdraw_ix(600, key), &[key]).unwrap();
        assert_eq!(h.account(h.vault).lamports, h.reserve);
        assert_eq!(h.account(h.recipient).lamports, r + 1000);
        assert_eq!(h.account(h.vault).data, bytes);
        h.deposit(50);
        h.send(h.withdraw_ix(50, key), &[key]).unwrap();
        assert_eq!(h.account(h.vault).data, bytes);
    }
}
#[test]
fn multiple_vaults() {
    let mut h = ready(false);
    let first = h.vault;
    h.vault = solo_vault::pda(&PROGRAM, h.recipient.as_array(), u64::MAX)
        .unwrap()
        .0;
    h.deposit(h.reserve + 10);
    h.create(u64::MAX, true);
    h.send(h.withdraw_ix(10, 1), &[1]).unwrap();
    assert_eq!(h.account(first).lamports, h.reserve + 1000);
}
#[test]
fn withdrawal_rejections() {
    let mut h = ready(true);
    for (amount, key, error) in [
        (0, 0, E::ZeroAmount),
        (1001, 0, E::Reserve),
        (u64::MAX, 0, E::InsufficientFunds),
        (1, 2, E::Unauthorized),
    ] {
        h.reject(h.withdraw_ix(amount, key), &[key], error as u32);
    }
    let mut ix = h.withdraw_ix(1, 0);
    ix.accounts[2].is_signer = false;
    h.reject(ix, &[], E::MissingSignature as u32);
    for i in [0, 1] {
        let mut ix = h.withdraw_ix(1, 0);
        ix.accounts[i].is_writable = false;
        h.reject(ix, &[0], E::NotWritable as u32);
    }
    let mut ix = h.withdraw_ix(1, 0);
    ix.accounts[1].pubkey = h.vault;
    h.reject(ix, &[0], E::Duplicate as u32);
    let mut ix = h.withdraw_ix(1, 0);
    ix.accounts[1].pubkey = h.stranger.pubkey();
    h.reject(ix, &[0], E::InvalidRecipient as u32);
    let mut ix = h.withdraw_ix(1, 0);
    ix.accounts.push(ix.accounts[2].clone());
    h.reject(ix, &[0], E::AccountCount as u32);
    for data in [vec![], vec![2], vec![1], vec![1; 10]] {
        let mut ix = h.withdraw_ix(1, 0);
        ix.data = data;
        h.reject(ix, &[0], E::InvalidInstruction as u32);
    }
    h.reject(h.create_ix(0, true), &[0, 1], E::AlreadyInitialized as u32);
}
#[test]
fn creation_rejections() {
    let mut h = Harness::default();
    h.deposit(h.reserve - 1);
    h.reject(h.create_ix(0, false), &[0], E::Reserve as u32);
    h.deposit(1);
    h.reject(h.create_ix(1, false), &[0], E::InvalidPda as u32);
    for i in [2, 4] {
        let mut ix = h.create_ix(0, true);
        ix.accounts[i].is_signer = false;
        h.reject(
            ix,
            if i == 2 { &[1] } else { &[0] },
            E::MissingSignature as u32,
        );
    }
    let mut ix = h.create_ix(0, true);
    ix.accounts[4].pubkey = h.primary.pubkey();
    h.reject(ix, &[0], E::Duplicate as u32);
    let mut ix = h.create_ix(0, false);
    ix.accounts[1].pubkey = h.primary.pubkey();
    h.reject(ix, &[0], E::Duplicate as u32);
    let mut ix = h.create_ix(0, false);
    ix.accounts[3].pubkey = h.stranger.pubkey();
    h.reject(ix, &[0], E::InvalidSystem as u32);
    let mut ix = h.create_ix(0, false);
    ix.data[9] = 2;
    h.reject(ix, &[0], E::InvalidInstruction as u32);
    let mut ix = h.create_ix(0, false);
    ix.data.push(0);
    h.reject(ix, &[0], E::InvalidInstruction as u32);
    let mut ix = h.create_ix(0, false);
    ix.accounts[0].is_writable = false;
    h.reject(ix, &[0], E::NotWritable as u32);
    h.create(0, false);
    assert_eq!(h.account(h.vault).lamports, h.reserve);
}
#[test]
fn invalid_recipient_at_creation_and_changed_recipient_afterward() {
    for mode in 0..2 {
        let mut h = Harness::default();
        h.deposit(h.reserve + 10);
        let mut r = h.account(h.recipient);
        match mode {
            0 => r.owner = PROGRAM,
            1 => r.data = vec![0; 8],
            _ => r.executable = true,
        }
        h.svm.set_account(h.recipient, r).unwrap();
        // Executable account validity may be rejected by the runtime before dispatch.
        if mode < 2 {
            h.reject(h.create_ix(0, false), &[0], E::InvalidRecipient as u32);
        } else {
            assert!(h.send(h.create_ix(0, false), &[0]).is_err());
        }
    }
    let mut h = Harness::default();
    h.deposit(h.reserve);
    let mut ix = h.create_ix(0, false);
    ix.accounts[1].pubkey = PROGRAM;
    h.reject(ix, &[0], E::InvalidRecipient as u32);
    let mut h = ready(false);
    let mut r = h.account(h.recipient);
    r.owner = PROGRAM;
    r.data = vec![42; 8];
    h.svm.set_account(h.recipient, r).unwrap();
    h.send(h.withdraw_ix(1, 0), &[0]).unwrap();
    assert_eq!(h.account(h.recipient).data, vec![42; 8]);
}
#[test]
fn malformed_vault_fixtures() {
    for mode in 0..8 {
        let mut h = ready(false);
        let mut a = h.account(h.vault);
        let error = match mode {
            0 => {
                a.owner = solo_vault::SYSTEM;
                E::InvalidVault
            }
            1 => {
                a.data.pop();
                E::InvalidState
            }
            2 => {
                a.data[0] ^= 1;
                E::InvalidState
            }
            3 => {
                a.data[8] = 2;
                E::InvalidState
            }
            4 => {
                a.data[114] ^= 1;
                E::InvalidPda
            }
            5 => {
                a.data[106] ^= 1;
                E::InvalidPda
            }
            6 => {
                a.data[74] = 1;
                E::InvalidState
            }
            _ => {
                a.data[9] = 2;
                E::InvalidState
            }
        };
        h.svm.set_account(h.vault, a).unwrap();
        h.reject(h.withdraw_ix(1, 0), &[0], error as u32);
    }
}
#[test]
fn noncanonical_address_fixture() {
    let mut h = ready(false);
    let a = h.account(h.vault);
    h.vault = Address::new_from_array([99; 32]);
    h.svm.set_account(h.vault, a).unwrap();
    h.reject(h.withdraw_ix(1, 0), &[0], E::InvalidPda as u32);
}
#[test]
fn overflow_fixture() {
    let mut h = ready(false);
    let mut r = h.account(h.recipient);
    r.lamports = u64::MAX;
    h.svm.set_account(h.recipient, r).unwrap();
    h.reject(h.withdraw_ix(1, 0), &[0], E::Overflow as u32);
}
#[test]
fn atomic_prefund_and_create() {
    let mut h = Harness::default();
    let tx = solana_transaction::Transaction::new_signed_with_payer(
        &[
            solana_system_interface::instruction::transfer(
                &h.stranger.pubkey(),
                &h.vault,
                h.reserve + 10,
            ),
            h.create_ix(0, true),
        ],
        Some(&h.payer.pubkey()),
        &[&h.payer, &h.stranger, &h.primary, &h.backup],
        h.svm.latest_blockhash(),
    );
    h.svm.send_transaction(tx).unwrap();
    assert_eq!(h.account(h.vault).lamports, h.reserve + 10);
}
#[test]
fn failed_create_rolls_back_prefunding() {
    let mut h = Harness::default();
    let before = h.account(h.stranger.pubkey());
    let tx = solana_transaction::Transaction::new_signed_with_payer(
        &[
            solana_system_interface::instruction::transfer(
                &h.stranger.pubkey(),
                &h.vault,
                h.reserve - 1,
            ),
            h.create_ix(0, false),
        ],
        Some(&h.payer.pubkey()),
        &[&h.payer, &h.stranger, &h.primary],
        h.svm.latest_blockhash(),
    );
    assert!(h.svm.send_transaction(tx).is_err());
    assert!(h.svm.get_account(&h.vault).is_none());
    assert_eq!(h.account(h.stranger.pubkey()), before);
}
#[test]
fn preallocated_or_foreign_vault_rejected() {
    for mode in 0..2 {
        let mut h = Harness::default();
        h.deposit(h.reserve);
        let mut a = h.account(h.vault);
        if mode == 0 {
            a.data = vec![0; 8]
        } else {
            a.owner = Address::new_from_array([99; 32])
        };
        h.svm.set_account(h.vault, a).unwrap();
        h.reject(h.create_ix(0, false), &[0], E::InvalidVault as u32);
    }
}
#[test]
fn encoded_state_exactly_matches_configuration() {
    let h = ready(true);
    let (p, b) = solo_vault::pda(&PROGRAM, h.recipient.as_array(), 0).unwrap();
    assert_eq!(p, h.vault);
    assert_eq!(
        h.account(h.vault).data,
        State {
            recipient: h.recipient.to_bytes(),
            authority: h.primary.pubkey().to_bytes(),
            backup: Some(h.backup.pubkey().to_bytes()),
            id: 0,
            bump: b
        }
        .encode()
    );
}

#[test]
fn later_failure_rolls_back_allocate_assign_and_state() {
    let mut h = Harness::default();
    h.deposit(h.reserve + 10);
    let before = h.account(h.vault);
    let tx = solana_transaction::Transaction::new_signed_with_payer(
        &[h.create_ix(0, true), h.withdraw_ix(0, 0)],
        Some(&h.payer.pubkey()),
        &[&h.payer, &h.primary, &h.backup],
        h.svm.latest_blockhash(),
    );
    let failure = h.svm.send_transaction(tx).unwrap_err();
    assert!(format!("{:?}", failure.err).contains("Custom(13)"));
    assert_eq!(h.account(h.vault), before);
    h.create(0, true);
}
#[test]
fn zero_prefunding_and_wrong_backup_recipient() {
    let mut h = Harness::default();
    h.reject(h.create_ix(0, false), &[0], E::Reserve as u32);
    h.deposit(h.reserve);
    let mut ix = h.create_ix(0, true);
    ix.accounts[1].pubkey = h.backup.pubkey();
    h.reject(ix, &[0, 1], E::Duplicate as u32);
}
