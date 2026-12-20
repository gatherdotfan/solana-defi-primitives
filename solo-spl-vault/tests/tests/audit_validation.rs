//! Independent validation audit. Injected states test defensive checks, not reachability.
use solo_spl_vault::{Error, LEN};
use solo_spl_vault_tests::Harness;

#[test]
fn audit_all_custody_tags_and_delegate_amount_bytes() {
    for (offset, value) in [
        (72, 1),
        (73, 1),
        (121, 1),
        (128, 1),
        (129, 1),
        (130, 1),
        (109, 1),
        (110, 1),
        (108, 0),
        (108, 2),
    ] {
        let mut h = Harness::default();
        h.create(0, false);
        h.deposit(1);
        let mut a = h.account(h.custody);
        a.data[offset] = value;
        h.svm.set_account(h.custody, a).unwrap();
        h.reject(
            h.withdraw_ix(0, 0),
            &[0],
            Error::InvalidVaultTokenAccount as u32,
        );
    }
}
#[test]
fn audit_none_payloads_are_not_authorities() {
    let mut h = Harness::default();
    let mut a = h.account(h.custody);
    a.data[76..108].fill(42);
    a.data[133..165].fill(43);
    a.data[113..121].fill(44);
    h.svm.set_account(h.custody, a).unwrap();
    h.create(0, false);
    h.deposit(5);
    h.send(h.withdraw_ix(5, 0), &[0]).unwrap();
    assert_eq!(h.balance(h.recipient), 5);
}
#[test]
fn audit_destination_overflow_and_source_underflow_precedence() {
    let mut h = Harness::default();
    h.create(0, false);
    h.deposit(1);
    let mut a = h.account(h.recipient);
    a.data[64..72].copy_from_slice(&u64::MAX.to_le_bytes());
    h.svm.set_account(h.recipient, a).unwrap();
    h.reject(h.withdraw_ix(1, 0), &[0], Error::Overflow as u32);
    h.reject(h.withdraw_ix(2, 0), &[0], Error::InsufficientFunds as u32);
}
#[test]
fn audit_rent_and_empty_system_candidate() {
    for case in 0..3 {
        let mut h = Harness::default();
        let mut a = h.account(h.vault);
        let expected = match case {
            0 => {
                a.lamports = h.reserve - 1;
                Error::Reserve
            }
            1 => {
                a.data = vec![0];
                Error::InvalidVault
            }
            _ => {
                a.owner = solo_spl_vault_tests::PROGRAM;
                Error::AlreadyInitialized
            }
        };
        h.svm.set_account(h.vault, a).unwrap();
        h.reject(h.create_ix(0, false), &[0], expected as u32);
    }
}
#[test]
fn audit_every_state_length_and_disabled_backup_tail() {
    let mut h = Harness::default();
    h.create(0, false);
    let original = h.account(h.vault);
    for length in [0, 1, 8, 9, 10, 179, 180, 181, LEN - 1, LEN + 1, 512] {
        let mut a = original.clone();
        a.data.resize(length, 0);
        h.svm.set_account(h.vault, a).unwrap();
        h.reject(h.withdraw_ix(1, 0), &[0], Error::InvalidState as u32);
    }
    let mut a = original;
    a.data[170] = 1;
    h.svm.set_account(h.vault, a).unwrap();
    h.reject(h.withdraw_ix(1, 0), &[0], Error::InvalidState as u32);
}
#[test]
fn audit_wire_precedence_over_count_and_aliases() {
    let mut h = Harness::default();
    let mut ix = h.create_ix(0, false);
    ix.data.push(0);
    ix.accounts.clear();
    h.reject(ix, &[], Error::InvalidInstruction as u32);
    let mut ix = h.create_ix(0, false);
    ix.accounts[1].pubkey = ix.accounts[0].pubkey;
    ix.accounts.pop();
    h.reject(ix, &[0], Error::AccountCount as u32);
    let mut ix = h.create_ix(0, false);
    ix.accounts[1].pubkey = ix.accounts[0].pubkey;
    ix.accounts[4].is_signer = false;
    h.reject(ix, &[], Error::Duplicate as u32);
}
