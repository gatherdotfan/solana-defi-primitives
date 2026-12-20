//! Additional checks from audit round 1. Production program source is unchanged.
use solana_account::Account;
use solana_instruction::AccountMeta;
use solana_signer::Signer;
use solana_transaction::Transaction;
use solo_vault::Error;
use solo_vault_tests::*;

#[test]
fn fresh_recipient_requires_rent_sized_first_credit() {
    let mut h = Harness::default();
    h.svm.set_account(h.recipient, Account::default()).unwrap();
    let recipient_reserve = h.svm.minimum_balance_for_rent_exemption(0);
    h.deposit(h.reserve + recipient_reserve);
    h.create(0, true);
    let before = h.account(h.vault);
    let failure = h.send(h.withdraw_ix(1, 1), &[1]).unwrap_err();
    assert!(
        format!("{:?}", failure.err).contains("InsufficientFundsForRent"),
        "{failure:?}"
    );
    assert_eq!(h.account(h.vault), before);
    assert_eq!(h.svm.get_account(&h.recipient).map_or(0, |a| a.lamports), 0);
    h.send(h.withdraw_ix(recipient_reserve, 1), &[1]).unwrap();
    assert_eq!(h.account(h.recipient).lamports, recipient_reserve);
    assert_eq!(h.account(h.vault).lamports, h.reserve);
    println!("First-credit minimum in tested runtime: {recipient_reserve} lamports");
}

#[test]
fn first_creator_controls_authority_but_cannot_redirect() {
    let mut h = Harness::default();
    h.deposit(h.reserve + 1000);
    let mut create = h.create_ix(0, false);
    create.accounts[2] = AccountMeta::new_readonly(h.stranger.pubkey(), true);
    h.send(create, &[2]).unwrap();
    h.reject(
        h.create_ix(0, false),
        &[0],
        Error::AlreadyInitialized as u32,
    );
    h.reject(h.withdraw_ix(1, 0), &[0], Error::Unauthorized as u32);
    let mut redirected = h.withdraw_ix(1000, 2);
    redirected.accounts[1].pubkey = h.primary.pubkey();
    h.reject(redirected, &[2], Error::InvalidRecipient as u32);
    let recipient = h.account(h.recipient).lamports;
    h.send(h.withdraw_ix(1000, 2), &[2]).unwrap();
    assert_eq!(h.account(h.recipient).lamports, recipient + 1000);
}

#[test]
fn operational_authority_can_also_pay_transaction_fees() {
    let mut h = Harness::default();
    h.deposit(h.reserve + 10);
    let create = Transaction::new_signed_with_payer(
        &[h.create_ix(0, true)],
        Some(&h.primary.pubkey()),
        &[&h.primary, &h.backup],
        h.svm.latest_blockhash(),
    );
    h.svm.send_transaction(create).unwrap();
    let withdraw = Transaction::new_signed_with_payer(
        &[h.withdraw_ix(10, 1)],
        Some(&h.backup.pubkey()),
        &[&h.backup],
        h.svm.latest_blockhash(),
    );
    h.svm.send_transaction(withdraw).unwrap();
    assert_eq!(h.account(h.vault).lamports, h.reserve);
}

#[test]
fn three_account_alias_pairs_rejected_before_writes() {
    for (a, b) in [(0, 1), (0, 2), (1, 2)] {
        let mut h = Harness::default();
        h.deposit(h.reserve + 10);
        h.create(0, false);
        let mut ix = h.withdraw_ix(1, 0);
        // Use the real signer for the aliased slots, so signature validation succeeds.
        ix.accounts[a].pubkey = h.primary.pubkey();
        ix.accounts[b].pubkey = h.primary.pubkey();
        h.reject(ix, &[0], Error::Duplicate as u32);
    }
}

#[test]
fn wrong_recipient_rejected_even_with_real_backup_signature() {
    let mut h = Harness::default();
    h.deposit(h.reserve + 10);
    h.create(0, true);
    let mut ix = h.withdraw_ix(1, 1);
    ix.accounts[1].pubkey = h.stranger.pubkey();
    h.reject(ix, &[1], Error::InvalidRecipient as u32);
}
