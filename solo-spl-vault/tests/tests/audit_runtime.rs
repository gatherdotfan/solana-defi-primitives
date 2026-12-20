use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_signer::Signer;
use solo_spl_vault::{Error, SYSTEM, TOKEN};
use solo_spl_vault_tests::*;

#[test]
fn audit_actual_pda_owned_ata() {
    let mut h = classic_harness();
    let ata = Address::from_str_const("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL");
    h.custody =
        Address::find_program_address(&[h.vault.as_ref(), TOKEN.as_ref(), h.mint.as_ref()], &ata).0;
    let ix = Instruction {
        program_id: ata,
        accounts: vec![
            AccountMeta::new(h.payer.pubkey(), true),
            AccountMeta::new(h.custody, false),
            AccountMeta::new_readonly(h.vault, false),
            AccountMeta::new_readonly(h.mint, false),
            AccountMeta::new_readonly(SYSTEM, false),
            AccountMeta::new_readonly(TOKEN, false),
        ],
        data: vec![0],
    };
    h.send(ix, &[]).unwrap();
    h.create(0, true);
    h.deposit(51);
    h.send(h.withdraw_ix(51, 1), &[1]).unwrap();
    assert_eq!(h.balance(h.custody), 0);
    assert_eq!(h.balance(h.recipient), 51);
}
#[test]
fn audit_real_recipient_owner_change_and_close() {
    let mut h = classic_harness();
    // Initial fixture owner changed to a known signer; transitions below use SPL.
    let mut recipient = h.account(h.recipient);
    recipient.data[32..64].copy_from_slice(h.stranger.pubkey().as_ref());
    h.svm.set_account(h.recipient, recipient).unwrap();
    h.create(0, false);
    h.deposit(100);
    let state = h.account(h.vault);
    assert_eq!(h.state().recipient_owner, h.stranger.pubkey().to_bytes());
    // Real SetAuthority changes the owner without changing the account address.
    let set_owner = |h: &Harness, current: Address, new: Address| {
        let mut data = vec![6, 2, 1];
        data.extend(new.as_ref());
        Instruction {
            program_id: TOKEN,
            accounts: vec![
                AccountMeta::new(h.recipient, false),
                AccountMeta::new_readonly(current, true),
            ],
            data,
        }
    };
    h.send(set_owner(&h, h.stranger.pubkey(), h.primary.pubkey()), &[2])
        .unwrap();
    h.reject(
        h.withdraw_ix(10, 0),
        &[0],
        Error::RecipientOwnerMismatch as u32,
    );
    assert_eq!(h.balance(h.custody), 100);
    assert_eq!(h.balance(h.recipient), 0);
    // Restoring the original owner permits a withdrawal again.
    h.send(set_owner(&h, h.primary.pubkey(), h.stranger.pubkey()), &[0])
        .unwrap();
    h.send(h.withdraw_ix(10, 0), &[0]).unwrap();
    assert_eq!(h.balance(h.recipient), 10);
    assert_eq!(h.account(h.vault), state);
    // Owner transfers received funds away, then closes the now-empty destination.
    let mut data = vec![12];
    data.extend(10u64.to_le_bytes());
    data.push(6);
    let ix = Instruction {
        program_id: TOKEN,
        accounts: vec![
            AccountMeta::new(h.recipient, false),
            AccountMeta::new_readonly(h.mint, false),
            AccountMeta::new(h.donor, false),
            AccountMeta::new_readonly(h.stranger.pubkey(), true),
        ],
        data,
    };
    h.send(ix, &[2]).unwrap();
    let close = Instruction {
        program_id: TOKEN,
        accounts: vec![
            AccountMeta::new(h.recipient, false),
            AccountMeta::new(h.stranger.pubkey(), false),
            AccountMeta::new_readonly(h.stranger.pubkey(), true),
        ],
        data: vec![9],
    };
    h.send(close, &[2]).unwrap();
    let before = h.account(h.custody);
    let failure = h.send(h.withdraw_ix(1, 0), &[0]).unwrap_err();
    assert!(format!("{:?}", failure.err)
        .contains(&format!("Custom({})", Error::InvalidRecipient as u32)));
    assert_eq!(h.account(h.custody), before);
    assert_eq!(h.account(h.vault), state);
}
#[test]
fn audit_prefund_create_failure_rolls_back() {
    let mut h = classic_harness();
    let before = h.account(h.vault);
    let donor = h.account(h.stranger.pubkey());
    let transfer =
        solana_system_interface::instruction::transfer(&h.stranger.pubkey(), &h.vault, 12345);
    let mut create = h.create_ix(0, false);
    create.data.push(0);
    h.svm.expire_blockhash();
    let tx = solana_transaction::Transaction::new_signed_with_payer(
        &[transfer, create],
        Some(&h.payer.pubkey()),
        &[&h.payer, &h.stranger, &h.primary],
        h.svm.latest_blockhash(),
    );
    assert!(h.svm.send_transaction(tx).is_err());
    assert_eq!(h.account(h.vault), before);
    assert_eq!(h.account(h.stranger.pubkey()), donor);
}
#[test]
fn audit_occupied_id_cannot_be_replaced() {
    let mut h = classic_harness();
    let mut first = h.create_ix(0, false);
    first.accounts[4].pubkey = h.stranger.pubkey();
    h.send(first, &[2]).unwrap();
    h.deposit(20);
    h.reject(
        h.create_ix(0, false),
        &[0],
        Error::AlreadyInitialized as u32,
    );
    h.reject(h.withdraw_ix(20, 0), &[0], Error::Unauthorized as u32);
    h.send(h.withdraw_ix(20, 2), &[2]).unwrap();
    assert_eq!(h.balance(h.recipient), 20);
}

fn classic_harness() -> Harness {
    let mut h = Harness::default();
    let path = std::env::var("AUDIT_CLASSIC_TOKEN_SO")
        .expect("set AUDIT_CLASSIC_TOKEN_SO to classic spl_token-3.5.0.so");
    h.svm
        .add_program(TOKEN, &std::fs::read(path).unwrap())
        .unwrap();
    h
}

#[test]
fn audit_recipient_recreation_same_address_new_owner() {
    use solana_keypair::Keypair;
    use solana_transaction::Transaction;
    let mut h = classic_harness();
    let recipient_key = Keypair::new();
    h.recipient = recipient_key.pubkey();
    h.vault = solo_spl_vault::pda(&PROGRAM, h.recipient.as_array(), h.mint.as_array(), 0)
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
    let mut custody = h.account(h.custody);
    custody.data[32..64].copy_from_slice(h.vault.as_ref());
    h.svm.set_account(h.custody, custody).unwrap();
    let initialize = |h: &Harness, owner: Address| {
        let allocate = solana_system_interface::instruction::create_account(
            &h.payer.pubkey(),
            &h.recipient,
            h.svm.minimum_balance_for_rent_exemption(165),
            165,
            &TOKEN,
        );
        let mut data = vec![18];
        data.extend(owner.as_ref());
        let init = Instruction {
            program_id: TOKEN,
            accounts: vec![
                AccountMeta::new(h.recipient, false),
                AccountMeta::new_readonly(h.mint, false),
            ],
            data,
        };
        Transaction::new_signed_with_payer(
            &[allocate, init],
            Some(&h.payer.pubkey()),
            &[&h.payer, &recipient_key],
            h.svm.latest_blockhash(),
        )
    };
    h.svm
        .send_transaction(initialize(&h, h.stranger.pubkey()))
        .unwrap();
    h.create(0, false);
    h.deposit(50);
    let state = h.account(h.vault);
    h.send(
        Instruction {
            program_id: TOKEN,
            accounts: vec![
                AccountMeta::new(h.recipient, false),
                AccountMeta::new(h.stranger.pubkey(), false),
                AccountMeta::new_readonly(h.stranger.pubkey(), true),
            ],
            data: vec![9],
        },
        &[2],
    )
    .unwrap();
    assert!(h.send(h.withdraw_ix(1, 0), &[0]).is_err());
    assert_eq!(h.balance(h.custody), 50);
    h.svm.expire_blockhash();
    h.svm
        .send_transaction(initialize(&h, h.backup.pubkey()))
        .unwrap();
    h.reject(
        h.withdraw_ix(50, 0),
        &[0],
        Error::RecipientOwnerMismatch as u32,
    );
    assert_eq!(h.balance(h.custody), 50);
    assert_eq!(h.balance(h.recipient), 0);
    assert_eq!(h.account(h.vault), state);
    // Close the replacement and recreate at the same address with the original owner.
    h.send(
        Instruction {
            program_id: TOKEN,
            accounts: vec![
                AccountMeta::new(h.recipient, false),
                AccountMeta::new(h.backup.pubkey(), false),
                AccountMeta::new_readonly(h.backup.pubkey(), true),
            ],
            data: vec![9],
        },
        &[1],
    )
    .unwrap();
    h.svm.expire_blockhash();
    h.svm
        .send_transaction(initialize(&h, h.stranger.pubkey()))
        .unwrap();
    h.send(h.withdraw_ix(50, 0), &[0]).unwrap();
    assert_eq!(h.balance(h.custody), 0);
    assert_eq!(h.balance(h.recipient), 50);
    assert_eq!(
        &h.account(h.recipient).data[32..64],
        h.stranger.pubkey().as_ref()
    );
    assert_eq!(h.account(h.vault), state);
}

#[test]
fn changed_owner_blocks_both_authorities_and_legacy_state_is_rejected() {
    let mut h = classic_harness();
    h.create(0, true);
    h.deposit(20);
    let original = h.account(h.recipient);
    assert_eq!(h.state().recipient_owner, original.data[32..64]);
    // Snapshot injection also covers a different cold owner (not an authority).
    let mut changed = original.clone();
    changed.data[32..64].copy_from_slice(&[99; 32]);
    h.svm.set_account(h.recipient, changed).unwrap();
    for key in [0, 1] {
        h.reject(
            h.withdraw_ix(1, key),
            &[key],
            Error::RecipientOwnerMismatch as u32,
        );
    }
    h.svm.set_account(h.recipient, original).unwrap();
    h.send(h.withdraw_ix(10, 0), &[0]).unwrap();
    h.send(h.withdraw_ix(10, 1), &[1]).unwrap();
    let mut legacy = h.account(h.vault);
    legacy.data.truncate(180);
    legacy.data[..8].copy_from_slice(b"SOLOSPL1");
    legacy.data[8] = 1;
    h.svm.set_account(h.vault, legacy).unwrap();
    h.reject(h.withdraw_ix(1, 0), &[0], Error::InvalidState as u32);
}
