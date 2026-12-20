//! Both caller and callee execute compiled sBPF. Signature verification stays enabled.
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_signer::Signer;
use solo_spl_vault::Error;
use solo_spl_vault_tests::*;

const CALLER: Address = Address::new_from_array([66; 32]);
const OTHER_CALLER: Address = Address::new_from_array([65; 32]);
fn authority(caller: Address, role: u8) -> Address {
    Address::find_program_address(&[b"authority", &[role]], &caller).0
}
fn harness() -> Harness {
    let mut h = Harness::default();
    let path = std::env::var("SOLO_SPL_VAULT_CPI_SO").unwrap_or_else(|_| {
        format!(
            "{}/cpi-caller/target/deploy/solo_spl_vault_cpi_caller.so",
            env!("CARGO_MANIFEST_DIR")
        )
    });
    let elf = std::fs::read(path).expect("build tests/cpi-caller before running CPI tests");
    for id in [CALLER, OTHER_CALLER] {
        h.svm.add_program(id, &elf).unwrap();
    }
    h.deposit(1000);
    h
}
fn wrap(mut ix: Instruction, caller: Address, mode: u8) -> Instruction {
    for account in &mut ix.accounts {
        if [authority(caller, 0), authority(caller, 1)].contains(&account.pubkey) {
            account.is_signer = false; // PDA cannot be a transaction signer.
        }
    }
    ix.accounts.push(AccountMeta::new_readonly(PROGRAM, false));
    ix.program_id = caller;
    ix.data.insert(0, mode);
    ix
}
fn create(h: &Harness, primary_pda: bool, backup_pda: bool) -> Instruction {
    let mut ix = h.create_ix(0, backup_pda);
    if primary_pda {
        ix.accounts[4].pubkey = authority(CALLER, 0);
    }
    if backup_pda {
        ix.accounts[7].pubkey = authority(CALLER, 1);
    }
    ix
}
fn withdraw(h: &Harness, caller: Address, role: u8, amount: u64) -> Instruction {
    let mut ix = h.withdraw_ix(amount, 0);
    ix.accounts[4].pubkey = authority(caller, role);
    ix
}
fn assert_nested(logs: &[String], system: bool) {
    assert!(
        logs.iter()
            .any(|l| l == &format!("Program {PROGRAM} invoke [2]")),
        "{logs:?}"
    );
    if !system {
        assert!(
            logs.iter()
                .any(|l| l == &format!("Program {} invoke [3]", solo_spl_vault::TOKEN)),
            "TransferChecked must execute at depth 3: {logs:?}"
        );
    }
    if system {
        assert_eq!(
            logs.iter()
                .filter(|l| l.as_str() == "Program 11111111111111111111111111111111 invoke [3]")
                .count(),
            2,
            "Allocate and Assign must both run at depth 3: {logs:?}"
        );
    }
}

#[test]
fn pda_primary_creates_and_withdraws_via_nested_cpi() {
    let mut h = harness();
    let result = h
        .send(wrap(create(&h, true, false), CALLER, 1), &[])
        .unwrap();
    assert_nested(&result.logs, true);
    assert_eq!(h.state().authority, authority(CALLER, 0).to_bytes());
    assert_eq!(h.state().backup, None);
    let bytes = h.account(h.vault).data;
    let recipient = h.balance(h.recipient);
    let result = h
        .send(wrap(withdraw(&h, CALLER, 0, 1000), CALLER, 1), &[])
        .unwrap();
    assert_nested(&result.logs, false);
    assert_eq!(h.balance(h.custody), 0);
    assert_eq!(h.balance(h.recipient), recipient + 1000);
    assert_eq!(h.account(h.vault).data, bytes);
}

#[test]
fn pda_backup_creates_with_primary_signature_and_withdraws_independently() {
    let mut h = harness();
    let result = h
        .send(wrap(create(&h, false, true), CALLER, 2), &[0])
        .unwrap();
    assert_nested(&result.logs, true);
    assert_eq!(h.state().backup, Some(authority(CALLER, 1).to_bytes()));
    let bytes = h.account(h.vault).data;
    let recipient = h.balance(h.recipient);
    h.send(h.withdraw_ix(400, 0), &[0]).unwrap();
    h.send(wrap(withdraw(&h, CALLER, 1, 600), CALLER, 2), &[])
        .unwrap();
    assert_eq!(h.balance(h.custody), 0);
    assert_eq!(h.balance(h.recipient), recipient + 1000);
    assert_eq!(h.account(h.vault).data, bytes);
}

#[test]
fn two_pda_authorities_require_both_at_creation_either_at_withdrawal() {
    let mut h = harness();
    for mode in [0, 1, 2] {
        h.reject(
            wrap(create(&h, true, true), CALLER, mode),
            &[],
            Error::MissingSignature as u32,
        );
    }
    h.send(wrap(create(&h, true, true), CALLER, 3), &[])
        .unwrap();
    let bytes = h.account(h.vault).data;
    let recipient = h.balance(h.recipient);
    for role in [0, 1] {
        h.send(
            wrap(withdraw(&h, CALLER, role, 500), CALLER, 1 << role),
            &[],
        )
        .unwrap();
    }
    assert_eq!(h.balance(h.custody), 0);
    assert_eq!(h.balance(h.recipient), recipient + 1000);
    assert_eq!(h.account(h.vault).data, bytes);
}

#[test]
fn unsigned_cpi_cannot_create_or_withdraw_with_pda_authority() {
    let mut h = harness();
    h.reject(
        wrap(create(&h, true, false), CALLER, 0),
        &[],
        Error::MissingSignature as u32,
    );
    h.send(wrap(create(&h, true, true), CALLER, 3), &[])
        .unwrap();
    for role in [0, 1] {
        h.reject(
            wrap(withdraw(&h, CALLER, role, 1), CALLER, 0),
            &[],
            Error::MissingSignature as u32,
        );
    }
}

#[test]
fn runtime_rejects_signer_and_writable_privilege_escalation() {
    let mut h = harness();
    h.send(wrap(create(&h, true, false), CALLER, 1), &[])
        .unwrap();
    for mode in [4, 9] {
        let before = h.account(h.vault);
        let recipient = h.account(h.recipient);
        let mut ix = wrap(withdraw(&h, CALLER, 0, 1), CALLER, mode);
        if mode == 9 {
            ix.accounts[0].is_writable = false;
        }
        let failure = h.send(ix, &[]).unwrap_err();
        assert!(
            failure
                .meta
                .logs
                .iter()
                .any(|l| l.contains("privilege escalated")),
            "{failure:?}"
        );
        // Runtime must refuse before Solo Vault dispatch.
        assert!(!failure
            .meta
            .logs
            .iter()
            .any(|l| l == &format!("Program {PROGRAM} invoke [2]")));
        assert_eq!(h.account(h.vault), before);
        assert_eq!(h.account(h.recipient), recipient);
    }
}

#[test]
fn other_programs_signed_pda_is_not_an_authority() {
    let mut h = harness();
    h.send(wrap(create(&h, true, false), CALLER, 1), &[])
        .unwrap();
    h.reject(
        wrap(withdraw(&h, OTHER_CALLER, 0, 1), OTHER_CALLER, 1),
        &[],
        Error::Unauthorized as u32,
    );
    // Correct backup PDA signature still has no authority if backup was disabled.
    h.reject(
        wrap(withdraw(&h, CALLER, 1, 1), CALLER, 2),
        &[],
        Error::Unauthorized as u32,
    );
}

#[test]
fn nested_creation_rejects_recipient_owned_by_either_authority_or_vault() {
    for role in 0..3 {
        let mut h = harness();
        let owner = match role {
            0 | 1 => authority(CALLER, role),
            _ => h.vault,
        };
        let mut recipient = h.account(h.recipient);
        recipient.data[32..64].copy_from_slice(owner.as_ref());
        h.svm.set_account(h.recipient, recipient).unwrap();
        h.reject(
            wrap(create(&h, true, true), CALLER, 3),
            &[],
            Error::InvalidRecipient as u32,
        );
    }
}

#[test]
fn nested_owner_change_blocks_both_pdas_until_original_owner_restored() {
    let mut h = harness();
    // Only the starting fixture is injected. Owner changes use real SetAuthority.
    let original_owner = h.stranger.pubkey();
    let mut recipient = h.account(h.recipient);
    recipient.data[32..64].copy_from_slice(original_owner.as_ref());
    h.svm.set_account(h.recipient, recipient).unwrap();
    h.send(wrap(create(&h, true, true), CALLER, 3), &[])
        .unwrap();
    assert_eq!(h.state().recipient_owner, original_owner.to_bytes());
    let state = h.account(h.vault);
    let set_owner = |h: &Harness, current: Address, new: Address| {
        let mut data = vec![6, 2, 1];
        data.extend(new.as_ref());
        Instruction {
            program_id: solo_spl_vault::TOKEN,
            accounts: vec![
                AccountMeta::new(h.recipient, false),
                AccountMeta::new_readonly(current, true),
            ],
            data,
        }
    };
    h.send(set_owner(&h, original_owner, h.primary.pubkey()), &[2])
        .unwrap();
    for role in [0, 1] {
        let before = [
            h.account(h.vault),
            h.account(h.custody),
            h.account(h.recipient),
            h.account(h.donor),
        ];
        let failure = h
            .send(
                wrap(withdraw(&h, CALLER, role, 500), CALLER, 1 << role),
                &[],
            )
            .unwrap_err();
        assert_eq!(
            format!("{:?}", failure.err),
            "InstructionError(0, Custom(21))"
        );
        assert!(failure
            .meta
            .logs
            .iter()
            .any(|line| line == &format!("Program {PROGRAM} invoke [2]")));
        assert!(!failure
            .meta
            .logs
            .iter()
            .any(|line| line.starts_with(&format!("Program {} invoke [", solo_spl_vault::TOKEN))));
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
    h.send(set_owner(&h, h.primary.pubkey(), original_owner), &[0])
        .unwrap();
    for role in [0, 1] {
        let result = h
            .send(
                wrap(withdraw(&h, CALLER, role, 500), CALLER, 1 << role),
                &[],
            )
            .unwrap();
        assert_nested(&result.logs, false);
    }
    assert_eq!(h.balance(h.custody), 0);
    assert_eq!(h.balance(h.recipient), 1000);
    assert_eq!(h.account(h.vault), state);
}
