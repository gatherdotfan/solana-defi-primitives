//! Independent audit: authenticated caller PDA still cannot substitute destination.
use solana_address::Address;
use solana_instruction::AccountMeta;
use solo_spl_vault::{Error, TOKEN};
use solo_spl_vault_tests::{Harness, PROGRAM};
#[test]
fn signed_nested_pda_cannot_redirect_even_to_same_mint_account() {
    let mut h = Harness::default();
    let caller = Address::new_from_array([66; 32]);
    let pda = Address::find_program_address(&[b"authority", &[0]], &caller).0;
    let path = std::env::var("SOLO_SPL_VAULT_CPI_SO").unwrap_or_else(|_| {
        format!(
            "{}/cpi-caller/target/deploy/solo_spl_vault_cpi_caller.so",
            env!("CARGO_MANIFEST_DIR")
        )
    });
    h.svm
        .add_program(caller, &std::fs::read(path).unwrap())
        .unwrap();
    let wrap = |mut ix: solana_instruction::Instruction| {
        ix.accounts[4].pubkey = pda;
        ix.accounts[4].is_signer = false;
        ix.accounts.push(AccountMeta::new_readonly(PROGRAM, false));
        ix.program_id = caller;
        ix.data.insert(0, 1);
        ix
    };
    h.send(wrap(h.create_ix(0, false)), &[]).unwrap();
    h.deposit(100);
    let before = [
        h.account(h.vault),
        h.account(h.custody),
        h.account(h.recipient),
        h.account(h.donor),
    ];
    let mut redirected = h.withdraw_ix(100, 0);
    redirected.accounts[1].pubkey = h.donor;
    let failed = h.send(wrap(redirected), &[]).unwrap_err();
    assert!(format!("{:?}", failed.err)
        .contains(&format!("Custom({})", Error::InvalidRecipient as u32)));
    assert!(!failed
        .meta
        .logs
        .iter()
        .any(|line| line == &format!("Program {TOKEN} invoke [3]")));
    assert_eq!(
        before,
        [
            h.account(h.vault),
            h.account(h.custody),
            h.account(h.recipient),
            h.account(h.donor)
        ]
    );
    let result = h.send(wrap(h.withdraw_ix(100, 0)), &[]).unwrap();
    assert!(result
        .logs
        .iter()
        .any(|line| line == &format!("Program {TOKEN} invoke [3]")));
    assert_eq!(h.balance(h.custody), 0);
    assert_eq!(h.balance(h.recipient), 100);
    assert_eq!(h.account(h.vault), before[0]);
}
