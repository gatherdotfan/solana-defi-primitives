//! Local integration with the production-feature Squads V4 program built from
//! revision 3a39735d0c56249bf2ce4b16b3229d7be87ad55f. Set SQUADS_V4_ELF to that ELF.
//! Only Squads' global ProgramConfig is a local genesis fixture, because its
//! one-time initializer is restricted to the Squads team's production key.
//! Multisig, configuration transaction, proposal and vault transaction accounts
//! are all created and updated by actual signed Squads instructions. Signature
//! verification remains enabled. Transactions are sent only to a disposable loopback validator.

mod rpc;
use rpc::LocalValidator as LiteSVM;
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

// Anchor discriminators: first eight bytes of SHA-256("global:<instruction>").
const CREATE_MULTISIG: [u8; 8] = [50, 221, 199, 93, 40, 245, 139, 233];
const CREATE_CONFIG_TX: [u8; 8] = [155, 236, 87, 228, 137, 75, 81, 39];
const CREATE_PROPOSAL: [u8; 8] = [220, 60, 73, 224, 30, 108, 79, 159];
const APPROVE_PROPOSAL: [u8; 8] = [144, 37, 164, 136, 188, 216, 42, 248];
const EXECUTE_CONFIG_TX: [u8; 8] = [114, 146, 244, 189, 252, 140, 36, 40];
const CREATE_VAULT_TX: [u8; 8] = [48, 250, 78, 168, 208, 226, 218, 211];
const EXECUTE_VAULT_TX: [u8; 8] = [194, 8, 161, 87, 153, 164, 25, 171];

fn send(svm: &mut LiteSVM, payer: &Keypair, instructions: &[Instruction], others: &[&Keypair]) {
    svm.expire_blockhash();
    let mut signers = vec![payer];
    signers.extend_from_slice(others);
    let transaction = Transaction::new(
        signers.as_slice(),
        Message::new(instructions, Some(&payer.pubkey())),
        svm.latest_blockhash(),
    );
    let result = svm.send_transaction(transaction);
    if let Err(error) = &result {
        panic!("real-program transaction failed: {error:#?}");
    }
}

fn transfer(from: Address, to: Address, amount: u64) -> Instruction {
    let mut data = 2_u32.to_le_bytes().to_vec();
    data.extend_from_slice(&amount.to_le_bytes());
    Instruction {
        program_id: SYSTEM,
        accounts: vec![AccountMeta::new(from, true), AccountMeta::new(to, false)],
        data,
    }
}

fn transaction_address(multisig: Address, index: u64) -> Address {
    Address::find_program_address(
        &[
            b"multisig",
            multisig.as_ref(),
            b"transaction",
            &index.to_le_bytes(),
        ],
        &SQUADS,
    )
    .0
}

fn proposal_address(multisig: Address, index: u64) -> Address {
    Address::find_program_address(
        &[
            b"multisig",
            multisig.as_ref(),
            b"transaction",
            &index.to_le_bytes(),
            b"proposal",
        ],
        &SQUADS,
    )
    .0
}

fn propose_and_approve(
    svm: &mut LiteSVM,
    payer: &Keypair,
    keys: &[Keypair],
    multisig: Address,
    index: u64,
) -> Address {
    let proposal = proposal_address(multisig, index);
    let mut data = CREATE_PROPOSAL.to_vec();
    data.extend_from_slice(&index.to_le_bytes());
    data.push(0); // Active, not Draft.
    let create = Instruction {
        program_id: SQUADS,
        accounts: vec![
            AccountMeta::new_readonly(multisig, false),
            AccountMeta::new(proposal, false),
            AccountMeta::new_readonly(keys[0].pubkey(), true),
            AccountMeta::new(payer.pubkey(), true),
            AccountMeta::new_readonly(SYSTEM, false),
        ],
        data,
    };
    send(svm, payer, &[create], &[&keys[0]]);
    for (number, key) in keys.iter().take(2).enumerate() {
        let mut data = APPROVE_PROPOSAL.to_vec();
        data.push(0); // No memo.
        let approve = Instruction {
            program_id: SQUADS,
            accounts: vec![
                AccountMeta::new_readonly(multisig, false),
                AccountMeta::new(key.pubkey(), true),
                AccountMeta::new(proposal, false),
            ],
            data,
        };
        send(svm, payer, &[approve], &[key]);
        // Borsh ProposalStatus: Active=1, Approved=3. One vote is insufficient.
        assert_eq!(
            svm.get_account(&proposal).unwrap().data[48],
            if number == 0 { 1 } else { 3 }
        );
    }
    proposal
}

#[test]
fn real_existing_squads_creates_vault_receives_withdrawals_and_spends_with_two_votes() {
    let squads_path = std::env::var_os("SQUADS_V4_ELF")
        .expect("SQUADS_V4_ELF must name the pinned-source production-feature Squads ELF");
    let vault_path = std::env::var_os("VAULT_V1_ELF")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| {
            std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../build/vault-v1.so")
        });
    let mut svm = LiteSVM::new();
    svm.add_program_from_file(SQUADS, std::path::PathBuf::from(squads_path))
        .expect("load real Squads ELF");
    let program = Address::new_unique();
    svm.add_program_from_file(program, vault_path)
        .expect("load exact Vault ELF");
    let payer = Keypair::new();
    let create_key = Keypair::new();
    let mut keys = vec![Keypair::new(), Keypair::new(), Keypair::new()];
    keys.sort_by_key(|key| key.pubkey().to_bytes());
    svm.airdrop(&payer.pubkey(), 100_000_000_000).unwrap();
    for key in keys.iter().chain(std::iter::once(&create_key)) {
        svm.airdrop(&key.pubkey(), 10_000_000).unwrap();
    }

    // Only the pre-existing global config is installed as local genesis state.
    let config = Address::find_program_address(&[b"multisig", b"program_config"], &SQUADS).0;
    let mut config_data = vec![0_u8; 144];
    // SHA-256("account:ProgramConfig")[0..8].
    config_data[..8].copy_from_slice(&[196, 210, 90, 231, 144, 149, 140, 63]);
    config_data[8..40].copy_from_slice(payer.pubkey().as_ref());
    config_data[48..80].copy_from_slice(payer.pubkey().as_ref());
    svm.set_account(
        config,
        Account {
            lamports: svm.minimum_balance_for_rent_exemption(config_data.len()),
            data: config_data,
            owner: SQUADS,
            executable: false,
            rent_epoch: 0,
        },
    )
    .unwrap();

    let multisig = Address::find_program_address(
        &[b"multisig", b"multisig", create_key.pubkey().as_ref()],
        &SQUADS,
    )
    .0;
    let custody =
        Address::find_program_address(&[b"multisig", multisig.as_ref(), b"vault", &[0]], &SQUADS).0;
    let (vault, bump) = Address::find_program_address(&[b"vault-v1", custody.as_ref()], &program);

    let mut data = CREATE_MULTISIG.to_vec();
    data.push(0); // No external configuration authority.
    data.extend_from_slice(&2_u16.to_le_bytes());
    data.extend_from_slice(&3_u32.to_le_bytes());
    // Split roles: every two-member pair can initiate, vote and execute.
    for (key, mask) in keys.iter().zip([3_u8, 6, 7]) {
        data.extend_from_slice(key.pubkey().as_ref());
        data.push(mask);
    }
    data.extend_from_slice(&0_u32.to_le_bytes()); // No time lock.
    data.push(0); // No rent collector.
    data.push(0); // No memo.
    let create = Instruction {
        program_id: SQUADS,
        accounts: vec![
            AccountMeta::new_readonly(config, false),
            AccountMeta::new(payer.pubkey(), false),
            AccountMeta::new(multisig, false),
            AccountMeta::new_readonly(create_key.pubkey(), true),
            AccountMeta::new(payer.pubkey(), true),
            AccountMeta::new_readonly(SYSTEM, false),
        ],
        data,
    };
    send(&mut svm, &payer, &[create], &[&create_key]);
    let original_multisig = svm.get_account(&multisig).unwrap();
    assert_eq!(original_multisig.owner, SQUADS);
    assert_eq!(&original_multisig.data[72..74], &2_u16.to_le_bytes());

    // Complete unrelated real Squads activity BEFORE Vault creation. This is
    // intentionally an existing multisig with nonzero transaction/stale indices.
    let config_tx = transaction_address(multisig, 1);
    let mut data = CREATE_CONFIG_TX.to_vec();
    data.extend_from_slice(&1_u32.to_le_bytes()); // One ConfigAction.
    data.push(3); // SetTimeLock.
    data.extend_from_slice(&0_u32.to_le_bytes());
    data.push(0); // No memo.
    let create_config = Instruction {
        program_id: SQUADS,
        accounts: vec![
            AccountMeta::new(multisig, false),
            AccountMeta::new(config_tx, false),
            AccountMeta::new_readonly(keys[0].pubkey(), true),
            AccountMeta::new(payer.pubkey(), true),
            AccountMeta::new_readonly(SYSTEM, false),
        ],
        data,
    };
    send(&mut svm, &payer, &[create_config], &[&keys[0]]);
    let proposal = propose_and_approve(&mut svm, &payer, &keys, multisig, 1);
    let execute_config = Instruction {
        program_id: SQUADS,
        accounts: vec![
            AccountMeta::new(multisig, false),
            AccountMeta::new_readonly(keys[1].pubkey(), true),
            AccountMeta::new(proposal, false),
            AccountMeta::new_readonly(config_tx, false),
            AccountMeta::new(payer.pubkey(), true),
            AccountMeta::new_readonly(SYSTEM, false),
        ],
        data: EXECUTE_CONFIG_TX.to_vec(),
    };
    send(&mut svm, &payer, &[execute_config], &[&keys[1]]);
    let existing = svm.get_account(&multisig).unwrap();
    assert_eq!(&existing.data[78..86], &1_u64.to_le_bytes());
    assert_eq!(&existing.data[86..94], &1_u64.to_le_bytes());
    assert_eq!(svm.get_account(&proposal).unwrap().data[48], 5); // Executed.

    let reserve = svm.minimum_balance_for_rent_exemption(STATE_SIZE).max(1);
    let capital = 10_000_000_u64;
    let create_vault = Instruction {
        program_id: program,
        accounts: vec![
            AccountMeta::new(vault, false),
            AccountMeta::new_readonly(custody, false),
            AccountMeta::new_readonly(multisig, false),
            AccountMeta::new_readonly(keys[0].pubkey(), true),
            AccountMeta::new_readonly(keys[1].pubkey(), true),
            AccountMeta::new_readonly(keys[2].pubkey(), true),
            AccountMeta::new_readonly(SYSTEM, false),
            AccountMeta::new_readonly(INSTRUCTIONS, false),
        ],
        data: vec![0, 0],
    };
    send(
        &mut svm,
        &payer,
        &[
            transfer(payer.pubkey(), custody, 1_000_000),
            transfer(payer.pubkey(), vault, reserve + capital),
            create_vault.clone(),
        ],
        &[&keys[0], &keys[1], &keys[2]],
    );
    let initialized = svm.get_account(&vault).unwrap();
    assert_eq!(initialized.owner, program);
    assert_eq!(initialized.data.len(), STATE_SIZE);
    assert_eq!(&initialized.data[..8], &MAGIC.to_le_bytes());
    assert_eq!(&initialized.data[104..136], custody.as_ref());
    assert_eq!(initialized.data[136], bump);
    for (index, key) in keys.iter().enumerate() {
        assert_eq!(
            &initialized.data[8 + 32 * index..40 + 32 * index],
            key.pubkey().as_ref()
        );
    }
    assert_eq!(svm.get_account(&multisig).unwrap(), existing);

    svm.check_rejections(
        &payer,
        &keys,
        program,
        vault,
        custody,
        multisig,
        &create_vault,
    );

    // An original key without Squads Execute permission can still return SOL
    // to the fixed recipient, and cannot choose an external recipient here.
    let custody_before = svm.get_account(&custody).unwrap().lamports;
    for amount in [1_234_567_u64, capital - 1_234_567] {
        let mut data = vec![1];
        data.extend_from_slice(&amount.to_le_bytes());
        let withdraw = Instruction {
            program_id: program,
            accounts: vec![
                AccountMeta::new_readonly(keys[0].pubkey(), true),
                AccountMeta::new(vault, false),
                AccountMeta::new(custody, false),
            ],
            data,
        };
        send(&mut svm, &payer, &[withdraw], &[&keys[0]]);
        assert_eq!(svm.get_account(&vault).unwrap().data, initialized.data);
    }
    assert_eq!(svm.get_account(&vault).unwrap().lamports, reserve);
    assert_eq!(
        svm.get_account(&custody).unwrap().lamports,
        custody_before + capital
    );

    let replenishment = 2_000_000;
    send(
        &mut svm,
        &payer,
        &[transfer(payer.pubkey(), vault, replenishment)],
        &[],
    );
    for (key, amount) in [
        (&keys[1], 500_000_u64),
        (&keys[2], 1_500_000),
        (&keys[0], 0),
    ] {
        let mut data = vec![1];
        data.extend_from_slice(&amount.to_le_bytes());
        let withdraw = Instruction {
            program_id: program,
            accounts: vec![
                AccountMeta::new_readonly(key.pubkey(), true),
                AccountMeta::new(vault, false),
                AccountMeta::new(custody, false),
            ],
            data,
        };
        let before = svm.get_account(&vault).unwrap().lamports;
        let recipient_before = svm.get_account(&custody).unwrap().lamports;
        send(&mut svm, &payer, &[withdraw], &[key]);
        assert_eq!(svm.get_account(&vault).unwrap().lamports, before - amount);
        assert_eq!(
            svm.get_account(&custody).unwrap().lamports,
            recipient_before + amount
        );
        assert_eq!(svm.get_account(&vault).unwrap().data, initialized.data);
    }
    assert_eq!(svm.get_account(&vault).unwrap().lamports, reserve);

    // Actual Squads signing and System CPI prove the recorded recipient is the
    // operational custody PDA, not merely an address derived by this test.
    let destination = Keypair::new().pubkey();
    let spend = 1_000_000_u64;
    let system_transfer = transfer(custody, destination, spend);
    let mut message = vec![1, 1, 1, 3]; // Header + u8 account-key count.
    for key in [custody, destination, SYSTEM] {
        message.extend_from_slice(key.as_ref());
    }
    message.push(1); // One compiled instruction.
    message.extend_from_slice(&[2, 2, 0, 1]); // Program index, account count, indices.
    message.extend_from_slice(&(system_transfer.data.len() as u16).to_le_bytes());
    message.extend_from_slice(&system_transfer.data);
    message.push(0); // No address-table lookups.
    let mut data = CREATE_VAULT_TX.to_vec();
    data.extend_from_slice(&[0, 0]); // Custody index, ephemeral signer count.
    data.extend_from_slice(&(message.len() as u32).to_le_bytes());
    data.extend_from_slice(&message);
    data.push(0); // No memo.
    let spending_tx = transaction_address(multisig, 2);
    let create_spending = Instruction {
        program_id: SQUADS,
        accounts: vec![
            AccountMeta::new(multisig, false),
            AccountMeta::new(spending_tx, false),
            AccountMeta::new_readonly(keys[0].pubkey(), true),
            AccountMeta::new(payer.pubkey(), true),
            AccountMeta::new_readonly(SYSTEM, false),
        ],
        data,
    };
    send(&mut svm, &payer, &[create_spending], &[&keys[0]]);
    let spending_proposal = propose_and_approve(&mut svm, &payer, &keys, multisig, 2);
    let execute_spending = Instruction {
        program_id: SQUADS,
        accounts: vec![
            AccountMeta::new_readonly(multisig, false),
            AccountMeta::new(spending_proposal, false),
            AccountMeta::new_readonly(spending_tx, false),
            AccountMeta::new_readonly(keys[1].pubkey(), true),
            AccountMeta::new(custody, false),
            AccountMeta::new(destination, false),
            AccountMeta::new_readonly(SYSTEM, false),
        ],
        data: EXECUTE_VAULT_TX.to_vec(),
    };
    send(&mut svm, &payer, &[execute_spending], &[&keys[1]]);
    assert_eq!(svm.get_account(&destination).unwrap().lamports, spend);
    assert_eq!(
        svm.get_account(&custody).unwrap().lamports,
        custody_before + capital + replenishment - spend
    );
    assert_eq!(
        svm.get_account(&vault).unwrap(),
        Account {
            lamports: reserve,
            ..initialized.clone()
        }
    );
    assert_eq!(svm.get_account(&spending_proposal).unwrap().data[48], 5);

    // A real inbound CPI forwards an original ordinary transaction signer.
    // The failed enclosing transaction must roll back both programs' changes.
    let nested_amount = 1_000_000_u64;
    send(
        &mut svm,
        &payer,
        &[transfer(payer.pubkey(), vault, nested_amount)],
        &[],
    );
    let mut withdrawal_data = vec![1];
    withdrawal_data.extend_from_slice(&nested_amount.to_le_bytes());
    let mut nested_message = vec![1, 0, 2, 4];
    for key in [keys[1].pubkey(), vault, custody, program] {
        nested_message.extend_from_slice(key.as_ref());
    }
    nested_message.push(1);
    nested_message.extend_from_slice(&[3, 3, 0, 1, 2]);
    nested_message.extend_from_slice(&(withdrawal_data.len() as u16).to_le_bytes());
    nested_message.extend_from_slice(&withdrawal_data);
    nested_message.push(0);
    let nested_transaction = transaction_address(multisig, 3);
    let mut data = CREATE_VAULT_TX.to_vec();
    data.extend_from_slice(&[0, 0]);
    data.extend_from_slice(&(nested_message.len() as u32).to_le_bytes());
    data.extend_from_slice(&nested_message);
    data.push(0);
    let prepare_nested = Instruction {
        program_id: SQUADS,
        accounts: vec![
            AccountMeta::new(multisig, false),
            AccountMeta::new(nested_transaction, false),
            AccountMeta::new_readonly(keys[0].pubkey(), true),
            AccountMeta::new(payer.pubkey(), true),
            AccountMeta::new_readonly(SYSTEM, false),
        ],
        data,
    };
    send(&mut svm, &payer, &[prepare_nested], &[&keys[0]]);
    let nested_proposal = propose_and_approve(&mut svm, &payer, &keys, multisig, 3);
    let execute_nested = Instruction {
        program_id: SQUADS,
        accounts: vec![
            AccountMeta::new_readonly(multisig, false),
            AccountMeta::new(nested_proposal, false),
            AccountMeta::new_readonly(nested_transaction, false),
            AccountMeta::new_readonly(keys[1].pubkey(), true),
            AccountMeta::new_readonly(keys[1].pubkey(), true),
            AccountMeta::new(vault, false),
            AccountMeta::new(custody, false),
            AccountMeta::new_readonly(program, false),
        ],
        data: EXECUTE_VAULT_TX.to_vec(),
    };
    svm.check_nested_rollback(
        &payer,
        &keys[1],
        program,
        vault,
        custody,
        multisig,
        nested_proposal,
        &execute_nested,
    );
    send(&mut svm, &payer, &[execute_nested], &[&keys[1]]);
    assert_eq!(svm.get_account(&vault).unwrap().lamports, reserve);
    assert_eq!(svm.get_account(&vault).unwrap().data, initialized.data);
    assert_eq!(
        svm.get_account(&custody).unwrap().lamports,
        custody_before + capital + replenishment + nested_amount - spend
    );
    assert_eq!(svm.get_account(&nested_proposal).unwrap().data[48], 5);
    svm.record_final(&[vault, custody, multisig, destination, spending_proposal]);
}
