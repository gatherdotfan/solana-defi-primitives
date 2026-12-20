//! Real-validator lifecycle checks. Accepts only a loopback port, never a cluster URL.
//! All signing keys are disposable and remain in memory. Uses no native processor.
use base64::{engine::general_purpose::STANDARD, Engine};
use serde_json::{json, Value};
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;
use solana_transaction::Transaction;
use solo_spl_vault::{LEN, SYSTEM, TOKEN};
use solo_spl_vault_tests::PROGRAM;
use std::{
    io::Write,
    process::{Command, Stdio},
    thread::sleep,
    time::Duration,
};

struct Rpc {
    url: String,
}
impl Rpc {
    fn call(&self, method: &str, params: Value) -> Value {
        let mut child = Command::new("curl")
            .args([
                "--silent",
                "--show-error",
                "--fail",
                "--noproxy",
                "*",
                "--connect-timeout",
                "3",
                "--max-time",
                "10",
                "-H",
                "Content-Type: application/json",
                "--data-binary",
                "@-",
                &self.url,
            ])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .expect("curl required");
        child
            .stdin
            .take()
            .unwrap()
            .write_all(
                json!({"jsonrpc":"2.0","id":1,"method":method,"params":params})
                    .to_string()
                    .as_bytes(),
            )
            .unwrap();
        let output = child.wait_with_output().unwrap();
        assert!(output.status.success(), "RPC transport failed: {method}");
        let response: Value = serde_json::from_slice(&output.stdout).unwrap();
        assert!(response.get("error").is_none(), "{method}: {response}");
        response["result"].clone()
    }
    fn account(&self, key: Address) -> Value {
        self.call(
            "getAccountInfo",
            json!([key.to_string(),{"encoding":"base64","commitment":"confirmed"}]),
        )["value"]
            .clone()
    }
    fn confirmed(&self, signature: &str) -> Value {
        for _ in 0..150 {
            let status = self.call(
                "getSignatureStatuses",
                json!([[signature],{"searchTransactionHistory":true}]),
            )["value"][0]
                .clone();
            if ["confirmed", "finalized"]
                .contains(&status["confirmationStatus"].as_str().unwrap_or(""))
            {
                return status;
            }
            sleep(Duration::from_millis(200));
        }
        panic!("transaction confirmation timed out: {signature}");
    }
    fn fund(&self, key: Address, amount: u64) {
        let sig = self.call("requestAirdrop", json!([key.to_string(), amount]));
        assert!(self.confirmed(sig.as_str().unwrap())["err"].is_null());
    }
    fn rent(&self, size: usize) -> u64 {
        self.call(
            "getMinimumBalanceForRentExemption",
            json!([size,{"commitment":"confirmed"}]),
        )
        .as_u64()
        .unwrap()
    }
}
fn send(rpc: &Rpc, payer: &Keypair, ix: Vec<Instruction>, extra: &[&Keypair], fail: bool) -> Value {
    let result = rpc.call("getLatestBlockhash", json!([{"commitment":"confirmed"}]));
    let mut keys = vec![payer];
    keys.extend_from_slice(extra);
    let tx = Transaction::new_signed_with_payer(
        &ix,
        Some(&payer.pubkey()),
        &keys,
        result["value"]["blockhash"]
            .as_str()
            .unwrap()
            .parse()
            .unwrap(),
    );
    let signature=rpc.call("sendTransaction",json!([STANDARD.encode(bincode::serialize(&tx).unwrap()),{"encoding":"base64","skipPreflight":true}]));
    let status = rpc.confirmed(signature.as_str().unwrap());
    println!("signature={} status={}", signature, status);
    assert_eq!(!status["err"].is_null(), fail);
    status["err"].clone()
}
fn token_ix(tag: u8, accounts: Vec<AccountMeta>, tail: Vec<u8>) -> Instruction {
    let mut data = vec![tag];
    data.extend(tail);
    Instruction {
        program_id: TOKEN,
        accounts,
        data,
    }
}
fn bytes(rpc: &Rpc, key: Address) -> Vec<u8> {
    STANDARD
        .decode(rpc.account(key)["data"][0].as_str().unwrap())
        .unwrap()
}
fn amount(rpc: &Rpc, key: Address) -> u64 {
    u64::from_le_bytes(bytes(rpc, key)[64..72].try_into().unwrap())
}
fn main() {
    let arg = std::env::args().nth(1).unwrap();
    if arg == "--program-id" {
        println!("{PROGRAM}");
        return;
    }
    let port: u16 = arg.parse().unwrap();
    assert!(port >= 1024);
    let rpc = Rpc {
        url: format!("http://127.0.0.1:{port}"),
    };
    let elf_path = std::env::args().nth(3).unwrap();
    let loaded = rpc.account(PROGRAM);
    assert_eq!(loaded["executable"], true);
    assert_eq!(
        loaded["owner"],
        "BPFLoader2111111111111111111111111111111111"
    );
    assert_eq!(bytes(&rpc, PROGRAM), std::fs::read(elf_path).unwrap());
    let token_path = std::env::var("AUDIT_CLASSIC_TOKEN_SO").unwrap();
    assert_eq!(rpc.account(TOKEN)["executable"], true);
    let token_account = rpc.account(TOKEN);
    let token_data = bytes(&rpc, TOKEN);
    let token_elf = if token_account["owner"] == "BPFLoaderUpgradeab1e11111111111111111111111" {
        assert_eq!(&token_data[..4], &[2, 0, 0, 0]);
        let programdata = Address::new_from_array(token_data[4..36].try_into().unwrap());
        let data = bytes(&rpc, programdata);
        assert_eq!(&data[..4], &[3, 0, 0, 0]);
        println!(
            "Token uses upgradeable loader; programdata={} authority_option={}",
            programdata, data[12]
        );
        data[45..].to_vec()
    } else {
        token_data
    };
    assert!(
        token_elf == std::fs::read(token_path).unwrap(),
        "RPC Token ELF differs from pinned classic fixture"
    );
    println!("RPC vault and classic Token executable bytes match pinned local ELFs");
    let payer = Keypair::new();
    let primary = Keypair::new();
    let backup = Keypair::new();
    let owner = Keypair::new();
    let mint = Keypair::new();
    let recipient = Keypair::new();
    let custody = Keypair::new();
    let donor = Keypair::new();
    rpc.fund(payer.pubkey(), 5_000_000_000);
    let vault = solo_spl_vault::pda(
        &PROGRAM,
        recipient.pubkey().as_array(),
        mint.pubkey().as_array(),
        0,
    )
    .unwrap()
    .0;
    let allocate = |key: Address, size| {
        solana_system_interface::instruction::create_account(
            &payer.pubkey(),
            &key,
            rpc.rent(size),
            size as u64,
            &TOKEN,
        )
    };
    let mut mint_tail = vec![6];
    mint_tail.extend(payer.pubkey().as_ref());
    mint_tail.push(1);
    mint_tail.extend(payer.pubkey().as_ref());
    send(
        &rpc,
        &payer,
        vec![
            allocate(mint.pubkey(), 82),
            token_ix(20, vec![AccountMeta::new(mint.pubkey(), false)], mint_tail),
        ],
        &[&mint],
        false,
    );
    for (key, authority) in [
        (&recipient, owner.pubkey()),
        (&custody, vault),
        (&donor, payer.pubkey()),
    ] {
        send(
            &rpc,
            &payer,
            vec![
                allocate(key.pubkey(), 165),
                token_ix(
                    18,
                    vec![
                        AccountMeta::new(key.pubkey(), false),
                        AccountMeta::new_readonly(mint.pubkey(), false),
                    ],
                    authority.as_ref().to_vec(),
                ),
            ],
            &[key],
            false,
        );
    }
    send(
        &rpc,
        &payer,
        vec![token_ix(
            7,
            vec![
                AccountMeta::new(mint.pubkey(), false),
                AccountMeta::new(donor.pubkey(), false),
                AccountMeta::new_readonly(payer.pubkey(), true),
            ],
            100u64.to_le_bytes().to_vec(),
        )],
        &[],
        false,
    );
    let mut create = vec![0];
    create.extend(0u64.to_le_bytes());
    create.push(1);
    send(
        &rpc,
        &payer,
        vec![
            solana_system_interface::instruction::transfer(&payer.pubkey(), &vault, rpc.rent(LEN)),
            Instruction {
                program_id: PROGRAM,
                accounts: vec![
                    AccountMeta::new(vault, false),
                    AccountMeta::new_readonly(recipient.pubkey(), false),
                    AccountMeta::new_readonly(mint.pubkey(), false),
                    AccountMeta::new_readonly(custody.pubkey(), false),
                    AccountMeta::new_readonly(primary.pubkey(), true),
                    AccountMeta::new_readonly(TOKEN, false),
                    AccountMeta::new_readonly(SYSTEM, false),
                    AccountMeta::new_readonly(backup.pubkey(), true),
                ],
                data: create,
            },
        ],
        &[&primary, &backup],
        false,
    );
    let state = bytes(&rpc, vault);
    assert_eq!(state.len(), solo_spl_vault::LEN);
    let mut transfer = 100u64.to_le_bytes().to_vec();
    transfer.push(6);
    send(
        &rpc,
        &payer,
        vec![token_ix(
            12,
            vec![
                AccountMeta::new(donor.pubkey(), false),
                AccountMeta::new_readonly(mint.pubkey(), false),
                AccountMeta::new(custody.pubkey(), false),
                AccountMeta::new_readonly(payer.pubkey(), true),
            ],
            transfer,
        )],
        &[],
        false,
    );
    let withdraw = |n: u64, key: Address| {
        let mut data = vec![1];
        data.extend(n.to_le_bytes());
        Instruction {
            program_id: PROGRAM,
            accounts: vec![
                AccountMeta::new_readonly(vault, false),
                AccountMeta::new(recipient.pubkey(), false),
                AccountMeta::new_readonly(mint.pubkey(), false),
                AccountMeta::new(custody.pubkey(), false),
                AccountMeta::new_readonly(key, true),
                AccountMeta::new_readonly(TOKEN, false),
            ],
            data,
        }
    };
    // Full account snapshots exclude only the fee payer, whose fees are expected.
    let snapshot = || {
        [vault, custody.pubkey(), recipient.pubkey(), donor.pubkey()].map(|key| rpc.account(key))
    };
    for (n, key, extra) in [
        (1, payer.pubkey(), None),
        (0, primary.pubkey(), Some(&primary)),
        (101, primary.pubkey(), Some(&primary)),
    ] {
        let keys = extra.into_iter().collect::<Vec<_>>();
        let before = snapshot();
        let error = send(&rpc, &payer, vec![withdraw(n, key)], &keys, true);
        assert_eq!(snapshot(), before);
        assert_eq!(
            error,
            json!({"InstructionError":[0,{"Custom":if n==0 {16} else if n==101 {19} else {15}}]})
        );
        assert_eq!(bytes(&rpc, vault), state);
        assert_eq!(amount(&rpc, custody.pubkey()), 100);
        assert_eq!(amount(&rpc, recipient.pubkey()), 0);
    }
    assert_eq!(
        solo_spl_vault::State::decode(&state)
            .unwrap()
            .recipient_owner,
        owner.pubkey().to_bytes()
    );
    let set_owner = |current: Address, new: Address| {
        let mut tail = vec![2, 1];
        tail.extend(new.as_ref());
        token_ix(
            6,
            vec![
                AccountMeta::new(recipient.pubkey(), false),
                AccountMeta::new_readonly(current, true),
            ],
            tail,
        )
    };
    // Ownership change and rejected withdrawal in one transaction must both roll back.
    let original_recipient = bytes(&rpc, recipient.pubkey());
    let before = snapshot();
    let error = send(
        &rpc,
        &payer,
        vec![
            set_owner(owner.pubkey(), primary.pubkey()),
            withdraw(1, primary.pubkey()),
        ],
        &[&owner, &primary],
        true,
    );
    assert_eq!(snapshot(), before);
    assert_eq!(error, json!({"InstructionError":[1,{"Custom":21}]}));
    assert_eq!(bytes(&rpc, recipient.pubkey()), original_recipient);
    send(
        &rpc,
        &payer,
        vec![set_owner(owner.pubkey(), primary.pubkey())],
        &[&owner],
        false,
    );
    let changed_recipient = bytes(&rpc, recipient.pubkey());
    for key in [&primary, &backup] {
        let before = snapshot();
        let error = send(&rpc, &payer, vec![withdraw(1, key.pubkey())], &[key], true);
        assert_eq!(snapshot(), before);
        assert_eq!(error, json!({"InstructionError":[0,{"Custom":21}]}));
        assert_eq!(bytes(&rpc, vault), state);
        assert_eq!(bytes(&rpc, recipient.pubkey()), changed_recipient);
        assert_eq!(amount(&rpc, custody.pubkey()), 100);
    }
    send(
        &rpc,
        &payer,
        vec![set_owner(primary.pubkey(), owner.pubkey())],
        &[&primary],
        false,
    );
    assert_eq!(bytes(&rpc, recipient.pubkey()), original_recipient);
    let before = snapshot();
    let rollback_error = send(
        &rpc,
        &payer,
        vec![
            withdraw(40, primary.pubkey()),
            withdraw(61, primary.pubkey()),
        ],
        &[&primary],
        true,
    );
    assert_eq!(snapshot(), before);
    assert_eq!(amount(&rpc, custody.pubkey()), 100);
    assert_eq!(amount(&rpc, recipient.pubkey()), 0);
    assert_eq!(
        rollback_error,
        json!({"InstructionError":[1,{"Custom":19}]})
    );
    assert_eq!(bytes(&rpc, vault), state);
    let frozen = |tag| {
        token_ix(
            tag,
            vec![
                AccountMeta::new(custody.pubkey(), false),
                AccountMeta::new_readonly(mint.pubkey(), false),
                AccountMeta::new_readonly(payer.pubkey(), true),
            ],
            vec![],
        )
    };
    send(&rpc, &payer, vec![frozen(10)], &[], false);
    let before = snapshot();
    let error = send(
        &rpc,
        &payer,
        vec![withdraw(2, primary.pubkey())],
        &[&primary],
        true,
    );
    assert_eq!(snapshot(), before);
    assert_eq!(error, json!({"InstructionError":[0,{"Custom":10}]}));
    send(&rpc, &payer, vec![frozen(11)], &[], false);
    send(
        &rpc,
        &payer,
        vec![withdraw(40, primary.pubkey())],
        &[&primary],
        false,
    );
    send(
        &rpc,
        &payer,
        vec![withdraw(60, backup.pubkey())],
        &[&backup],
        false,
    );
    assert_eq!(amount(&rpc, custody.pubkey()), 0);
    assert_eq!(amount(&rpc, recipient.pubkey()), 100);
    assert_eq!(amount(&rpc, donor.pubkey()), 0);
    assert_eq!(bytes(&rpc, vault), state);
    println!("PASS local validator lifecycle, confirmed failures, rollback, recipient owner confinement/restoration, freeze/thaw, full withdrawal, immutable state");
}
