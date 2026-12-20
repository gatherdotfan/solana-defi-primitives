//! Real-validator lifecycle checks. Accepts only a loopback port, never a cluster URL.
//! All signing keys are disposable and remain in memory. Uses no native processor.
use base64::{engine::general_purpose::STANDARD, Engine};
use serde_json::{json, Value};
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;
use solana_transaction::Transaction;
use solo_vault::{Error, State, LEN};
use solo_vault_tests::PROGRAM;
use std::{
    io::Write,
    path::PathBuf,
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
    fn balance(&self, key: Address) -> u64 {
        self.account(key)["lamports"].as_u64().unwrap_or(0)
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
struct Suite {
    rpc: Rpc,
    payer: Keypair,
    primary: Keypair,
    backup: Keypair,
    donor: Keypair,
    recipient: Address,
    reserve: u64,
    nonce: u64,
    records: Vec<Value>,
    report: PathBuf,
}
impl Suite {
    fn vault(&self, id: u64) -> Address {
        solo_vault::pda(&PROGRAM, self.recipient.as_array(), id)
            .unwrap()
            .0
    }
    fn create(&self, id: u64, backup: bool) -> Instruction {
        let mut data = vec![0];
        data.extend(id.to_le_bytes());
        data.push(backup as u8);
        let mut accounts = vec![
            AccountMeta::new(self.vault(id), false),
            AccountMeta::new_readonly(self.recipient, false),
            AccountMeta::new_readonly(self.primary.pubkey(), true),
            AccountMeta::new_readonly(solo_vault::SYSTEM, false),
        ];
        if backup {
            accounts.push(AccountMeta::new_readonly(self.backup.pubkey(), true));
        }
        Instruction {
            program_id: PROGRAM,
            accounts,
            data,
        }
    }
    fn withdraw(&self, id: u64, amount: u64, who: u8) -> Instruction {
        let authority = match who {
            0 => self.primary.pubkey(),
            1 => self.backup.pubkey(),
            _ => self.donor.pubkey(),
        };
        let mut data = vec![1];
        data.extend(amount.to_le_bytes());
        Instruction {
            program_id: PROGRAM,
            accounts: vec![
                AccountMeta::new(self.vault(id), false),
                AccountMeta::new(self.recipient, false),
                AccountMeta::new_readonly(authority, true),
            ],
            data,
        }
    }
    fn deposit(&self, id: u64, amount: u64) -> Instruction {
        solana_system_interface::instruction::transfer(
            &self.donor.pubkey(),
            &self.vault(id),
            amount,
        )
    }
    fn bytes(&self, id: u64) -> Vec<u8> {
        STANDARD
            .decode(
                self.rpc.account(self.vault(id))["data"][0]
                    .as_str()
                    .unwrap(),
            )
            .unwrap()
    }
    fn run(
        &mut self,
        name: &str,
        instructions: Vec<Instruction>,
        keys: &[u8],
        expected: Option<Error>,
    ) {
        self.nonce += 1;
        // Unique low compute-unit price prevents duplicate transaction signatures.
        let mut unique = vec![3];
        unique.extend(self.nonce.to_le_bytes());
        let mut all = vec![Instruction {
            program_id: "ComputeBudget111111111111111111111111111111"
                .parse()
                .unwrap(),
            accounts: vec![],
            data: unique,
        }];
        all.extend(instructions);
        let mut watched = vec![
            self.recipient,
            self.primary.pubkey(),
            self.backup.pubkey(),
            self.donor.pubkey(),
        ];
        for ix in &all {
            for a in &ix.accounts {
                if a.is_writable && a.pubkey != self.payer.pubkey() && !watched.contains(&a.pubkey)
                {
                    watched.push(a.pubkey);
                }
            }
        }
        let before: Vec<_> = watched.iter().map(|k| self.rpc.account(*k)).collect();
        let payer_before = self.rpc.balance(self.payer.pubkey());
        let blockhash = self
            .rpc
            .call("getLatestBlockhash", json!([{"commitment":"confirmed"}]))["value"]["blockhash"]
            .as_str()
            .unwrap()
            .parse()
            .unwrap();
        let mut signers = vec![&self.payer];
        for k in keys {
            signers.push(match k {
                0 => &self.primary,
                1 => &self.backup,
                _ => &self.donor,
            });
        }
        let tx = Transaction::new_signed_with_payer(
            &all,
            Some(&self.payer.pubkey()),
            &signers,
            blockhash,
        );
        let encoded = STANDARD.encode(bincode::serialize(&tx).unwrap());
        let simulation = self.rpc.call(
            "simulateTransaction",
            json!([encoded,{"encoding":"base64","sigVerify":true,"commitment":"confirmed"}]),
        )["value"]
            .clone();
        check_error(&simulation["err"], expected, name);
        // Submit expected failures too: evidence must come from the validator bank, not only simulation.
        let sig = self
            .rpc
            .call(
                "sendTransaction",
                json!([encoded,{"encoding":"base64","skipPreflight":true,"maxRetries":3}]),
            )
            .as_str()
            .unwrap()
            .to_owned();
        let status = self.rpc.confirmed(&sig);
        check_error(&status["err"], expected, name);
        let mut transaction = Value::Null;
        for _ in 0..50 {
            transaction=self.rpc.call("getTransaction",json!([sig,{"encoding":"json","commitment":"confirmed","maxSupportedTransactionVersion":0}]));
            if !transaction.is_null() {
                break;
            }
            sleep(Duration::from_millis(200));
        }
        assert!(
            !transaction.is_null(),
            "missing committed transaction metadata"
        );
        check_error(&transaction["meta"]["err"], expected, name);
        let fee = transaction["meta"]["fee"].as_u64().unwrap();
        assert_eq!(
            self.rpc.balance(self.payer.pubkey()),
            payer_before - fee,
            "separate fee payer"
        );
        if expected.is_some() {
            for (key, account) in watched.iter().zip(before) {
                assert_eq!(
                    self.rpc.account(*key),
                    account,
                    "{name}: failed transaction changed {key}"
                );
            }
        }
        println!("PASS {name}: {sig} (slot {}, fee {fee})", status["slot"]);
        self.records.push(json!({"name":name,"signature":sig,"slot":status["slot"],"expected_custom_error":expected.map(|e|e as u32),"simulation_error":simulation["err"],"meta":transaction["meta"]}));
        self.save(false);
    }
    fn save(&self, complete: bool) {
        std::fs::write(&self.report,serde_json::to_string_pretty(&json!({"complete":complete,"rpc":self.rpc.url,"program_id":PROGRAM.to_string(),"vault_reserve":self.reserve,"cases":self.records})).unwrap()).unwrap();
    }
    fn exact_withdraw(&mut self, name: &str, id: u64, amount: u64, who: u8) {
        let before = self.rpc.balance(self.vault(id));
        let recipient = self.rpc.balance(self.recipient);
        let bytes = self.bytes(id);
        self.run(name, vec![self.withdraw(id, amount, who)], &[who], None);
        assert_eq!(self.rpc.balance(self.vault(id)), before - amount);
        assert_eq!(self.rpc.balance(self.recipient), recipient + amount);
        assert_eq!(self.bytes(id), bytes);
        assert!(self.rpc.balance(self.vault(id)) >= self.reserve);
    }
}
fn check_error(value: &Value, expected: Option<Error>, name: &str) {
    match expected {
        None => assert!(value.is_null(), "{name}: {value}"),
        Some(e) => assert_eq!(
            value["InstructionError"][1]["Custom"].as_u64(),
            Some(e as u64),
            "{name}: {value}"
        ),
    }
}
fn main() {
    let args: Vec<_> = std::env::args().collect();
    if args.get(1).map(String::as_str) == Some("--program-id") {
        println!("{PROGRAM}");
        return;
    }
    assert_eq!(
        args.len(),
        4,
        "usage: local_validator LOOPBACK_PORT REPORT_JSON PROGRAM_SO"
    );
    let port: u16 = args[1].parse().expect("numeric loopback port required");
    let rpc = Rpc {
        url: format!("http://127.0.0.1:{port}"),
    };
    let account = rpc.account(PROGRAM);
    assert_eq!(account["executable"], true);
    // Immutable loader-v2 genesis account: compare all ELF bytes through RPC.
    assert_eq!(
        account["owner"],
        "BPFLoader2111111111111111111111111111111111"
    );
    let bytes = STANDARD
        .decode(account["data"][0].as_str().unwrap())
        .unwrap();
    let elf = std::fs::read(&args[3]).unwrap();
    assert!(
        bytes == elf,
        "validator must execute the exact supplied ELF"
    );
    println!(
        "Validator: {}; genesis: {}",
        rpc.call("getVersion", json!([])),
        rpc.call("getGenesisHash", json!([]))
    );
    let payer = Keypair::new();
    let primary = Keypair::new();
    let backup = Keypair::new();
    let donor = Keypair::new();
    let recipient = Keypair::new().pubkey();
    for key in [&payer, &primary, &backup, &donor] {
        rpc.fund(key.pubkey(), 1_000_000_000);
    }
    rpc.fund(recipient, rpc.rent(0));
    let reserve = rpc.rent(LEN);
    let mut s = Suite {
        rpc,
        payer,
        primary,
        backup,
        donor,
        recipient,
        reserve,
        nonce: 0,
        records: vec![],
        report: args[2].clone().into(),
    };
    s.run(
        "primary-only atomic prefund/create",
        vec![s.deposit(0, reserve + 1000), s.create(0, false)],
        &[2, 0],
        None,
    );
    assert_eq!(State::decode(&s.bytes(0)).unwrap().backup, None);
    s.run(
        "disabled backup rejected",
        vec![s.withdraw(0, 1, 1)],
        &[1],
        Some(Error::Unauthorized),
    );
    s.exact_withdraw("primary partial withdrawal", 0, 400, 0);
    s.exact_withdraw("primary full spendable withdrawal", 0, 600, 0);
    assert_eq!(s.rpc.balance(s.vault(0)), reserve);
    let donor_before = s.rpc.balance(s.donor.pubkey());
    let bytes = s.bytes(0);
    s.run(
        "third-party deposit after creation",
        vec![s.deposit(0, 200)],
        &[2],
        None,
    );
    assert_eq!(s.rpc.balance(s.donor.pubkey()), donor_before - 200);
    assert_eq!(s.bytes(0), bytes);
    s.exact_withdraw("primary withdraws third-party deposit", 0, 200, 0);
    s.run(
        "backup-enabled prefund",
        vec![s.deposit(1, reserve + 1000)],
        &[2],
        None,
    );
    for index in [2, 4] {
        let mut ix = s.create(1, true);
        ix.accounts[index].is_signer = false;
        s.run(
            if index == 2 {
                "missing primary at creation"
            } else {
                "missing backup at creation"
            },
            vec![ix],
            if index == 2 { &[1] } else { &[0] },
            Some(Error::MissingSignature),
        );
    }
    s.run(
        "backup-enabled creation",
        vec![s.create(1, true)],
        &[0, 1],
        None,
    );
    assert_eq!(
        State::decode(&s.bytes(1)).unwrap().backup,
        Some(s.backup.pubkey().to_bytes())
    );
    s.exact_withdraw("primary partial on backup vault", 1, 250, 0);
    s.exact_withdraw("backup partial withdrawal", 1, 250, 1);
    s.exact_withdraw("backup full spendable withdrawal", 1, 500, 1);
    assert_eq!(s.rpc.balance(s.vault(0)), reserve);
    assert_eq!(s.rpc.balance(s.vault(1)), reserve);
    for (name, amount, who, error) in [
        ("wrong authority", 1, 2, Error::Unauthorized),
        ("zero amount", 0, 0, Error::ZeroAmount),
        ("below reserve", 1, 1, Error::Reserve),
        (
            "subtraction underflow",
            u64::MAX,
            0,
            Error::InsufficientFunds,
        ),
    ] {
        s.run(name, vec![s.withdraw(1, amount, who)], &[who], Some(error));
    }
    let mut ix = s.withdraw(1, 1, 1);
    ix.accounts[2].is_signer = false;
    s.run(
        "missing withdrawal signature",
        vec![ix],
        &[],
        Some(Error::MissingSignature),
    );
    let mut ix = s.withdraw(1, 1, 0);
    ix.accounts[1].pubkey = s.donor.pubkey();
    s.run(
        "wrong recipient",
        vec![ix],
        &[0],
        Some(Error::InvalidRecipient),
    );
    let mut ix = s.withdraw(1, 1, 0);
    ix.accounts[1].pubkey = s.vault(1);
    s.run(
        "duplicate/self transfer",
        vec![ix],
        &[0],
        Some(Error::Duplicate),
    );
    for index in [0, 1] {
        let mut ix = s.withdraw(1, 1, 0);
        ix.accounts[index].is_writable = false;
        s.run(
            if index == 0 {
                "readonly vault"
            } else {
                "readonly recipient"
            },
            vec![ix],
            &[0],
            Some(Error::NotWritable),
        );
    }
    let mut ix = s.withdraw(1, 1, 0);
    ix.data.push(0);
    s.run(
        "trailing bytes",
        vec![ix],
        &[0],
        Some(Error::InvalidInstruction),
    );
    let mut ix = s.withdraw(1, 1, 0);
    ix.data = vec![1];
    s.run(
        "short payload",
        vec![ix],
        &[0],
        Some(Error::InvalidInstruction),
    );
    let mut ix = s.withdraw(1, 1, 0);
    ix.data = vec![255];
    s.run(
        "bad opcode",
        vec![ix],
        &[0],
        Some(Error::InvalidInstruction),
    );
    s.run(
        "reinitialization rejected",
        vec![s.create(1, true)],
        &[0, 1],
        Some(Error::AlreadyInitialized),
    );
    s.run(
        "insufficient prefund atomic rollback",
        vec![s.deposit(2, reserve - 1), s.create(2, false)],
        &[2, 0],
        Some(Error::Reserve),
    );
    assert!(s.rpc.account(s.vault(2)).is_null());
    let mut ix = s.create(2, false);
    ix.data[1..9].copy_from_slice(&3u64.to_le_bytes());
    s.run(
        "wrong PDA atomic rollback",
        vec![s.deposit(2, reserve), ix],
        &[2, 0],
        Some(Error::InvalidPda),
    );
    s.run(
        "post-creation failure rolls back both System CPIs",
        vec![
            s.deposit(2, reserve + 1),
            s.create(2, false),
            s.withdraw(2, 0, 0),
        ],
        &[2, 0],
        Some(Error::ZeroAmount),
    );
    assert!(s.rpc.account(s.vault(2)).is_null());
    s.run(
        "exact-reserve creation after rollback",
        vec![s.deposit(2, reserve), s.create(2, false)],
        &[2, 0],
        None,
    );
    assert_eq!(s.rpc.balance(s.vault(2)), reserve);
    s.save(true);
    println!("ALL {} REAL-VALIDATOR CASES PASSED", s.records.len());
}
