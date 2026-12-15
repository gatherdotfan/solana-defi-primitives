//! Disposable Agave validator adapter. No user wallet or remote RPC is used.
use base64::{engine::general_purpose::STANDARD, Engine};
use serde_json::{json, Value};
use solana_account::Account;
use solana_address::Address;
use solana_hash::Hash;
use solana_keypair::Keypair;
use solana_signer::Signer;
use solana_transaction::Transaction;
use std::{
    cell::RefCell,
    fs::{self, File},
    io::Write,
    path::{Path, PathBuf},
    process::{Child, Command, Stdio},
    str::FromStr,
    thread::sleep,
    time::{Duration, Instant},
};

pub struct LocalValidator {
    directory: PathBuf,
    rpc: String,
    port: u16,
    programs: Vec<(Address, PathBuf)>,
    accounts: Vec<Address>,
    child: RefCell<Option<Child>>,
    last_hash: RefCell<Option<Hash>>,
    transactions: RefCell<Vec<Value>>,
}

impl LocalValidator {
    pub fn new() -> Self {
        let directory = PathBuf::from(
            std::env::var_os("VAULT_LOCAL_EVIDENCE")
                .expect("set VAULT_LOCAL_EVIDENCE to a NEW directory"),
        );
        fs::create_dir(&directory).expect("evidence directory must not already exist");
        let port = std::env::var("VAULT_LOCAL_PORT")
            .unwrap_or_else(|_| "18899".into())
            .parse::<u16>()
            .expect("local RPC port");
        assert!((1024..65000).contains(&port));
        for p in [port, port + 1, port + 2, port + 3] {
            std::net::TcpListener::bind(("127.0.0.1", p)).expect("local port already in use");
        }
        Self {
            directory,
            rpc: format!("http://127.0.0.1:{port}"),
            port,
            programs: vec![],
            accounts: vec![],
            child: RefCell::new(None),
            last_hash: RefCell::new(None),
            transactions: RefCell::new(vec![]),
        }
    }

    fn rpc(&self, method: &str, params: Value) -> Result<Value, String> {
        let mut process = Command::new("curl")
            .args([
                "--silent",
                "--show-error",
                "--fail",
                "--max-time",
                "10",
                "--noproxy",
                "*",
                "-H",
                "Content-Type: application/json",
                "--data-binary",
                "@-",
                &self.rpc,
            ])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| e.to_string())?;
        process
            .stdin
            .take()
            .unwrap()
            .write_all(
                json!({"jsonrpc":"2.0","id":1,"method":method,"params":params})
                    .to_string()
                    .as_bytes(),
            )
            .map_err(|e| e.to_string())?;
        let output = process.wait_with_output().map_err(|e| e.to_string())?;
        if !output.status.success() {
            return Err(String::from_utf8_lossy(&output.stderr).to_string());
        }
        let response: Value = serde_json::from_slice(&output.stdout).map_err(|e| e.to_string())?;
        if let Some(error) = response.get("error") {
            return Err(error.to_string());
        }
        response
            .get("result")
            .cloned()
            .ok_or_else(|| "missing RPC result".into())
    }

    pub fn add_program_from_file(
        &mut self,
        program: Address,
        path: impl AsRef<Path>,
    ) -> Result<(), String> {
        assert!(self.child.borrow().is_none());
        let path = path.as_ref().canonicalize().map_err(|e| e.to_string())?;
        self.programs.push((program, path));
        Ok(())
    }

    pub fn set_account(&mut self, key: Address, account: Account) -> Result<(), String> {
        assert!(
            self.child.borrow().is_none(),
            "genesis fixtures only; never rewrite live accounts"
        );
        let value = json!({"pubkey":key.to_string(),"account":{
            "lamports":account.lamports,"data":[STANDARD.encode(&account.data),"base64"],
            "owner":account.owner.to_string(),"executable":account.executable,"rentEpoch":account.rent_epoch
        }});
        fs::write(
            self.directory.join(format!("{key}.json")),
            value.to_string(),
        )
        .map_err(|e| e.to_string())?;
        self.accounts.push(key);
        Ok(())
    }

    pub fn airdrop(&mut self, key: &Address, amount: u64) -> Result<(), String> {
        self.set_account(
            *key,
            Account {
                lamports: amount,
                data: vec![],
                owner: super::SYSTEM,
                executable: false,
                rent_epoch: 0,
            },
        )
    }

    pub fn minimum_balance_for_rent_exemption(&self, length: usize) -> u64 {
        if self.child.borrow().is_none() {
            solana_rent::Rent::default().minimum_balance(length)
        } else {
            self.rpc("getMinimumBalanceForRentExemption", json!([length]))
                .unwrap()
                .as_u64()
                .unwrap()
        }
    }

    fn start(&self) {
        if self.child.borrow().is_some() {
            return;
        }
        let mut command = Command::new("solana-test-validator");
        command
            .env("NO_DNA", "1")
            .args([
                "--quiet",
                "--bind-address",
                "127.0.0.1",
                "--rpc-port",
                &self.port.to_string(),
                "--faucet-port",
                &(self.port + 2).to_string(),
                "--gossip-port",
                &(self.port + 3).to_string(),
                "--dynamic-port-range",
                "19000-19100",
                "--ledger",
            ])
            .arg(self.directory.join("ledger"))
            .arg("--mint")
            .arg(self.accounts[0].to_string());
        // Keep a live upgrade authority for the local Vault, as requested.
        for (program, path) in &self.programs {
            command
                .arg("--upgradeable-program")
                .arg(program.to_string())
                .arg(path)
                .arg(self.accounts[0].to_string());
        }
        for key in &self.accounts {
            command
                .arg("--account")
                .arg(key.to_string())
                .arg(self.directory.join(format!("{key}.json")));
        }
        fs::write(self.directory.join("command.txt"), format!("{command:?}\n")).unwrap();
        let log = File::create(self.directory.join("validator.log")).unwrap();
        command.stdout(log.try_clone().unwrap()).stderr(log);
        *self.child.borrow_mut() = Some(command.spawn().expect("start local validator"));
        let deadline = Instant::now() + Duration::from_secs(60);
        loop {
            // Genesis upgradeable programs become executable after their deployment slot.
            if self.rpc("getHealth", json!([])).is_ok()
                && self
                    .rpc("getSlot", json!([{"commitment":"confirmed"}]))
                    .ok()
                    .and_then(|v| v.as_u64())
                    .is_some_and(|slot| slot >= 2)
            {
                break;
            }
            if let Some(status) = self
                .child
                .borrow_mut()
                .as_mut()
                .unwrap()
                .try_wait()
                .unwrap()
            {
                panic!(
                    "validator exited {status}: {}",
                    fs::read_to_string(self.directory.join("validator.log")).unwrap()
                );
            }
            assert!(Instant::now() < deadline, "validator startup timeout");
            sleep(Duration::from_millis(200));
        }
        fs::write(self.directory.join("runtime.json"), json!({
            "rpc":self.rpc,"version":self.rpc("getVersion",json!([])).unwrap(),
            "genesis":self.rpc("getGenesisHash",json!([])).unwrap(),
            "upgrade_authority":self.accounts[0].to_string(),
            "programs":self.programs.iter().map(|(key,path)| json!({"address":key.to_string(),"elf":path})).collect::<Vec<_>>()
        }).to_string()).unwrap();
    }

    pub fn expire_blockhash(&mut self) {
        self.start();
        let deadline = Instant::now() + Duration::from_secs(15);
        loop {
            let hash = self.fetch_hash();
            if self.last_hash.borrow().as_ref() != Some(&hash) {
                *self.last_hash.borrow_mut() = Some(hash);
                return;
            }
            assert!(Instant::now() < deadline, "no new local blockhash");
            sleep(Duration::from_millis(100));
        }
    }

    fn fetch_hash(&self) -> Hash {
        Hash::from_str(
            self.rpc("getLatestBlockhash", json!([{"commitment":"confirmed"}]))
                .unwrap()["value"]["blockhash"]
                .as_str()
                .unwrap(),
        )
        .unwrap()
    }

    pub fn latest_blockhash(&self) -> Hash {
        self.last_hash.borrow().as_ref().unwrap().clone()
    }

    pub fn get_account(&self, key: &Address) -> Option<Account> {
        let result = self
            .rpc(
                "getAccountInfo",
                json!([key.to_string(),{"encoding":"base64","commitment":"confirmed"}]),
            )
            .unwrap();
        let a = &result["value"];
        if a.is_null() {
            return None;
        }
        Some(Account {
            lamports: a["lamports"].as_u64().unwrap(),
            data: STANDARD.decode(a["data"][0].as_str().unwrap()).unwrap(),
            owner: Address::from_str(a["owner"].as_str().unwrap()).unwrap(),
            executable: a["executable"].as_bool().unwrap(),
            rent_epoch: a["rentEpoch"].as_u64().unwrap(),
        })
    }

    fn submit(&self, transaction: &Transaction, expected_failure: bool) -> Result<Value, String> {
        let encoded = STANDARD.encode(bincode::serialize(transaction).map_err(|e| e.to_string())?);
        let simulation = self.rpc(
            "simulateTransaction",
            json!([encoded,{
            "encoding":"base64","sigVerify":true,"commitment":"confirmed"}]),
        )?;
        if !expected_failure && !simulation["value"]["err"].is_null() {
            return Err(format!("simulation failed: {simulation}"));
        }
        let signature = self.rpc("sendTransaction",json!([encoded,{
            "encoding":"base64","skipPreflight":expected_failure,"preflightCommitment":"confirmed","maxRetries":0}]))?;
        let deadline = Instant::now() + Duration::from_secs(30);
        loop {
            let result = self.rpc(
                "getTransaction",
                json!([signature,{
                "encoding":"json","commitment":"confirmed","maxSupportedTransactionVersion":0}]),
            )?;
            if !result.is_null() {
                self.transactions.borrow_mut().push(
                    json!({"signature":signature,"simulation":simulation,"transaction":result}),
                );
                fs::write(
                    self.directory.join("transactions.json"),
                    serde_json::to_vec_pretty(&*self.transactions.borrow()).unwrap(),
                )
                .unwrap();
                if !expected_failure && !result["meta"]["err"].is_null() {
                    return Err(format!("transaction failed: {result}"));
                }
                return Ok(result);
            }
            if Instant::now() >= deadline {
                return Err(format!("confirmation timeout: {signature}"));
            }
            sleep(Duration::from_millis(100));
        }
    }

    pub fn send_transaction(&mut self, transaction: Transaction) -> Result<(), String> {
        self.submit(&transaction, false).map(|_| ())
    }

    pub fn record_final(&self, keys: &[Address]) {
        let loader = Address::from_str("BPFLoaderUpgradeab1e11111111111111111111111").unwrap();
        let deployments = self
            .programs
            .iter()
            .map(|(program, path)| {
                let account = self.get_account(program).expect("program account");
                assert!(account.executable);
                assert_eq!(account.owner, loader);
                assert_eq!(account.data.len(), 36);
                assert_eq!(&account.data[..4], &2_u32.to_le_bytes());
                let programdata = Address::new_from_array(account.data[4..36].try_into().unwrap());
                let data = self.get_account(&programdata).expect("programdata account");
                assert_eq!(data.owner, loader);
                assert!(!data.executable);
                assert!(data.data.len() >= 45);
                assert_eq!(&data.data[..4], &3_u32.to_le_bytes());
                assert_eq!(
                    data.data[12], 1,
                    "local program must retain its upgrade authority"
                );
                assert_eq!(&data.data[13..45], self.accounts[0].as_ref());
                let elf = fs::read(path).unwrap();
                assert!(data.data.len() >= 45 + elf.len());
                assert_eq!(&data.data[45..45 + elf.len()], elf.as_slice());
                assert!(data.data[45 + elf.len()..].iter().all(|b| *b == 0));
                json!({"program":program.to_string(),"programdata":programdata.to_string(),
                "upgrade_authority":self.accounts[0].to_string(),"matches_loaded_elf":true})
            })
            .collect::<Vec<_>>();
        fs::write(
            self.directory.join("deployments.json"),
            serde_json::to_vec_pretty(&deployments).unwrap(),
        )
        .unwrap();
        let accounts = keys
            .iter()
            .map(|key| {
                let a = self.get_account(key).expect("final account");
                json!({"address":key.to_string(),"lamports":a.lamports,"owner":a.owner.to_string(),
                "data_base64":STANDARD.encode(a.data),"executable":a.executable})
            })
            .collect::<Vec<_>>();
        fs::write(
            self.directory.join("final-accounts.json"),
            serde_json::to_vec_pretty(&accounts).unwrap(),
        )
        .unwrap();
        println!(
            "LOCAL_VALIDATOR_PASS transactions={}",
            self.transactions.borrow().len()
        );
    }

    #[allow(clippy::too_many_arguments)]
    pub fn check_nested_rollback(
        &mut self,
        payer: &Keypair,
        signer: &Keypair,
        program: Address,
        vault: Address,
        custody: Address,
        multisig: Address,
        proposal: Address,
        nested: &solana_instruction::Instruction,
    ) {
        use solana_instruction::{account_meta::AccountMeta, Instruction};
        let tracked = [vault, custody, multisig, proposal, signer.pubkey()];
        let before = tracked.map(|key| self.get_account(&key));
        let mut data = vec![1];
        data.extend_from_slice(&u64::MAX.to_le_bytes());
        let reject = Instruction {
            program_id: program,
            accounts: vec![
                AccountMeta::new_readonly(signer.pubkey(), true),
                AccountMeta::new(vault, false),
                AccountMeta::new(custody, false),
            ],
            data,
        };
        self.expire_blockhash();
        let transaction = Transaction::new(
            &[payer, signer],
            solana_message::Message::new(&[nested.clone(), reject], Some(&payer.pubkey())),
            self.latest_blockhash(),
        );
        let result = self.submit(&transaction, true).unwrap();
        assert_eq!(
            result["meta"]["err"],
            json!({"InstructionError":[1,"InsufficientFunds"]})
        );
        let logs = result["meta"]["logMessages"].as_array().unwrap();
        for expected in [
            format!("Program {program} invoke [2]"),
            format!("Program {program} success"),
            format!("Program {} success", super::SQUADS),
        ] {
            assert!(
                logs.iter().any(|line| line.as_str() == Some(&expected)),
                "nested path was not reached: {result}"
            );
        }
        assert_eq!(
            tracked.map(|key| self.get_account(&key)),
            before,
            "nested rollback changed accounts"
        );
        println!("LOCAL_REJECTION nested-rollback: successful inbound CPI and enclosing rollback confirmed");
    }

    #[allow(clippy::too_many_arguments)]
    pub fn check_rejections(
        &mut self,
        payer: &Keypair,
        keys: &[Keypair],
        program: Address,
        vault: Address,
        custody: Address,
        multisig: Address,
        create: &solana_instruction::Instruction,
    ) {
        use solana_instruction::{account_meta::AccountMeta, Instruction};
        let withdrawal = |recipient: Address, signed: bool, amount: u64| {
            let mut data = vec![1];
            data.extend_from_slice(&amount.to_le_bytes());
            Instruction {
                program_id: program,
                accounts: vec![
                    AccountMeta::new_readonly(keys[0].pubkey(), signed),
                    AccountMeta::new(vault, false),
                    AccountMeta::new(recipient, false),
                ],
                data,
            }
        };
        let cases = [
            (
                "wrong-recipient",
                vec![withdrawal(keys[1].pubkey(), true, 1)],
                true,
                0,
                "IllegalOwner",
            ),
            (
                "unsigned",
                vec![withdrawal(custody, false, 1)],
                false,
                0,
                "MissingRequiredSignature",
            ),
            (
                "overdraw",
                vec![withdrawal(custody, true, u64::MAX)],
                true,
                0,
                "InsufficientFunds",
            ),
            (
                "atomic-rollback",
                vec![
                    withdrawal(custody, true, 1),
                    withdrawal(custody, true, u64::MAX),
                ],
                true,
                1,
                "InsufficientFunds",
            ),
            (
                "reinitialize",
                vec![create.clone()],
                true,
                0,
                "IllegalOwner",
            ),
        ];
        let tracked = [
            vault,
            custody,
            multisig,
            keys[0].pubkey(),
            keys[1].pubkey(),
            keys[2].pubkey(),
        ];
        for (name, instructions, signed, index, expected) in cases {
            let before = tracked.map(|key| self.get_account(&key));
            self.expire_blockhash();
            let mut signers = vec![payer];
            if name == "reinitialize" {
                signers.extend(keys.iter());
            } else if signed {
                signers.push(&keys[0]);
            }
            let tx = Transaction::new(
                signers.as_slice(),
                solana_message::Message::new(&instructions, Some(&payer.pubkey())),
                self.latest_blockhash(),
            );
            let result = self.submit(&tx, true).unwrap();
            let error = &result["meta"]["err"]["InstructionError"];
            assert_eq!(error[0].as_u64(), Some(index), "{name}: {result}");
            assert_eq!(
                error[1].as_str(),
                Some(expected),
                "{name}: wrong program error: {result}"
            );
            let logs = result["meta"]["logMessages"].as_array().unwrap();
            assert!(
                logs.iter()
                    .any(|line| line.as_str() == Some(&format!("Program {program} invoke [1]"))),
                "{name}: Vault not invoked"
            );
            if index == 1 {
                assert!(
                    logs.iter()
                        .any(|line| line.as_str() == Some(&format!("Program {program} success"))),
                    "first withdrawal did not succeed"
                );
            }
            assert_eq!(
                tracked.map(|key| self.get_account(&key)),
                before,
                "{name}: rollback changed tracked account"
            );
            println!("LOCAL_REJECTION {name}: confirmed execution and exact rollback");
        }
    }
}

impl Drop for LocalValidator {
    fn drop(&mut self) {
        if let Some(child) = self.child.borrow_mut().as_mut() {
            let _ = child.kill();
            let _ = child.wait();
        }
    }
}
