//! Real-validator lifecycle checks. Accepts only a loopback port, never a cluster URL.
//! All signing keys are disposable and remain in memory. Uses no native processor.
use base64::{engine::general_purpose::STANDARD, Engine};
use serde_json::{json, Value};
use solana_address::Address;
use solana_instruction::Instruction;
use solana_keypair::Keypair;
use solana_signer::Signer;
use solana_transaction::Transaction;
use solo_loan::*;
use solo_loan_tests::*;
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
fn send(
    rpc: &Rpc,
    payer: &Keypair,
    ix: Vec<Instruction>,
    extra: &[&Keypair],
    expected_error: Option<u32>,
) -> Value {
    let mut watched = Vec::new();
    if expected_error.is_some() {
        for instruction in &ix {
            for account in &instruction.accounts {
                // Fee payer lamports change even on rejection. All other writable
                // accounts, including absent accounts, must remain identical.
                if account.is_writable
                    && account.pubkey != payer.pubkey()
                    && !watched.contains(&account.pubkey)
                {
                    watched.push(account.pubkey);
                }
            }
        }
    }
    let before: Vec<_> = watched.iter().map(|key| rpc.account(*key)).collect();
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
    let after: Vec<_> = watched.iter().map(|key| rpc.account(*key)).collect();
    assert_eq!(
        after, before,
        "rejected transaction changed a writable account"
    );
    assert_eq!(
        status["err"],
        expected_error.map_or(
            Value::Null,
            |code| json!({"InstructionError": [0, {"Custom": code}]})
        )
    );
    status["err"].clone()
}
fn bytes(rpc: &Rpc, key: Address) -> Vec<u8> {
    STANDARD
        .decode(rpc.account(key)["data"][0].as_str().unwrap())
        .unwrap()
}
fn amount(rpc: &Rpc, key: Address) -> u64 {
    u64::from_le_bytes(bytes(rpc, key)[64..72].try_into().unwrap())
}
fn verify_executable(rpc: &Rpc, key: Address, path: &str, label: &str) {
    let account = rpc.account(key);
    assert_eq!(account["executable"], true);
    let data = bytes(rpc, key);
    let executable = if account["owner"] == "BPFLoaderUpgradeab1e11111111111111111111111" {
        assert_eq!(data.len(), 36);
        assert_eq!(&data[..4], &[2, 0, 0, 0]);
        let address = Address::new_from_array(data[4..36].try_into().unwrap());
        let programdata = rpc.account(address);
        assert_eq!(programdata["owner"], account["owner"]);
        assert_eq!(programdata["executable"], false);
        let data = bytes(rpc, address);
        assert!(data.len() >= 45);
        assert_eq!(&data[..4], &[3, 0, 0, 0]);
        data[45..].to_vec()
    } else {
        assert_eq!(
            account["owner"],
            "BPFLoader2111111111111111111111111111111111"
        );
        data
    };
    assert_eq!(
        executable,
        std::fs::read(path).unwrap(),
        "{label} executable mismatch"
    );
    println!("verified executable={label}");
}
fn main() {
    let arg = std::env::args().nth(1).unwrap();
    if arg == "--program-id" {
        println!("{PROGRAM}");
        return;
    }
    if arg == "--mint" {
        println!("{MINT}");
        return;
    }
    let port: u16 = arg.parse().unwrap();
    assert!(port >= 1024);
    let rpc = Rpc {
        url: format!("http://127.0.0.1:{port}"),
    };
    let elf_path = std::env::args().nth(3).unwrap();
    verify_executable(&rpc, PROGRAM, &elf_path, "loan");
    verify_executable(
        &rpc,
        TOKEN,
        &std::env::var("AUDIT_CLASSIC_TOKEN_SO").unwrap(),
        "token",
    );
    verify_executable(&rpc, ATA, &std::env::var("AUDIT_ATA_SO").unwrap(), "ata");
    let payer = Keypair::new();
    let borrower = Keypair::new();
    let lender = Keypair::new();
    let f = payer.pubkey();
    let b = borrower.pubkey();
    let n = lender.pubkey();
    for k in [f, b, n, REV, REC] {
        rpc.fund(k, 1_000_000_000)
    }
    let mut init = vec![20, 6];
    init.extend(f.as_ref());
    init.push(0);
    send(
        &rpc,
        &payer,
        vec![ix(TOKEN, vec![w(MINT)], init)],
        &[],
        None,
    );
    for k in [n, b, REV] {
        send(&rpc, &payer, vec![prepare(f, k)], &[], None);
    }
    for k in [n, b] {
        send(&rpc, &payer, vec![mint_to(f, k, 100_000_000)], &[], None);
    }
    let now = || {
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_secs() as i64
    };
    for (id, end) in [4, 1, 5, 2, 4].into_iter().enumerate() {
        let d = Deal {
            b,
            n,
            f,
            id: id as u64,
            pt: id & 1 == 0,
            ct: id < 2 || id == 4,
            deadline: now() + if end == 2 { 5 } else { 600 },
            duration: if end == 5 { 2 } else { 600 },
            allowed: n,
        };
        if d.ct {
            send(&rpc, &payer, vec![prepare(f, d.l())], &[], None);
        }
        let run = |op: u8, expected_error: Option<u32>| {
            let signers = match op {
                0 | 1 | 4 => vec![&borrower],
                3 => vec![&lender],
                _ => vec![],
            };
            send(
                &rpc,
                &payer,
                vec![d.call(op, 0, b)],
                &signers,
                expected_error,
            );
        };
        run(0, None);
        assert_eq!(bytes(&rpc, d.l()).len(), LEN);
        if d.ct {
            assert_eq!(amount(&rpc, at(d.l())), C)
        }
        if end == 2 {
            sleep(Duration::from_secs(8));
            run(3, Some(7))
        } else if end == 1 {
            run(2, Some(7))
        } else {
            let rev = if d.pt {
                amount(&rpc, at(REV))
            } else {
                rpc.account(REV)["lamports"].as_u64().unwrap()
            };
            run(3, None);
            assert_eq!(
                if d.pt {
                    amount(&rpc, at(REV))
                } else {
                    rpc.account(REV)["lamports"].as_u64().unwrap()
                },
                rev + 100001
            );
            if end == 4 {
                run(5, Some(7))
            } else {
                sleep(Duration::from_secs(5));
                run(4, Some(7))
            }
        }
        if id == 4 {
            send(
                &rpc,
                &payer,
                vec![prepare(f, d.h()), change(n, n, f)],
                &[&lender],
                None,
            );
            run(4, Some(9));
            let before = amount(&rpc, at(n));
            send(&rpc, &payer, vec![d.call(4, 1, b)], &[&borrower], None);
            assert_eq!(amount(&rpc, at(d.h())), R);
            run(9, Some(9));
            send(&rpc, &payer, vec![change(n, f, n)], &[], None);
            run(9, None);
            assert_eq!(amount(&rpc, at(n)), before + R);
            send(&rpc, &payer, vec![d.call(8, 2, b)], &[], None);
            assert!(rpc.account(at(d.h())).is_null())
        } else {
            run(end, None);
        }

        let receipt = bytes(&rpc, d.l());
        assert_eq!(receipt.len(), END);
        assert_eq!(receipt[9], if end <= 2 { end + 1 } else { end });
        run(7, None);
        assert_eq!(
            rpc.account(d.l())["lamports"].as_u64().unwrap(),
            rpc.rent(END)
        );
        run(0, Some(4));
        if d.ct {
            send(&rpc, &payer, vec![d.call(8, 1, b)], &[], None);
            assert!(rpc.account(at(d.l())).is_null())
        }
    }
    println!("PASS local validator");
}
