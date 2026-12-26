//! Solo Loan on a real validator on this computer: real signatures, clock, fees, size limits and preflight.
//!
//! Started by run-validator.sh. Every transaction is read back from the validator, and the list of all
//! balances it changed, the network fee included, must be exactly the expected one. So money that goes
//! to somebody else, or that is missing, always shows.
use base64::{engine::general_purpose::STANDARD, Engine};
use serde_json::{json, Value};
use solana_instruction::Instruction as I;
use solana_keypair::Keypair;
use solana_message::{v0, AddressLookupTableAccount as Table, Message, VersionedMessage};
use solana_signer::Signer;
use solana_transaction::versioned::VersionedTransaction as Tx;
use solo_loan_tests::*;
use std::{
    collections::BTreeMap,
    io::{Read, Write},
    net::TcpStream,
    panic::{catch_unwind, AssertUnwindSafe},
    process::Command,
    sync::atomic::{AtomicU32, AtomicU64, Ordering::Relaxed},
    thread::{scope, sleep},
    time::{Duration, Instant},
};

const SHAPES: [(u8, u8); 4] = [(0, 0), (0, 1), (1, 0), (1, 1)];
const REPAID: u8 = 3;
const DEFAULT: u8 = 4;
const CANCEL: u8 = 5;
const FEE: u64 = 5000; // the network's price of one signature
const WEALTH: [u64; 2] = [60_000_000_000, 60_000_000_000];
const BUDGET: K = K::from_str_const("ComputeBudget111111111111111111111111111111");
const TABLES: K = K::from_str_const("AddressLookupTab1e1111111111111111111111111");
const CLOCK: K = K::from_str_const("SysvarC1ock11111111111111111111111111111111");

fn ms(x: u64) {
    sleep(Duration::from_millis(x))
}

// ---------------------------------------------------------------- the network

/// What changed: SOL of an address, or USDC of a token account.
type Moves = BTreeMap<(K, u8), i128>;

fn moved(m: &mut Moves, k: K, coin: u8, x: i128) {
    let v = m.entry((k, coin)).or_default();
    *v += x;
    if *v == 0 {
        m.remove(&(k, coin));
    }
}
/// `x` of `coin` from one person to another.
fn flow(m: &mut Moves, coin: u8, from: K, to: K, x: u64) {
    let a = |k| if coin == SOL { k } else { at(k) };
    moved(m, a(from), coin, -(x as i128));
    moved(m, a(to), coin, x as i128);
}
fn only_fee(payer: K, signatures: u64) -> Moves {
    Moves::from([((payer, SOL), -((FEE * signatures) as i128))])
}

/// A transaction that is in a block.
#[derive(Debug)]
struct Done {
    err: Value,
    moves: Moves,
    /// the clock the program saw
    time: i64,
    slot: u64,
}
impl Done {
    fn good(&self) -> bool {
        self.err.is_null()
    }
    fn code(&self) -> u64 {
        code(&self.err).unwrap_or_else(|| panic!("not a program error: {self:?}"))
    }
}
fn code(err: &Value) -> Option<u64> {
    err["InstructionError"][1]["Custom"].as_u64()
}

struct Net {
    port: u16,
    dir: String,
    issuer: Keypair,
    serial: AtomicU32,
    sent: AtomicU64,
    refusals: AtomicU64,
    /// rent minimum of a loan and of a token account
    rl: u64,
    ru: u64,
}
fn issuer() -> Keypair {
    Keypair::new_from_array([42; 32])
}
impl Net {
    fn new(port: u16, dir: String) -> Self {
        let mut n = Self {
            port,
            dir,
            issuer: issuer(),
            serial: AtomicU32::new(0),
            sent: AtomicU64::new(0),
            refusals: AtomicU64::new(0),
            rl: 0,
            ru: 0,
        };
        n.rl = n.minimum(LEN);
        n.ru = n.minimum(165);
        n
    }
    fn minimum(&self, len: usize) -> u64 {
        self.get("getMinimumBalanceForRentExemption", json!([len, {"commitment": "confirmed"}])).as_u64().unwrap()
    }
    /// Waits until the rent is lower than at the start (see run-validator.sh); gives that of a loan.
    fn lower_rent(&self) -> u64 {
        let start = Instant::now();
        loop {
            let now = self.minimum(LEN);
            if now < self.rl {
                return now;
            }
            assert!(start.elapsed() < Duration::from_secs(120), "the rent does not fall");
            ms(300)
        }
    }
    fn rpc(&self, method: &str, params: Value) -> Result<Value, Value> {
        let body = json!({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}).to_string();
        let mut s = TcpStream::connect(("127.0.0.1", self.port)).expect("no validator");
        s.set_read_timeout(Some(Duration::from_secs(30))).unwrap();
        let head = "POST / HTTP/1.1\r\nHost: 127.0.0.1\r\nConnection: close\r\nContent-Type: application/json";
        write!(s, "{head}\r\nContent-Length: {}\r\n\r\n{body}", body.len()).unwrap();
        let mut answer = String::new();
        s.read_to_string(&mut answer).unwrap();
        let (head, body) = answer.split_once("\r\n\r\n").expect("half an answer");
        assert!(head.starts_with("HTTP/1.1 200"), "{method}: {head}");
        let v: Value = serde_json::from_str(body).unwrap();
        if v["error"].is_null() {
            Ok(v["result"].clone())
        } else {
            Err(v["error"].clone())
        }
    }
    fn get(&self, method: &str, params: Value) -> Value {
        self.rpc(method, params).unwrap_or_else(|e| panic!("{method}: {e}"))
    }
    fn account(&self, k: K) -> Value {
        let how = json!({"encoding": "base64", "commitment": "confirmed"});
        self.get("getAccountInfo", json!([k.to_string(), how]))["value"].clone()
    }
    fn bytes(&self, k: K) -> Vec<u8> {
        self.account(k)["data"][0].as_str().map(|x| STANDARD.decode(x).unwrap()).unwrap_or_default()
    }
    fn clock(&self) -> i64 {
        i64::from_le_bytes(self.bytes(CLOCK)[32..40].try_into().unwrap())
    }
    fn wait_until(&self, t: i64) {
        while self.clock() < t {
            ms(150)
        }
    }
    fn bal(&self, k: K, coin: u8) -> i128 {
        if coin == SOL {
            return self.account(k)["lamports"].as_u64().unwrap_or(0) as i128;
        }
        let d = self.bytes(at(k));
        if d.len() == 165 {
            u64::from_le_bytes(d[64..72].try_into().unwrap()) as i128
        } else {
            0
        }
    }
    fn both(&self, k: K) -> [i128; 2] {
        [self.bal(k, SOL), self.bal(k, USDC)]
    }

    // ------------------------------------------------------------ transactions

    fn blockhash(&self) -> solana_message::Hash {
        let v = self.get("getLatestBlockhash", json!([{"commitment": "confirmed"}]));
        v["value"]["blockhash"].as_str().unwrap().parse().unwrap()
    }
    /// The instructions, after a compute limit that also makes every transaction different.
    fn list(&self, limit: u32, ixs: &[I]) -> Vec<I> {
        let limit = limit - self.serial.fetch_add(1, Relaxed);
        let first = ix(BUDGET, vec![], [&[2], &limit.to_le_bytes()[..]].concat());
        [&[first], ixs].concat()
    }
    /// The first signer pays the network fee.
    fn sign(&self, signers: &[&Keypair], ixs: &[I]) -> Tx {
        let list = self.list(400_000, ixs);
        let m = Message::new_with_blockhash(&list, Some(&signers[0].pubkey()), &self.blockhash());
        Tx::try_new(VersionedMessage::Legacy(m), signers).unwrap()
    }
    fn post(&self, tx: &Tx, preflight: bool) -> Result<String, Value> {
        let raw = bincode::serialize(tx).unwrap();
        let how = json!({"encoding": "base64", "skipPreflight": !preflight, "preflightCommitment": "confirmed"});
        let r = self.rpc("sendTransaction", json!([STANDARD.encode(raw), how]))?;
        Ok(r.as_str().unwrap().into())
    }
    fn status(&self, sig: &str) -> Value {
        self.get("getSignatureStatuses", json!([[sig]]))["value"][0].clone()
    }
    /// Waits for the block, and reads back everything the transaction changed.
    fn landed(&self, sig: &str) -> Done {
        let start = Instant::now();
        let how = json!({"encoding": "json", "commitment": "confirmed", "maxSupportedTransactionVersion": 0});
        loop {
            assert!(start.elapsed() < Duration::from_secs(60), "never in a block: {sig}");
            let level = self.status(sig)["confirmationStatus"].clone();
            if level != "confirmed" && level != "finalized" {
                ms(100);
                continue;
            }
            let t = self.get("getTransaction", json!([sig, how]));
            if t.is_null() || t["blockTime"].is_null() {
                ms(100);
                continue;
            }
            self.sent.fetch_add(1, Relaxed);
            let meta = &t["meta"];
            let mut keys: Vec<K> = vec![];
            let loaded = &meta["loadedAddresses"];
            for list in [&t["transaction"]["message"]["accountKeys"], &loaded["writable"], &loaded["readonly"]] {
                let list = list.as_array().into_iter().flatten();
                keys.extend(list.map(|k| k.as_str().unwrap().parse::<K>().unwrap()))
            }
            let mut moves = Moves::new();
            for (name, token, sign) in
                [("preBalances", "preTokenBalances", -1), ("postBalances", "postTokenBalances", 1)]
            {
                let sol = meta[name].as_array().unwrap();
                assert_eq!(sol.len(), keys.len());
                for (k, x) in keys.iter().zip(sol) {
                    moved(&mut moves, *k, SOL, sign * x.as_u64().unwrap() as i128)
                }
                for x in meta[token].as_array().unwrap() {
                    assert_eq!(x["mint"], MINT.to_string());
                    let amount: i128 = x["uiTokenAmount"]["amount"].as_str().unwrap().parse().unwrap();
                    moved(&mut moves, keys[x["accountIndex"].as_u64().unwrap() as usize], USDC, sign * amount)
                }
            }
            let (time, slot) = (t["blockTime"].as_i64().unwrap(), t["slot"].as_u64().unwrap());
            return Done { err: meta["err"].clone(), moves, time, slot };
        }
    }
    #[track_caller]
    fn ok_tx(&self, tx: &Tx) -> Done {
        let sig = self.post(tx, true).unwrap_or_else(|e| panic!("refused by the preflight: {e}"));
        let r = self.landed(&sig);
        assert!(r.good(), "{r:?}");
        r
    }
    #[track_caller]
    fn ok(&self, signers: &[&Keypair], ixs: &[I]) -> Done {
        self.ok_tx(&self.sign(signers, ixs))
    }
    /// Refused twice: by the preflight, and in a block, where it costs the network fee and nothing else.
    #[track_caller]
    fn refused(&self, why: Value, signers: &[&Keypair], ixs: &[I]) -> Done {
        let tx = self.sign(signers, ixs);
        let e = self.post(&tx, true).expect_err("the preflight lets it pass");
        assert_eq!(e["data"]["err"], why, "{e}");
        let r = self.landed(&self.post(&tx, false).unwrap());
        assert_eq!(r.err, why);
        assert_eq!(r.moves, only_fee(signers[0].pubkey(), signers.len() as u64));
        self.refusals.fetch_add(1, Relaxed);
        r
    }
    /// The last instruction is refused with this code.
    #[track_caller]
    fn no(&self, why: u64, signers: &[&Keypair], ixs: &[I]) -> Done {
        self.refused(json!({"InstructionError": [ixs.len(), {"Custom": why}]}), signers, ixs)
    }
    /// All at the same moment, without preflight. The answers are in the same order.
    fn at_once(&self, list: &[Tx]) -> Vec<Done> {
        let sigs: Vec<String> = scope(|s| {
            let all: Vec<_> = list.iter().map(|t| s.spawn(|| self.post(t, false).unwrap())).collect();
            all.into_iter().map(|t| t.join().unwrap()).collect()
        });
        sigs.iter().map(|x| self.landed(x)).collect()
    }

    /// New people with SOL and USDC.
    fn people(&self, n: usize) -> Vec<Keypair> {
        let v: Vec<_> = (0..n).map(|_| Keypair::new()).collect();
        for part in v.chunks(4) {
            let list: Vec<I> = part.iter().flat_map(|k| self.fund(k.pubkey(), WEALTH)).collect();
            self.ok(&[&self.issuer], &list);
        }
        v
    }
    fn fund(&self, k: K, x: [u64; 2]) -> Vec<I> {
        let i = self.issuer.pubkey();
        let mut v = vec![sol(i, k, x[0])];
        if x[1] > 0 {
            let mint = [&[7], &x[1].to_le_bytes()[..]].concat();
            v.extend([prepare(i, k), ix(TOKEN, vec![w(MINT), w(at(k)), sr(i)], mint)])
        }
        v
    }

    // ------------------------------------------------------------ steps of a loan

    /// What a step must move, by the tables of the design, without the network fee.
    fn expect(&self, d: &Deal, what: &str, by: K, end: u8) -> Moves {
        let (l, coll) = (d.l(), 1 - d.kind);
        let mut m = Moves::new();
        let stake = |m: &mut Moves, side: u8, k: K| {
            if side == BORROWER {
                flow(m, coll, k, l, d.c)
            } else {
                flow(m, d.kind, k, l, d.p + d.fee())
            }
        };
        match what {
            "create" => {
                flow(&mut m, SOL, by, at(l), self.ru);
                flow(&mut m, SOL, by, l, self.rl);
                stake(&mut m, d.side, d.maker)
            }
            "accept" => {
                stake(&mut m, 1 - d.side, d.taker);
                flow(&mut m, d.kind, l, d.borrower(), d.p);
                flow(&mut m, d.kind, l, TREASURY, d.fee())
            }
            "repay" => flow(&mut m, d.kind, by, l, d.r),
            "cancel" | "claim" => {}
            "sol" | "usdc" => {
                let coin = (what == "usdc") as u8;
                flow(&mut m, coin, l, receiver(d, end, coin), owed(d, end, coin));
                if coin == USDC {
                    flow(&mut m, SOL, at(l), l, self.ru)
                }
            }
            "refund" => flow(&mut m, SOL, l, d.maker, self.ru),
            _ => panic!("{what}"),
        }
        m
    }
    /// One transaction with these steps, signed and paid by `who`, with exactly the expected changes.
    #[track_caller]
    fn step(&self, d: &Deal, what: &[&str], who: &Keypair, end: u8) -> Done {
        let by = who.pubkey();
        let list: Vec<I> = what.iter().flat_map(|x| call(d, x, by, end)).collect();
        let r = self.ok(&[who], &list);
        assert_eq!(r.moves, self.sum(d, what, by, end), "{what:?} {d:?}");
        r
    }
    fn sum(&self, d: &Deal, what: &[&str], by: K, end: u8) -> Moves {
        let mut m = only_fee(by, 1);
        for x in what {
            add(&mut m, &self.expect(d, x, by, end))
        }
        m
    }
    /// Payouts and refund, sent by anybody; afterwards the loan holds nothing but its receipt.
    fn finish(&self, d: &Deal, who: &Keypair, end: u8) {
        for x in ["usdc", "sol", "refund"] {
            self.step(d, &[x], who, end);
        }
        self.empty(d, end)
    }
    fn empty(&self, d: &Deal, end: u8) {
        let r = self.bytes(d.l());
        assert_eq!((r.len(), r[0], &r[120..128], r[128]), (LEN, end, &[0; 8][..], 1));
        assert_eq!(self.bal(d.l(), SOL), self.rl as i128);
        assert!(self.account(at(d.l())).is_null(), "the loan still has a USDC account");
    }
}
fn add(m: &mut Moves, x: &Moves) {
    for ((k, coin), v) in x {
        moved(m, *k, *coin, *v)
    }
}
/// Who receives a coin, and how much, by "Who gets what" in the design.
fn receiver(d: &Deal, end: u8, coin: u8) -> K {
    match (end, coin == d.kind) {
        (CANCEL, _) => d.maker,
        (REPAID, true) | (DEFAULT, false) => d.lender(),
        _ => d.borrower(),
    }
}
fn owed(d: &Deal, end: u8, coin: u8) -> u64 {
    let principal = coin == d.kind;
    match end {
        CANCEL if d.side == LENDER && principal => d.p + d.fee(),
        CANCEL if d.side == BORROWER && !principal => d.c,
        CANCEL => 0,
        REPAID if principal => d.r,
        DEFAULT if principal => 0,
        _ => d.c,
    }
}
fn call(d: &Deal, what: &str, by: K, end: u8) -> Vec<I> {
    vec![match what {
        "create" => return vec![prepare(by, d.l()), d.create()],
        "accept" => d.accept(),
        "repay" => d.repay(by),
        "cancel" => d.cancel(),
        "claim" => d.claim(),
        "sol" => d.pay(SOL, receiver(d, end, SOL)),
        "usdc" => d.pay(USDC, receiver(d, end, USDC)),
        "refund" => d.refund(),
        _ => panic!("{what}"),
    }]
}
fn deal(maker: &Keypair, taker: &Keypair, (side, kind): (u8, u8), id: u64, t: u32) -> Deal {
    let (maker, taker) = (maker.pubkey(), taker.pubkey());
    Deal { maker, taker, side, kind, p: 1_000_000_001, c: 2_000_000_003, r: 1_100_000_007, t, id }
}
/// The 129 bytes, written out from the table in the design.
fn record(d: &Deal, phase: u8, deadline: i64, ended: i64, sol_owed: u64, paid: u8) -> Vec<u8> {
    let taken = deadline != 0;
    let (b, l) = if taken { (d.borrower(), d.lender()) } else { (d.maker, d.maker) };
    let bump = K::find_program_address(&[b"loan", d.maker.as_ref(), &d.id.to_le_bytes()], &PROGRAM).1;
    let mut v = vec![phase];
    v.extend(d.terms());
    v.extend(deadline.to_le_bytes());
    v.extend(ended.to_le_bytes());
    v.extend(b.as_ref());
    v.extend(l.as_ref());
    v.extend(d.id.to_le_bytes());
    v.push(bump);
    v.extend(sol_owed.to_le_bytes());
    v.push(paid);
    v
}

// ---------------------------------------------------------------- scenes

/// The very first USDC loan: neither the treasury nor the borrower has a USDC account, and later the
/// lender has closed his. Whoever sends the transaction creates what is missing in the same one.
fn missing_accounts(n: &Net) -> String {
    let k: Vec<_> = (0..4).map(|_| Keypair::new()).collect();
    let [borrower, lender, helper, stranger] = [&k[0], &k[1], &k[2], &k[3]];
    let d = deal(borrower, lender, (BORROWER, USDC), 1, 3600);
    let mut list = n.fund(borrower.pubkey(), [WEALTH[0], 0]);
    list.extend(n.fund(lender.pubkey(), [WEALTH[0], d.p + d.fee()]));
    list.extend(n.fund(helper.pubkey(), WEALTH));
    list.extend(n.fund(stranger.pubkey(), [WEALTH[0], 0]));
    n.ok(&[&n.issuer], &list);
    assert!(n.account(at(TREASURY)).is_null(), "this scene must be the first one");

    n.step(&d, &["create"], borrower, 0);
    let (l, b) = (lender.pubkey(), borrower.pubkey());
    n.no(109, &[lender], &[d.accept()]);
    n.no(109, &[lender], &[prepare(l, b), d.accept()]);
    n.no(109, &[lender], &[prepare(l, TREASURY), d.accept()]);
    let r = n.ok(&[lender], &[prepare(l, b), prepare(l, TREASURY), d.accept()]);
    let mut want = n.sum(&d, &["accept"], l, 0);
    flow(&mut want, SOL, l, at(b), n.ru);
    flow(&mut want, SOL, l, at(TREASURY), n.ru);
    assert_eq!(r.moves, want);
    // The lender has spent everything and closes his USDC account.
    n.ok(&[lender], &[ix(TOKEN, vec![w(at(l)), w(l), sr(l)], vec![9])]);
    n.step(&d, &["repay"], helper, REPAID);
    n.no(109, &[stranger], &[d.pay(USDC, l)]);
    let s = stranger.pubkey();
    let r = n.ok(&[stranger], &[prepare(s, l), d.pay(USDC, l), d.pay(SOL, b), d.refund()]);
    let mut want = n.sum(&d, &["usdc", "sol", "refund"], s, REPAID);
    flow(&mut want, SOL, s, at(l), n.ru);
    assert_eq!(r.moves, want);
    n.empty(&d, REPAID);
    "4 refusals, then accept and payout with the accounts made in the same transaction".into()
}

/// The network lowers its rent in the middle of 16 loans, as the mainnet does step by step. Whatever that
/// frees goes to the maker, also out of a receipt that was finished long ago, and nobody else notices.
fn rent_falls(n: &Net) -> String {
    let k = n.people(4);
    let [maker, taker, payer, stranger] = [&k[0], &k[1], &k[2], &k[3]];
    let low = scope(|s| {
        let one = |i: u64| {
            // Each shape is offered, running, repaid or paid out when it happens.
            let (d, far) = (deal(maker, taker, SHAPES[i as usize % 4], i, 3600), i / 4);
            let steps: [&dyn Fn(); 4] = [
                &|| drop(n.step(&d, &["create"], maker, 0)),
                &|| drop(n.step(&d, &["accept"], taker, 0)),
                &|| drop(n.step(&d, &["repay"], payer, REPAID)),
                &|| drop(n.step(&d, &["usdc", "sol"], stranger, REPAID)),
            ];
            steps[..=far as usize].iter().for_each(|x| x());
            if far == 3 {
                n.step(&d, &["refund"], stranger, REPAID);
                n.empty(&d, REPAID)
            }
            let low = n.lower_rent();
            steps[far as usize + 1..].iter().for_each(|x| x());
            let freed = n.rl - low + if far == 3 { 0 } else { n.ru };
            for x in [freed, 0] {
                let mut want = only_fee(stranger.pubkey(), 1);
                flow(&mut want, SOL, d.l(), d.maker, x);
                assert_eq!(n.ok(&[stranger], &[d.refund()]).moves, want, "{d:?}");
            }
            assert_eq!(n.bal(d.l(), SOL), low as i128);
            low
        };
        let all: Vec<_> = (0..16).map(|i| s.spawn(move || one(i))).collect();
        all.into_iter().map(|t| t.join().unwrap()).collect::<Vec<_>>()
    });
    assert_eq!(low.len(), 16);
    format!("16 loans, the minimum of a loan fell from {} to {}", n.rl, low[0])
}

/// Every shape lives four lives: cancelled, repaid, repaid after the deadline, never repaid.
fn lives(n: &Net) -> String {
    let count = AtomicU64::new(0);
    scope(|s| {
        for (i, shape) in SHAPES.into_iter().enumerate() {
            let count = &count;
            s.spawn(move || {
                let k = n.people(4);
                for (j, (end, late)) in
                    [(CANCEL, false), (REPAID, false), (REPAID, true), (DEFAULT, true)].into_iter().enumerate()
                {
                    life(n, &k, shape, end, late, (i + j) % 2 == 0);
                    count.fetch_add(1, Relaxed);
                }
            });
        }
    });
    assert_eq!(count.load(Relaxed), 16);
    "16 lives, every change of every balance exact".into()
}
fn life(n: &Net, k: &[Keypair], shape: (u8, u8), end: u8, late: bool, together: bool) {
    let [maker, taker, payer, stranger] = [&k[0], &k[1], &k[2], &k[3]];
    let id = 10 * end as u64 + late as u64;
    let d = deal(maker, taker, shape, id, if late { 7 } else { 3600 });
    let start: Vec<_> = k.iter().map(|x| n.both(x.pubkey())).collect();
    let mut fees = [0i128; 4];

    n.step(&d, &["create"], maker, 0);
    let stake = if d.side == BORROWER { (1 - d.kind, d.c) } else { (d.kind, d.p + d.fee()) };
    let inside = if stake.0 == SOL { stake.1 } else { 0 };
    assert_eq!(n.bytes(d.l()), record(&d, 1, 0, 0, inside, 0));
    n.no(105, &[stranger], &[d.refund()]);
    fees[0] += 1;
    fees[3] += 1;
    let (mut deadline, ended);
    if end == CANCEL {
        n.no(102, &[taker], &[ix(PROGRAM, vec![sr(d.taker), w(d.l())], vec![1])]);
        deadline = 0;
        ended = n.step(&d, &["cancel"], maker, end).time;
        fees[1] += 1;
        fees[0] += 1;
    } else {
        deadline = n.step(&d, &["accept"], taker, 0).time;
        deadline += d.t as i64;
        fees[1] += 1;
        let sol = if d.kind == SOL { 0 } else { d.c };
        assert_eq!(n.bytes(d.l()), record(&d, 2, deadline, 0, sol, 0));
        let (lender, i) = if d.side == LENDER { (maker, 0) } else { (taker, 1) };
        let early = n.no(107, &[lender], &[d.claim()]);
        assert!(early.time < deadline);
        fees[i] += 1;
        if late {
            n.wait_until(deadline);
        }
        if end == DEFAULT {
            // The borrower cannot claim his own loan.
            let b = if i == 0 { taker } else { maker };
            n.no(102, &[b], &[ix(PROGRAM, vec![sr(d.borrower()), w(d.l())], vec![4])]);
            fees[1 - i] += 1;
            ended = n.step(&d, &["claim"], lender, end).time;
            fees[i] += 1;
        } else {
            ended = n.step(&d, &["repay"], payer, end).time;
            fees[2] += 1;
        }
        assert_eq!(ended >= deadline, late, "ended {ended}, deadline {deadline}");
    }
    let sol = owed(&d, end, SOL);
    assert_eq!(n.bytes(d.l()), record(&d, end, deadline, ended, sol, 0));
    // A stranger sends the payouts, first to the wrong people.
    for coin in [SOL, USDC] {
        for x in k {
            if x.pubkey() != receiver(&d, end, coin) && owed(&d, end, coin) > 0 {
                n.no(102, &[stranger], &[d.pay(coin, x.pubkey())]);
                fees[3] += 1;
            }
        }
    }
    n.no(105, &[stranger], &[d.refund()]);
    fees[3] += 1;
    if together {
        n.step(&d, &["usdc", "sol", "refund"], stranger, end);
        fees[3] += 1;
        n.empty(&d, end)
    } else {
        // As long as one of the two is still owed, there is no refund.
        let [first, second] = if d.kind == SOL { ["sol", "usdc"] } else { ["usdc", "sol"] };
        n.step(&d, &[first], stranger, end);
        if first == "sol" || owed(&d, end, SOL) > 0 {
            n.no(105, &[stranger], &[d.refund()]);
            fees[3] += 1;
        }
        n.step(&d, &[second], stranger, end);
        // Both are paid. The deposit is not for the stranger and not for the other side.
        for x in [stranger, taker] {
            n.no(102, &[stranger], &[ix(PROGRAM, vec![w(d.l()), w(x.pubkey())], vec![6])]);
        }
        n.step(&d, &["refund"], stranger, end);
        fees[3] += 5;
        n.empty(&d, end)
    }
    assert_eq!(n.bytes(d.l()), record(&d, end, deadline, ended, 0, 1));

    // The whole life once more, from the wallets: who has gained what.
    let mut want = Moves::new();
    if end != CANCEL {
        flow(&mut want, d.kind, d.lender(), d.borrower(), d.p);
        flow(&mut want, d.kind, d.lender(), TREASURY, d.fee());
        flow(&mut want, 1 - d.kind, d.borrower(), if end == REPAID { d.borrower() } else { d.lender() }, d.c);
        if end == REPAID {
            flow(&mut want, d.kind, payer.pubkey(), d.lender(), d.r)
        }
    }
    moved(&mut want, d.maker, SOL, -(n.rl as i128));
    for (i, x) in k.iter().enumerate() {
        let x = x.pubkey();
        moved(&mut want, x, SOL, -(fees[i] * FEE as i128));
        let now = n.both(x);
        let gain = [(x, SOL), (at(x), USDC)].map(|k| want.get(&k).copied().unwrap_or(0));
        assert_eq!([now[0] - start[i][0], now[1] - start[i][1]], gain, "person {i} of {d:?}");
    }
}

/// Money that arrives without a call: SOL before the offer exists, SOL and USDC by plain transfers later.
/// The maker brings his side in full all the same. The USDC goes with the USDC payout, the SOL to the maker.
fn sent_by_mistake(n: &Net) -> String {
    let k = n.people(4);
    let [maker, taker, payer, stranger] = [&k[0], &k[1], &k[2], &k[3]];
    let by = stranger.pubkey();
    let one = |i: usize| {
        let (shape, end) = (SHAPES[i % 4], [REPAID, DEFAULT, CANCEL][i / 4]);
        let d = deal(maker, taker, shape, i as u64, 0);
        // Less or more than the deposit of a loan.
        let early = if i / 4 == 1 { n.minimum(0) + 1 } else { n.rl + 7 };
        n.ok(&[stranger], &[sol(by, d.l(), early)]);
        let r = n.ok(&[maker], &call(&d, "create", d.maker, 0));
        let saved = early.min(n.rl);
        let mut want = n.sum(&d, &["create"], d.maker, 0);
        flow(&mut want, SOL, d.l(), d.maker, saved);
        assert_eq!(r.moves, want, "{d:?}");
        if end != CANCEL {
            n.step(&d, &["accept"], taker, 0);
        }
        n.ok(&[stranger], &[sol(by, d.l(), 3), usdc(by, d.l(), 5)]);
        let (what, who) = match end {
            REPAID => ("repay", payer),
            DEFAULT => ("claim", if d.side == LENDER { maker } else { taker }),
            _ => ("cancel", maker),
        };
        n.step(&d, &[what], who, end);
        for (what, coin, to, x) in [
            ("usdc", USDC, receiver(&d, end, USDC), 5),
            ("sol", SOL, d.maker, 0),
            ("refund", SOL, d.maker, early - saved + 3),
        ] {
            let mut want = n.sum(&d, &[what], by, end);
            flow(&mut want, coin, d.l(), to, x);
            assert_eq!(n.ok(&[stranger], &call(&d, what, by, end)).moves, want, "{what} {d:?}");
        }
        n.empty(&d, end)
    };
    scope(|s| (0..12).for_each(|i| drop(s.spawn(move || one(i)))));
    "12 loans, all of it came out again, to the people of the design".into()
}

/// A thief signs in the name of somebody else, leaves the signature out, or signs for himself.
fn false_signer(n: &Net) -> String {
    let k = n.people(3);
    let [maker, taker, thief] = [&k[0], &k[1], &k[2]];
    let t = thief.pubkey();
    let open = deal(maker, taker, (LENDER, USDC), 1, 0);
    let active = deal(maker, taker, (LENDER, USDC), 2, 0);
    let fresh = deal(maker, taker, (LENDER, USDC), 3, 0);
    n.step(&open, &["create"], maker, 0);
    n.step(&active, &["create"], maker, 0);
    n.step(&active, &["accept"], taker, 0);
    n.ok(&[thief], &[prepare(t, fresh.l())]);
    let before = [maker, taker].map(|x| n.both(x.pubkey()));
    let calls = [
        ("create", fresh.create(), fresh.maker),
        ("cancel", open.cancel(), open.maker),
        ("accept", open.accept(), open.taker),
        ("repay", active.repay(active.maker), active.maker),
        ("claim", active.claim(), active.maker),
    ];
    let mut forged = vec![];
    for (name, i, victim) in &calls {
        // A signature that the victim never made: the network throws the transaction away.
        let m = Message::new_with_blockhash(&n.list(400_000, &[i.clone()]), Some(&t), &n.blockhash());
        let place = m.account_keys.iter().position(|x| x == victim).unwrap();
        assert!(place < 2 && m.header.num_required_signatures == 2, "{name}");
        let m = VersionedMessage::Legacy(m);
        let one = thief.sign_message(&m.serialize());
        let tx = Tx { signatures: vec![one, one], message: m };
        let e = n.post(&tx, true).expect_err("a false signature passes");
        assert_eq!(e["data"]["err"], "SignatureFailure", "{name}: {e}");
        // Without the preflight it may be sent, but it must never be in a block.
        let _ = n.post(&tx, false);
        forged.push(tx.signatures[0].to_string());
        // The victim is named but has not signed.
        let mut unsigned = i.clone();
        unsigned.accounts[0].is_signer = false;
        n.no(103, &[thief], &[unsigned]);
    }
    // The thief signs as himself.
    let own = |i: &I| {
        let mut i = i.clone();
        i.accounts[0].pubkey = t;
        i
    };
    n.no(102, &[thief], &[own(&calls[0].1)]);
    n.no(102, &[thief], &[own(&calls[1].1)]);
    n.no(102, &[thief], &[own(&calls[4].1)]);
    // He may accept or repay for himself, but not with the USDC of somebody else (Token: 4, not the owner).
    let mut steal = own(&active.repay(active.maker));
    steal.accounts[3].pubkey = at(active.maker);
    n.no(4, &[thief], &[steal]);
    let offer = deal(maker, taker, (BORROWER, USDC), 4, 0);
    let r = n.step(&offer, &["create"], maker, 0);
    let mut steal = own(&offer.accept());
    steal.accounts[3].pubkey = at(taker.pubkey());
    n.no(4, &[thief], &[steal]);
    // He signs for himself, but names other terms, or himself as the borrower.
    n.no(106, &[thief], &[Deal { taker: t, c: 1, ..open }.accept()]);
    n.no(106, &[thief], &[Deal { taker: t, ..active }.repay(t)]);
    // The USDC account of the borrower has fallen into his hands: no loan is paid into it.
    n.ok(&[taker], &[give_account(offer.taker, offer.taker, t)]);
    n.no(109, &[taker], &[open.accept()]);
    n.ok(&[thief], &[give_account(offer.taker, t, offer.taker)]);
    // Long after the time in which a good transaction arrives.
    while n.get("getSlot", json!([{"commitment": "confirmed"}])).as_u64().unwrap() < r.slot + 20 {
        ms(300)
    }
    for x in &forged {
        assert!(n.status(x).is_null(), "a false signature is in a block")
    }
    let [sol, usdc] = before[1];
    assert_eq!(n.both(taker.pubkey()), [sol - 2 * FEE as i128, usdc]); // for the two calls of his own
    let paid = n.sum(&offer, &["create"], offer.maker, 0)[&(offer.maker, SOL)];
    assert_eq!(n.both(maker.pubkey()), [before[0][0] + paid, before[0][1]]);
    assert_eq!([n.bytes(open.l())[0], n.bytes(active.l())[0], n.bytes(fresh.l()).len() as u8], [1, 2, 0]);
    // The right people still can.
    for (d, x, who, end) in
        [(&open, "cancel", maker, CANCEL), (&active, "claim", maker, DEFAULT), (&offer, "cancel", maker, CANCEL)]
    {
        n.step(d, &[x], who, end);
        n.finish(d, thief, end);
    }
    "5 false signatures never in a block, 5 missing signatures and 8 thefts refused".into()
}

/// The app sends the same signed transaction again and again, and then signs the same step once more.
fn sent_twice(n: &Net) -> String {
    let mut repeats = 0;
    for shape in [(BORROWER, SOL), (LENDER, USDC)] {
        let k = n.people(4);
        let [maker, taker, payer, stranger] = [&k[0], &k[1], &k[2], &k[3]];
        for end in [REPAID, DEFAULT, CANCEL] {
            let d = deal(maker, taker, shape, end as u64, 0);
            let lender = if d.side == LENDER { maker } else { taker };
            let steps: &[(&str, &Keypair)] = match end {
                REPAID => &[("create", maker), ("accept", taker), ("repay", payer)],
                DEFAULT => &[("create", maker), ("accept", taker), ("claim", lender)],
                _ => &[("create", maker), ("cancel", maker)],
            };
            for (x, who) in steps.iter().chain(&[("sol", stranger), ("usdc", stranger), ("refund", stranger)]) {
                let by = who.pubkey();
                let before = n.both(by);
                let tx = n.sign(&[who], &call(&d, x, by, end));
                let copies: Vec<_> = (0..6).map(|_| tx.clone()).collect();
                let r = n.at_once(&copies);
                let want = n.sum(&d, &[x], by, end);
                assert!(r.iter().all(|y| y.good() && y.moves == want && y.slot == r[0].slot), "{x}");
                // Once more when it is long done: with preflight an error, without it nothing happens.
                let e = n.post(&tx, true).expect_err("done already");
                assert_eq!(e["data"]["err"], "AlreadyProcessed", "{e}");
                n.post(&tx, false).unwrap();
                repeats += 7;
                // The same step, signed anew.
                match *x {
                    "create" => {
                        n.no(0, &[who], &call(&d, x, by, end)); // System: the address is in use
                    }
                    "usdc" => {
                        n.no(109, &[who], &call(&d, x, by, end));
                    }
                    "sol" | "refund" => {
                        let r = n.ok(&[who], &call(&d, x, by, end));
                        assert_eq!(r.moves, only_fee(by, 1), "{x} paid twice");
                    }
                    _ => {
                        n.no(105, &[who], &call(&d, x, by, end));
                    }
                }
                let mut want = want;
                add(&mut want, &only_fee(by, 1));
                // From the wallet: one step and two fees, whatever was sent.
                let now = n.both(by);
                let gain = [(by, SOL), (at(by), USDC)].map(|k| want.get(&k).copied().unwrap_or(0));
                assert_eq!([now[0] - before[0], now[1] - before[1]], gain, "{x}");
            }
            n.empty(&d, end);
        }
    }
    assert_eq!(repeats, 2 * (6 + 6 + 5) * 7);
    format!("{repeats} repeats of signed transactions, every step happened once")
}

/// Several people accept the same offer at the same moment: one gets it, the others lose only the fee.
fn competing_accepts(n: &Net) -> String {
    let k = n.people(8);
    let (maker, stranger, takers) = (&k[0], &k[1], &k[2..]);
    let (mut races, mut same, mut winners) = (0, 0, vec![0; takers.len()]);
    for round in 0..3 {
        for (i, shape) in SHAPES.into_iter().enumerate() {
            let id = round * 4 + i as u64;
            let rivals = if round == 0 { &takers[..2] } else { takers };
            let d = deal(maker, &takers[0], shape, id, 3600);
            n.step(&d, &["create"], maker, 0);
            let mine = |x: &Keypair| Deal { taker: x.pubkey(), ..d };
            let list: Vec<_> = rivals.iter().map(|x| n.sign(&[x], &[mine(x).accept()])).collect();
            let r = n.at_once(&list);
            let won: Vec<_> = (0..r.len()).filter(|j| r[*j].good()).collect();
            assert_eq!(won.len(), 1, "{r:?}");
            let d = mine(&takers[won[0]]);
            for (j, x) in r.iter().enumerate() {
                let by = takers[j].pubkey();
                if j == won[0] {
                    assert_eq!(x.moves, n.sum(&d, &["accept"], by, 0))
                } else {
                    assert_eq!((x.code(), &x.moves), (105, &only_fee(by, 1)));
                    same += (x.slot == r[won[0]].slot) as u32;
                }
            }
            let deadline = r[won[0]].time + 3600;
            let sol = if d.kind == SOL { 0 } else { d.c };
            assert_eq!(n.bytes(d.l()), record(&d, 2, deadline, 0, sol, 0));
            // Two people repay it at the same moment: only one pays.
            let two = [&takers[won[0]], stranger].map(|x| n.sign(&[x], &[d.repay(x.pubkey())]));
            let r = n.at_once(&two);
            let first = r[1].good() as usize;
            assert_eq!(r.iter().filter(|x| x.good()).count(), 1);
            let payers = [d.taker, stranger.pubkey()];
            assert_eq!(r[first].moves, n.sum(&d, &["repay"], payers[first], REPAID));
            assert_eq!((r[1 - first].code(), &r[1 - first].moves), (105, &only_fee(payers[1 - first], 1)));
            n.finish(&d, stranger, REPAID);
            races += 2;
            winners[won[0]] += 1;
        }
    }
    assert_eq!(races, 24);
    assert!(same > 0, "the losers were never in the same block");
    format!(
        "12 races for an offer (winners {winners:?}, {same} losers in the block of the winner), 12 double repayments"
    )
}

/// The maker replaces an offer (cancel and new create in one transaction) while somebody accepts it.
fn replaced_or_accepted(n: &Net) -> String {
    let k = n.people(3);
    let [maker, taker, stranger] = [&k[0], &k[1], &k[2]];
    let mut ends = [0; 2];
    // The delays in milliseconds decide the first two rounds; the others are open.
    for (i, wait) in [[0, 2000], [2000, 0], [0, 0], [0, 0], [30, 0], [0, 30], [0, 0], [0, 0]].into_iter().enumerate() {
        let old = deal(maker, taker, SHAPES[i % 4], 2 * i as u64, 3600);
        let new = Deal { id: old.id + 1, c: old.c + 1, r: old.r + 1, ..old };
        n.step(&old, &["create"], maker, 0);
        let replace = n.sign(&[maker], &[old.cancel(), prepare(old.maker, new.l()), new.create()]);
        let accept = n.sign(&[taker], &[old.accept()]);
        let [r, a] = scope(|s| {
            [(&replace, wait[0]), (&accept, wait[1])]
                .map(|(tx, x)| {
                    s.spawn(move || {
                        ms(x);
                        n.landed(&n.post(tx, false).unwrap())
                    })
                })
                .map(|t| t.join().unwrap())
        });
        assert!(r.good() != a.good(), "{r:?} {a:?}");
        if r.good() {
            assert_eq!((a.code(), &a.moves), (105, &only_fee(old.taker, 1)));
            assert_eq!(r.moves, n.sum(&new, &["create"], new.maker, 0));
            n.finish(&old, stranger, CANCEL);
            n.step(&new, &["cancel"], maker, CANCEL);
            n.finish(&new, stranger, CANCEL);
        } else {
            // The whole replacement has failed: there is no second offer.
            assert_eq!((r.code(), r.moves), (105, only_fee(old.maker, 1)));
            assert_eq!(a.moves, n.sum(&old, &["accept"], old.taker, 0));
            assert!(n.account(new.l()).is_null() && n.account(at(new.l())).is_null());
            n.step(&old, &["repay"], stranger, REPAID);
            n.finish(&old, stranger, REPAID);
        }
        ends[a.good() as usize] += 1;
    }
    assert!(ends[0] > 0 && ends[1] > 0);
    format!("8 rounds: {} replaced, {} accepted, never both", ends[0], ends[1])
}

/// The maker has his side only once: he replaces his offer with the payout of the old one in between, all in
/// one transaction. Without that payout the whole transaction fails, and the old offer stays.
fn replaced_with_the_same_money(n: &Net) -> String {
    let k = n.people(2);
    let [taker, stranger] = [&k[0], &k[1]];
    for shape in SHAPES {
        let maker = Keypair::new();
        let old = deal(&maker, taker, shape, 1, 3600);
        let new = Deal { id: 2, r: old.r + 1, ..old };
        let coin = if old.side == BORROWER { 1 - old.kind } else { old.kind };
        let side = owed(&old, CANCEL, coin);
        // Two deposits and some network fees come on top.
        let mut money = [2 * (n.rl + n.ru) + 10 * FEE + n.minimum(0), 0];
        money[coin as usize] += side;
        n.ok(&[&n.issuer], &n.fund(old.maker, money));
        n.ok(&[&n.issuer], &[prepare(n.issuer.pubkey(), old.maker)]);
        n.step(&old, &["create"], &maker, 0);
        let create = [prepare(old.maker, new.l()), new.create()];
        let all = |middle: &[I]| [&[old.cancel()], middle, &create].concat();
        n.no(1, &[&maker], &all(&[])); // System and Token: 1, not enough money
        assert_eq!(n.bytes(old.l())[0], 1);
        let payout = call(&old, if coin == SOL { "sol" } else { "usdc" }, old.maker, CANCEL);
        let r = n.ok(&[&maker], &all(&payout));
        let mut want = n.sum(&new, &["create"], old.maker, 0);
        add(&mut want, &n.expect(&old, if coin == SOL { "sol" } else { "usdc" }, old.maker, CANCEL));
        assert_eq!(r.moves, want);
        if coin == SOL {
            n.step(&old, &["usdc", "refund"], stranger, CANCEL);
        } else {
            n.step(&old, &["sol", "refund"], stranger, CANCEL);
        }
        n.empty(&old, CANCEL);
        n.step(&new, &["accept"], taker, 0);
        n.step(&new, &["repay"], stranger, REPAID);
        n.finish(&new, stranger, REPAID);
    }
    "4 offers replaced with the same money".into()
}

/// A repayment is sent around the deadline while the lender claims again and again.
fn around_the_deadline(n: &Net) -> String {
    // How many seconds before (-) or after the deadline, by the clock of the network, the borrower sends
    // his repayment, how many milliseconds more he waits, and when the lender begins to claim.
    let plans = [
        (-3, 0, -2),
        (-2, 0, -2),
        (-2, 300, -2),
        (-1, 0, -2),
        (-1, 0, -1),
        (0, 0, 0),
        (0, 0, 0),
        (0, 0, 0),
        (0, 0, 0),
        (0, 100, 0),
        (0, 0, 1),
        (0, 0, 2),
        (3, 0, -2),
    ];
    let k = n.people(3 * plans.len());
    let results: Vec<(u8, usize, bool, bool)> = scope(|s| {
        let all: Vec<_> = plans
            .iter()
            .enumerate()
            .map(|(i, plan)| {
                let k = &k[3 * i..];
                s.spawn(move || deadline_race(n, [&k[0], &k[1], &k[2]], SHAPES[i % 4], *plan))
            })
            .collect();
        all.into_iter().map(|t| t.join().unwrap()).collect()
    });
    let repaid = results.iter().filter(|x| x.0 == REPAID).count();
    let early: usize = results.iter().map(|x| x.1).sum();
    let after = results.iter().filter(|x| x.2).count();
    assert!(repaid > 0 && repaid < plans.len(), "only one kind of end");
    let close = results.iter().filter(|x| x.3).count();
    assert!(early >= 5 && close >= 5, "too few early claims or real races: {early}, {close}");
    format!(
        "{} loans: {repaid} repaid ({after} of them after the deadline), {} defaulted, {early} early claims \
         refused, {close} repayments in the same block as a claim",
        plans.len(),
        plans.len() - repaid
    )
}
fn deadline_race(n: &Net, k: [&Keypair; 3], shape: (u8, u8), plan: (i64, u64, i64)) -> (u8, usize, bool, bool) {
    let [maker, taker, stranger] = k;
    let d = deal(maker, taker, shape, 1, 8);
    n.step(&d, &["create"], maker, 0);
    let deadline = n.step(&d, &["accept"], taker, 0).time + 8;
    let (lender, borrower) = if d.side == LENDER { (maker, taker) } else { (taker, maker) };
    // The newest clock, of a block that is not yet confirmed.
    let clock = || {
        let v = n.get("getAccountInfo", json!([CLOCK.to_string(), {"encoding": "base64", "commitment": "processed"}]));
        i64::from_le_bytes(
            STANDARD.decode(v["value"]["data"][0].as_str().unwrap()).unwrap()[32..40].try_into().unwrap(),
        )
    };
    let wait = |t: i64| {
        while clock() < t {
            ms(30)
        }
    };
    let (claims, repay) = scope(|s| {
        let claims = s.spawn(|| {
            wait(deadline + plan.2);
            let one = |_| {
                let x = n.post(&n.sign(&[lender], &[d.claim()]), false).unwrap();
                ms(150);
                x
            };
            (0..24).map(one).collect::<Vec<_>>()
        });
        let repay = s.spawn(|| {
            wait(deadline + plan.0);
            ms(plan.1);
            n.post(&n.sign(&[borrower], &[d.repay(d.borrower())]), false).unwrap()
        });
        (claims.join().unwrap(), repay.join().unwrap())
    });
    let repay = n.landed(&repay);
    let (mut good, mut early, mut ended, mut close) = (0, 0, repay.time, false);
    for c in claims.iter().map(|x| n.landed(x)) {
        close |= c.slot == repay.slot;
        if c.good() {
            assert!(c.time >= deadline, "claimed too early");
            assert_eq!(c.moves, only_fee(d.lender(), 1));
            good += 1;
            ended = c.time;
        } else {
            assert_eq!(c.moves, only_fee(d.lender(), 1));
            // Too early, or already over. The one is never said instead of the other.
            match c.code() {
                107 => {
                    early += 1;
                    assert!(c.time < deadline)
                }
                x => assert_eq!(x, 105),
            }
        }
    }
    assert_eq!(good + repay.good() as usize, 1, "exactly one end");
    let end = if repay.good() { REPAID } else { DEFAULT };
    if repay.good() {
        assert_eq!(repay.moves, n.sum(&d, &["repay"], d.borrower(), REPAID))
    } else {
        assert_eq!((repay.code(), &repay.moves), (105, &only_fee(d.borrower(), 1)))
    }
    assert_eq!(n.bytes(d.l()), record(&d, end, deadline, ended, owed(&d, end, SOL), 0));
    n.finish(&d, stranger, end);
    (end, early, end == REPAID && ended >= deadline, close)
}

/// Six strangers send all payouts and the refund at the same moment: everybody is paid exactly once.
fn payouts_in_parallel(n: &Net) -> String {
    let total = AtomicU64::new(0);
    scope(|s| {
        for shape in SHAPES {
            let total = &total;
            s.spawn(move || {
                let k = n.people(8);
                let [maker, taker] = [&k[0], &k[1]];
                for end in [REPAID, DEFAULT, CANCEL] {
                    let d = deal(maker, taker, shape, end as u64, 0);
                    n.step(&d, &["create"], maker, 0);
                    if end == CANCEL {
                        n.step(&d, &["cancel"], maker, end);
                    } else {
                        n.step(&d, &["accept"], taker, 0);
                        let lender = if d.side == LENDER { maker } else { taker };
                        let (x, who) = if end == REPAID { ("repay", taker) } else { ("claim", lender) };
                        n.step(&d, &[x], who, end);
                    }
                    let mut list = vec![];
                    for x in &k[2..] {
                        for what in ["usdc", "sol", "refund"] {
                            list.push((what, x.pubkey(), n.sign(&[x], &call(&d, what, x.pubkey(), end))))
                        }
                    }
                    let r = n.at_once(&list.iter().map(|x| x.2.clone()).collect::<Vec<_>>());
                    // Everything that all of them moved together, without their fees.
                    let (mut sum, mut usdc, mut refunded) = (Moves::new(), 0, false);
                    for ((what, by, _), x) in list.iter().zip(&r) {
                        add(&mut sum, &x.moves);
                        moved(&mut sum, *by, SOL, FEE as i128);
                        match *what {
                            "usdc" if x.good() => usdc += 1,
                            "usdc" => assert_eq!(x.code(), 109),
                            "sol" => assert!(x.good()),
                            _ if x.good() => refunded = true,
                            _ => assert_eq!(x.code(), 105),
                        }
                    }
                    assert_eq!(usdc, 1);
                    if !refunded {
                        let x = n.step(&d, &["refund"], &k[2], end);
                        add(&mut sum, &x.moves);
                        moved(&mut sum, k[2].pubkey(), SOL, FEE as i128);
                    }
                    let mut want = Moves::new();
                    for x in ["usdc", "sol", "refund"] {
                        add(&mut want, &n.expect(&d, x, d.maker, end))
                    }
                    assert_eq!(sum, want);
                    n.empty(&d, end);
                    total.fetch_add(list.len() as u64, Relaxed);
                }
            });
        }
    });
    assert_eq!(total.load(Relaxed), 216);
    "12 loans, 216 payouts and refunds at once, everything paid exactly once".into()
}

/// Versioned transactions with a lookup table: a whole loan, and eight loans in one transaction.
fn lookup_table(n: &Net) -> String {
    let k = n.people(4);
    let [maker, taker, payer, stranger] = [&k[0], &k[1], &k[2], &k[3]];
    let m = maker.pubkey();
    let deals: Vec<_> = (0..9).map(|i| deal(maker, taker, (LENDER, USDC), i, 3600)).collect();
    let slot = n.get("getSlot", json!([{"commitment": "finalized"}])).as_u64().unwrap();
    let (key, bump) = K::find_program_address(&[m.as_ref(), &slot.to_le_bytes()], &TABLES);
    let new = [&[0, 0, 0, 0], &slot.to_le_bytes()[..], &[bump]].concat();
    let mut addresses = vec![SYSTEM, TOKEN, ATA, MINT, TREASURY, at(TREASURY)];
    addresses.extend([maker, taker, payer].iter().flat_map(|x| [x.pubkey(), at(x.pubkey())]));
    addresses.extend(deals.iter().flat_map(|d| [d.l(), at(d.l())]));
    n.ok(&[maker], &[ix(TABLES, vec![w(key), sr(m), s(m), ro(SYSTEM)], new)]);
    let mut last = 0;
    for part in addresses.chunks(20) {
        let mut data = [&[2, 0, 0, 0], &(part.len() as u64).to_le_bytes()[..]].concat();
        part.iter().for_each(|x| data.extend(x.as_ref()));
        last = n.ok(&[maker], &[ix(TABLES, vec![w(key), sr(m), s(m), ro(SYSTEM)], data)]).slot;
    }
    while n.get("getSlot", json!([{"commitment": "confirmed"}])).as_u64().unwrap() <= last + 1 {
        ms(100)
    }
    let table = [Table { key, addresses }];
    // Sends the list, and says how long it is with and without the table.
    let send = |who: &Keypair, list: &[I]| {
        let (by, hash, list) = (who.pubkey(), n.blockhash(), n.list(1_400_000, list));
        let legacy = Message::new_with_blockhash(&list, Some(&by), &hash);
        let legacy = Tx::try_new(VersionedMessage::Legacy(legacy), &[who]).unwrap();
        let v0 = v0::Message::try_compile(&by, &list, &table, hash).unwrap();
        assert_eq!(v0.address_table_lookups.len(), 1);
        let tx = Tx::try_new(VersionedMessage::V0(v0), &[who]).unwrap();
        let size = [&legacy, &tx].map(|x| bincode::serialize(x).unwrap().len());
        if size[0] > 1232 {
            let e = n.post(&legacy, true).expect_err("too long, but sent");
            assert!(e["message"].as_str().unwrap().contains("too large"), "{e}");
        }
        (n.ok_tx(&tx), size)
    };
    // One loan, step by step, with the exact changes.
    let d = &deals[0];
    let mut sizes = vec![];
    let all = [
        ("create", maker),
        ("accept", taker),
        ("repay", payer),
        ("usdc", stranger),
        ("sol", stranger),
        ("refund", stranger),
    ];
    for (x, who) in all {
        let (r, size) = send(who, &call(d, x, who.pubkey(), REPAID));
        assert_eq!(r.moves, n.sum(d, &[x], who.pubkey(), REPAID), "{x}");
        assert!(size[1] < size[0] || x == "refund" || x == "sol", "{x} {size:?}");
        sizes.push(format!("{x} {}/{}", size[0], size[1]));
    }
    n.empty(d, REPAID);
    // The other offers, accepted together, repaid together, and paid out together.
    let rest = &deals[1..];
    let mut long = 0;
    rest.iter().for_each(|d| {
        n.step(d, &["create"], maker, 0);
    });
    for (what, who) in [(&["accept"][..], taker), (&["repay"], payer), (&["usdc", "sol", "refund"], stranger)] {
        let by = who.pubkey();
        let list: Vec<I> =
            rest.iter().flat_map(|d| what.iter().flat_map(|x| call(d, x, by, REPAID)).collect::<Vec<_>>()).collect();
        let (r, size) = send(who, &list);
        let mut want = only_fee(by, 1);
        rest.iter().for_each(|d| what.iter().for_each(|x| add(&mut want, &n.expect(d, x, by, REPAID))));
        assert_eq!(r.moves, want, "{what:?}");
        long += (size[0] > 1232) as u32;
        sizes.push(format!("{}x{} {}/{}", rest.len(), what[0], size[0], size[1]));
    }
    rest.iter().for_each(|d| n.empty(d, REPAID));
    assert!(long > 0, "every list fits without the table too");
    format!("{} loans; bytes without/with the table: {}", deals.len(), sizes.join(", "))
}

/// An accept and a repayment are signed on paper (durable nonce) and sent much later, when the offer was
/// replaced and the loan was repaid by somebody else: nothing is paid.
fn signed_long_ago(n: &Net) -> String {
    let k = n.people(3);
    let [maker, taker, stranger] = [&k[0], &k[1], &k[2]];
    let t = taker.pubkey();
    const HASHES: K = K::from_str_const("SysvarRecentB1ockHashes11111111111111111111");
    const RENT: K = K::from_str_const("SysvarRent111111111111111111111111111111111");
    let nonces = [Keypair::new(), Keypair::new(), Keypair::new()];
    for x in &nonces {
        let space = [&[0, 0, 0, 0], &n.minimum(80).to_le_bytes()[..], &80u64.to_le_bytes(), SYSTEM.as_ref()].concat();
        let start = [&[6, 0, 0, 0], t.as_ref()].concat();
        n.ok(
            &[taker, x],
            &[
                ix(SYSTEM, vec![s(t), s(x.pubkey())], space),
                ix(SYSTEM, vec![w(x.pubkey()), ro(HASHES), ro(RENT)], start),
            ],
        );
    }
    let paper = |x: &Keypair, i: I| {
        let next = ix(SYSTEM, vec![w(x.pubkey()), ro(HASHES), sr(t)], vec![4, 0, 0, 0]);
        let hash: [u8; 32] = n.bytes(x.pubkey())[40..72].try_into().unwrap();
        let m = Message::new_with_blockhash(&[next, i], Some(&t), &hash.into());
        Tx::try_new(VersionedMessage::Legacy(m), &[taker]).unwrap()
    };
    let old = deal(maker, taker, (BORROWER, USDC), 1, 3600);
    let new = Deal { id: 2, r: old.p, ..old };
    n.step(&old, &["create"], maker, 0);
    let accept = paper(&nonces[0], old.accept());
    let replace = n.ok(&[maker], &[old.cancel(), prepare(old.maker, new.l()), new.create()]);
    assert_eq!(replace.moves, n.sum(&new, &["create"], new.maker, 0));
    let r = n.landed(&n.post(&accept, false).unwrap());
    assert_eq!((r.code(), r.moves), (105, only_fee(t, 1)));
    assert_eq!(n.bytes(new.l())[0], 1, "the new offer was accepted with an old signature");
    // An unused accept that still fits is as good as a fresh one.
    let accept = paper(&nonces[1], new.accept());
    ms(3000);
    let r = n.ok_tx(&accept);
    assert_eq!(r.moves, n.sum(&new, &["accept"], t, 0));
    let repay = paper(&nonces[2], new.repay(t));
    n.step(&new, &["repay"], stranger, REPAID);
    let r = n.landed(&n.post(&repay, false).unwrap());
    assert_eq!((r.code(), r.moves), (105, only_fee(t, 1)));
    n.finish(&old, stranger, CANCEL);
    n.finish(&new, stranger, REPAID);
    "old accept and old repayment refused, a fitting old accept works".into()
}

/// The taker has exactly what he needs, the network fee included, or one lamport less or more.
fn the_last_lamport(n: &Net) -> String {
    let k = n.people(2);
    let [maker, stranger] = [&k[0], &k[1]];
    let empty = n.minimum(0);
    for (i, more) in [0i64, -1, 1, empty as i64].into_iter().enumerate() {
        let taker = Keypair::new();
        let d = deal(maker, &taker, (BORROWER, SOL), i as u64, 3600);
        n.step(&d, &["create"], maker, 0);
        let have = (d.p + d.fee() + FEE) as i64 + more;
        n.ok(&[&n.issuer], &[sol(n.issuer.pubkey(), d.taker, have as u64)]);
        if more == 0 || more == empty as i64 {
            n.step(&d, &["accept"], &taker, 0);
            assert_eq!(n.bal(d.taker, SOL), more as i128);
            n.step(&d, &["repay"], stranger, REPAID);
            n.finish(&d, stranger, REPAID);
        } else {
            // Not enough money (System: 1), or a wallet that is neither empty nor above its minimum.
            let why = if more < 0 {
                json!({"InstructionError": [1, {"Custom": 1}]})
            } else {
                json!({"InsufficientFundsForRent": {"account_index": 0}})
            };
            n.refused(why, &[&taker], &[d.accept()]);
            assert_eq!(n.bytes(d.l())[0], 1, "the offer must stay open");
            n.step(&d, &["cancel"], maker, CANCEL);
            n.finish(&d, stranger, CANCEL);
        }
    }
    "the exact amount works, one lamport less or more is refused, a full minimum more works".into()
}

/// Somebody deploys a real program at the address of his own wallet in the middle of his loans.
/// As borrower, lender and maker he still gets his money, and he holds up nobody else.
fn program_wallet(n: &Net) -> String {
    let k = n.people(3);
    let [other, sponsor, stranger] = [&k[0], &k[1], &k[2]];
    let wallet = Keypair::new();
    let x = wallet.pubkey();
    n.ok(&[&n.issuer], &n.fund(x, WEALTH));
    let start = n.both(x);
    // Nine loans: he is maker or taker, borrower or lender, in both kinds.
    let mine = |shape, id| deal(&wallet, other, shape, id, 0);
    let his = |shape, id| deal(other, &wallet, shape, id, 0);
    let active: Vec<(Deal, u8)> = vec![
        (mine((BORROWER, SOL), 1), REPAID),
        (mine((BORROWER, USDC), 2), REPAID),
        (mine((LENDER, SOL), 3), REPAID),
        (mine((LENDER, USDC), 4), DEFAULT),
        (his((BORROWER, SOL), 5), REPAID),
        (his((BORROWER, USDC), 6), DEFAULT),
        (his((LENDER, USDC), 7), REPAID),
        (his((LENDER, SOL), 8), DEFAULT),
        (mine((LENDER, SOL), 9), DEFAULT),
    ];
    let mut book = Moves::new();
    let mut keep = |r: &Done| add(&mut book, &r.moves);
    for (d, _) in &active {
        let (m, t) = if d.maker == x { (&wallet, other) } else { (other, &wallet) };
        keep(&n.step(d, &["create"], m, 0));
        keep(&n.step(d, &["accept"], t, 0));
    }
    // And open offers: two that he will cancel, two that are accepted when he is a program.
    let open: Vec<_> = SHAPES.into_iter().zip(20..).map(|(s, id)| mine(s, id)).collect();
    for d in &open {
        keep(&n.step(d, &["create"], &wallet, 0));
    }
    // The deployment needs an empty address, so he moves his SOL away first.
    let left = n.bal(x, SOL) as u64;
    keep(&n.ok(&[sponsor, &wallet], &[sol(x, other.pubkey(), left)]));
    assert_eq!(n.bal(x, SOL), 0);
    for (name, key) in [("wallet", &wallet), ("sponsor", sponsor)] {
        std::fs::write(format!("{}/{name}.json", n.dir), format!("{:?}", key.to_bytes())).unwrap();
    }
    let url = format!("http://127.0.0.1:{}", n.port);
    let file = |name: &str| format!("{}/{name}.json", n.dir);
    let solana = |args: &[&str]| {
        let out = Command::new("solana")
            .args(["--config", &format!("{}/cli.yml", n.dir), "--url", &url, "--commitment", "confirmed"])
            .args(["--keypair", &file("sponsor")])
            .args(args)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    };
    let elf = std::env::var("LOAN_PROGRAM").unwrap();
    solana(&["program", "deploy", "--program-id", &file("wallet"), "--use-rpc", &elf]);
    let a = n.account(x);
    assert_eq!(
        (a["executable"].clone(), a["owner"].as_str()),
        (json!(true), Some("BPFLoaderUpgradeab1e11111111111111111111111"))
    );
    let program_rent = n.bal(x, SOL);

    // He signs his claims; another wallet pays the network fee, because a program cannot.
    let signed = |d: &Deal, what: &str, end: u8| {
        let r = n.ok(&[sponsor, &wallet], &call(d, what, x, end));
        let mut want = n.expect(d, what, x, end);
        add(&mut want, &only_fee(sponsor.pubkey(), 2));
        assert_eq!(r.moves, want, "{what} by the program wallet");
        r
    };
    for (d, end) in &active {
        if *end == REPAID {
            keep(&n.step(d, &["repay"], stranger, REPAID));
        } else if d.lender() == x {
            keep(&signed(d, "claim", DEFAULT));
        } else {
            keep(&n.step(d, &["claim"], other, DEFAULT));
        }
        for what in ["usdc", "sol", "refund"] {
            keep(&n.step(d, &[what], stranger, *end));
        }
        n.empty(d, *end);
    }
    for (i, d) in open.iter().enumerate() {
        let end = if i % 2 == 0 {
            // Accepted by the other one: borrowed SOL goes to the program.
            keep(&n.step(d, &["accept"], other, 0));
            keep(&n.step(d, &["repay"], other, REPAID));
            REPAID
        } else {
            keep(&signed(d, "cancel", CANCEL));
            CANCEL
        };
        for what in ["usdc", "sol", "refund"] {
            keep(&n.step(d, &[what], stranger, end));
        }
        n.empty(d, end);
    }
    let now = n.both(x);
    assert_eq!(now[0] - start[0] - program_rent, book[&(x, SOL)]);
    assert_eq!(now[1] - start[1], book.get(&(at(x), USDC)).copied().unwrap_or(0));

    // New deals as a program: with USDC everything works, SOL he can no longer pay himself.
    let taken = deal(other, &wallet, (LENDER, SOL), 30, 0); // he brings USDC and borrows SOL
    n.step(&taken, &["create"], other, 0);
    signed(&taken, "accept", 0);
    n.step(&taken, &["repay"], stranger, REPAID);
    n.finish(&taken, stranger, REPAID);
    let usdc_loan = deal(other, other, (LENDER, USDC), 31, 0);
    n.step(&usdc_loan, &["create"], other, 0);
    n.step(&usdc_loan, &["accept"], other, 0);
    signed(&usdc_loan, "repay", REPAID);
    n.finish(&usdc_loan, stranger, REPAID);
    // As maker he needs somebody who sends the storage deposit to the loan first.
    let made = mine((LENDER, USDC), 32);
    let p = sponsor.pubkey();
    n.ok(&[sponsor], &[prepare(p, made.l()), sol(p, made.l(), n.rl)]);
    let r = n.ok(&[sponsor, &wallet], &[made.create()]);
    let mut want = only_fee(p, 2);
    flow(&mut want, USDC, x, made.l(), made.p + made.fee());
    assert_eq!(r.moves, want);
    signed(&made, "cancel", CANCEL);
    n.finish(&made, stranger, CANCEL);
    // With SOL as his side: refused, and nothing is lost.
    let bad = deal(other, &wallet, (BORROWER, SOL), 33, 0);
    n.step(&bad, &["create"], other, 0);
    let why = json!({"InstructionError": [1, "InvalidArgument"]});
    n.refused(why, &[sponsor, &wallet], &[bad.accept()]);
    n.step(&bad, &["cancel"], other, CANCEL);
    n.finish(&bad, stranger, CANCEL);

    // Even when the program is closed again, his money still arrives.
    let last = [mine((LENDER, USDC), 40), deal(other, &wallet, (LENDER, SOL), 41, 0)];
    n.ok(&[sponsor], &[prepare(p, last[0].l()), sol(p, last[0].l(), n.rl)]);
    n.ok(&[sponsor, &wallet], &[last[0].create()]);
    n.step(&last[0], &["accept"], other, 0);
    n.step(&last[1], &["create"], other, 0);
    solana(&["program", "close", &x.to_string(), "--bypass-warning"]);
    n.step(&last[0], &["repay"], other, REPAID);
    n.finish(&last[0], stranger, REPAID);
    signed(&last[1], "accept", 0);
    n.step(&last[1], &["claim"], other, DEFAULT);
    n.finish(&last[1], stranger, DEFAULT);
    "19 loans around a wallet with a deployed program all paid out; only its own SOL payment is refused".into()
}

// ---------------------------------------------------------------- start

type Scene = (&'static str, fn(&Net) -> String);
const SCENES: [(&str, &[Scene]); 5] = [
    ("first", &[("missing_accounts", missing_accounts)]),
    ("rent", &[("rent_falls", rent_falls)]),
    (
        "life",
        &[
            ("lives", lives),
            ("sent_by_mistake", sent_by_mistake),
            ("false_signer", false_signer),
            ("around_the_deadline", around_the_deadline),
            ("signed_long_ago", signed_long_ago),
        ],
    ),
    (
        "races",
        &[
            ("sent_twice", sent_twice),
            ("competing_accepts", competing_accepts),
            ("replaced_or_accepted", replaced_or_accepted),
            ("replaced_with_the_same_money", replaced_with_the_same_money),
            ("payouts_in_parallel", payouts_in_parallel),
        ],
    ),
    (
        "wallets",
        &[("lookup_table", lookup_table), ("the_last_lamport", the_last_lamport), ("program_wallet", program_wallet)],
    ),
];

/// The USDC mint of the devnet with our own issuer.
fn genesis(dir: &str) {
    let i = issuer().pubkey();
    let mint = [&[1, 0, 0, 0], i.as_ref(), &[0; 8], &[6, 1, 1, 0, 0, 0], i.as_ref()].concat();
    assert_eq!(mint.len(), 82);
    let account = json!({"lamports": 1_000_000_000, "owner": TOKEN.to_string(), "executable": false, "rentEpoch": 0,
        "data": [STANDARD.encode(mint), "base64"]});
    std::fs::write(format!("{dir}/mint.json"), json!({"pubkey": MINT.to_string(), "account": account}).to_string())
        .unwrap();
    std::fs::write(format!("{dir}/issuer.json"), format!("{:?}", issuer().to_bytes())).unwrap();
    println!("{PROGRAM} {MINT} {i}");
}
/// The validator really runs the given files, and the loan program as on the mainnet: deployed by the
/// upgradeable loader, and nobody can change it (the authority is the key of zeros).
fn same_files(n: &Net) {
    for (k, name) in [(PROGRAM, "LOAN_PROGRAM"), (TOKEN, "LOAN_TOKEN"), (ATA, "LOAN_ATA")] {
        let file = std::fs::read(std::env::var(name).unwrap()).unwrap();
        assert_eq!(n.account(k)["executable"], true);
        let mut code = n.bytes(k);
        if code.len() == 36 {
            code = n.bytes(K::new_from_array(code[4..].try_into().unwrap()));
            assert!(k != PROGRAM || code[13..45] == [0; 32], "somebody can change it");
            code = code.split_off(45)
        } else {
            assert!(k != PROGRAM)
        }
        assert!(code == file, "{name}: the validator runs another file");
    }
}
fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args[1] == "genesis" {
        return genesis(&args[2]);
    }
    let mut n = Net::new(args[1].parse().unwrap(), args[2].clone());
    same_files(&n);
    println!("rent: {} for a loan, {} for a token account", n.rl, n.ru);
    let only = args.get(3).map(String::as_str).unwrap_or("all");
    let (bad, count) = (AtomicU64::new(0), AtomicU64::new(0));
    for (part, group) in SCENES {
        scope(|s| {
            for (name, scene) in group.iter().filter(|x| ["all", part, x.0].contains(&only)) {
                count.fetch_add(1, Relaxed);
                let (n, bad) = (&n, &bad);
                s.spawn(move || {
                    let start = Instant::now();
                    let r = catch_unwind(AssertUnwindSafe(|| scene(n)));
                    let time = start.elapsed().as_secs();
                    match r {
                        Ok(text) => println!("PASS {name} ({time} s): {text}"),
                        Err(_) => {
                            bad.fetch_add(1, Relaxed);
                            println!("FAIL {name} ({time} s)")
                        }
                    }
                });
            }
        });
        if part == "first" {
            // Also when that scene has failed or was left out.
            let i = n.issuer.pubkey();
            n.ok(&[&n.issuer], &[prepare(i, TREASURY), sol(i, TREASURY, 1_000_000_000)]);
        }
        // Everything after this runs with the lower rent.
        if part == "rent" && !["first", "missing_accounts"].contains(&only) {
            (n.rl, n.ru) = (n.lower_rent(), n.minimum(165));
            println!("rent: {} for a loan, {} for a token account", n.rl, n.ru);
        }
    }
    let (sent, refused) = (n.sent.load(Relaxed), n.refusals.load(Relaxed));
    println!("{sent} transactions in blocks read back, {refused} of them single refusals");
    let (bad, count) = (bad.load(Relaxed), count.load(Relaxed));
    println!("{} scenes passed, {bad} failed", count - bad);
    std::process::exit((bad > 0 || count == 0) as i32)
}
