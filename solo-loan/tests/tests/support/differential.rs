// The Lean process owns its state across the trace. Never seed it from a Rust result.
use super::*;
use std::io::{BufRead, BufReader, Write};
use std::process::{Child, ChildStdout, Command, Stdio};
struct Oracle {
    child: Child,
    output: BufReader<ChildStdout>,
    hits: [[usize; 2]; 11],
    environmental: usize,
}
impl Oracle {
    fn start() -> Self {
        let mut child = Command::new(std::env::var("LAKE").unwrap_or_else(|_| "lake".into()))
            .current_dir("../spec-lean")
            .args(["env", "lean", "--run", "Reference.lean"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let output = BufReader::new(child.stdout.take().unwrap());
        Self {
            child,
            output,
            hits: [[0; 2]; 11],
            environmental: 0,
        }
    }
    fn predict(&mut self, query: &str) -> Vec<i128> {
        let input = self.child.stdin.as_mut().unwrap();
        writeln!(input, "{query}").unwrap();
        input.flush().unwrap();
        let mut line = String::new();
        self.output.read_line(&mut line).unwrap();
        let r: Vec<i128> = line
            .split_whitespace()
            .map(|x| x.parse().unwrap())
            .collect();
        assert!(
            r.len() >= 18 && r.len() == 18 + 4 * r[17] as usize,
            "{line}"
        );
        r
    }
}
impl Drop for Oracle {
    fn drop(&mut self) {
        self.child.stdin.take();
        let status = self.child.wait().unwrap();
        if !std::thread::panicking() {
            assert!(status.success())
        }
    }
}
#[derive(Clone, Copy, Debug, PartialEq)]
enum Fault {
    None,
    Unsigned,
    WrongActor,
    Stale,
    NoSponsor,
    Redirect,
}
use Fault::None as Valid;
struct Trace<'a> {
    e: Env,
    oracle: &'a mut Oracle,
    first: bool,
    amounts: [u64; 3],
    history: Vec<String>,
    activation: i64,
    terminal: i64,
}
impl<'a> Trace<'a> {
    fn new(oracle: &'a mut Oracle, pair: u8, private: bool) -> Self {
        let mut e = Env::new(pair & 2 != 0, pair & 1 != 0);
        if private {
            e.d.allowed = e.d.n
        }
        Self {
            e,
            oracle,
            first: true,
            amounts: [P, R, C],
            history: vec![format!("pair={pair} private={private}")],
            activation: 0,
            terminal: 0,
        }
    }
    fn keys(&self) -> [K; 10] {
        let d = self.e.d;
        [
            SYSTEM,
            d.b,
            d.n,
            d.f,
            self.e.keys[4].pubkey(),
            d.l(),
            d.h(),
            d.l(),
            REV,
            REC,
        ]
    }
    fn balances(&self) -> [i128; 17] {
        let keys = self.keys();
        // slot coalesces native pledge and reserve, and keeps ATA lamports separate.
        let mut b = [0; 17];
        for i in [1, 2, 3, 4, 5, 6, 8, 9] {
            let k = keys[i];
            if i != 6 {
                b[slot(i, 0, 1)] = self.e.bal(k, false) as i128;
            }
            if let Some(acc) = self.e.vm.get_account(&at(k)) {
                b[slot(i, 1, 1)] = u64::from_le_bytes(acc.data[64..72].try_into().unwrap()) as i128;
                if i == 5 || i == 6 {
                    b[slot(10, 0, i - 4)] = acc.lamports as i128;
                }
            }
        }
        b
    }
    fn external(&mut self, label: &str, x: I) {
        self.history.push(label.into());
        self.e.send(vec![x], true)
    }
    fn call(&mut self, op: u8, param: u8, now: i64, fault: Fault) {
        let d = self.e.d;
        let keys = self.keys();
        let [p, r, c] = self.amounts;
        let action = if op == 4 && param == 1 { 10 } else { op };
        let actor = match op {
            0 | 1 => {
                if fault == Fault::WrongActor {
                    4
                } else {
                    1
                }
            }
            3 => {
                if fault == Fault::WrongActor {
                    4
                } else {
                    2
                }
            }
            4 => 4,
            _ => 0,
        };
        let mut deal = d;
        if op == 3 {
            deal.n = keys[actor]
        }
        let mut ix = deal.call(op, param, keys[4]);
        if op == 0 || op == 3 {
            for (offset, x) in [(11, p), (19, c), (27, r)] {
                ix.data[offset..offset + 8].copy_from_slice(&x.to_le_bytes())
            }
        }
        match fault {
            Fault::Unsigned => ix.accounts[1].is_signer = false,
            Fault::NoSponsor => ix.accounts[2].is_signer = false,
            Fault::WrongActor if op == 1 => ix.accounts[1] = s(keys[4]),
            Fault::Stale => ix.data[11] ^= 1,
            Fault::Redirect => ix.accounts[1] = w(REV),
            _ => (),
        }
        self.e.time(now);
        let rent = |len| self.e.vm.minimum_balance_for_rent_exemption(len);
        let live = rent(LEN);
        let drop = live - rent(END);
        let state = self.e.vm.get_account(&d.l());
        let reserve = rent(state.as_ref().map_or(LEN, |x| x.data.len()));
        let cost = live.saturating_sub(self.e.bal(d.l(), false));
        let source = if op == 6 || op == 8 { param } else { 0 };
        let selected = if source == 1 { d.l() } else { d.h() };
        let acc = self.e.vm.get_account(&at(selected));
        let bal = if source == 0 {
            self.e.bal(d.l(), false)
        } else {
            acc.as_ref().map_or(0, |x| {
                u64::from_le_bytes(x.data[64..72].try_into().unwrap())
            })
        };
        let proceeds = acc.as_ref().map_or(0, |x| x.lamports);
        let lender = self.e.vm.get_account(&at(d.n));
        let wrong = d.pt
            && lender
                .as_ref()
                .is_some_and(|x| &x.data[32..64] != d.n.as_ref());
        let frozen = d.pt && lender.as_ref().is_some_and(|x| x.data[108] == 2);
        // All other accounts are prepared, funded and fixed by construction. Do not mask
        // Step guards (including overflow, authorization and insufficient surplus).
        let feasible = (op != 7 || ix.accounts[1].pubkey == d.f)
            && (source == 0 || acc.is_some())
            && !(op == 4 && r > self.e.bal(keys[4], d.pt));
        let query = [
            self.first as i128,
            (d.allowed != SYSTEM) as i128,
            p as i128,
            r as i128,
            c as i128,
            d.pt as i128,
            d.ct as i128,
            d.deadline as i128,
            d.duration as i128,
            action as i128,
            now as i128,
            actor as i128,
            ix.accounts[1].is_signer as i128,
            (op == 0 && ix.accounts[2].is_signer) as i128,
            (fault != Fault::Stale) as i128,
            wrong as i128,
            frozen as i128,
            cost as i128,
            source as i128,
            drop as i128,
            bal as i128,
            reserve as i128,
            proceeds as i128,
            rent(165) as i128,
            feasible as i128,
        ]
        .map(|x| x.to_string())
        .join(" ");
        self.history.push(format!("{op}/{param}@{now} {fault:?}"));
        let trace = format!("seed=20261221 {:?} input={query}", self.history);
        struct OnFailure(String);
        impl Drop for OnFailure {
            fn drop(&mut self) {
                if std::thread::panicking() {
                    eprintln!("{}", self.0)
                }
            }
        }
        let _diagnostic = OnFailure(trace);
        let result = self.oracle.predict(&query);
        self.first = false;
        let accept = result[0] == 1;
        let mut expected = self.balances();
        for leg in result[18..].as_chunks::<4>().0 {
            let index = |k: i128| slot(k as usize, leg[2] as usize, source as usize);
            expected[index(leg[0])] -= leg[3];
            expected[index(leg[1])] += leg[3];
        }
        self.e.send(vec![ix], accept);
        assert_eq!(self.balances(), expected, "gross moves {:?}", &result[18..]);
        if accept && op == 3 {
            self.activation = now
        }
        if accept && matches!(op, 1 | 2 | 4 | 5) {
            self.terminal = now
        }
        assert_eq!(
            &result[7..17],
            &[
                1,
                3,
                if d.allowed == SYSTEM { 0 } else { 2 },
                p as i128,
                r as i128,
                c as i128,
                d.pt as i128,
                d.ct as i128,
                d.deadline as i128,
                d.duration as i128
            ]
        );
        let phase = result[1] as u8;
        if phase == 6 {
            assert_eq!(self.e.vm.get_account(&d.l()), state)
        } else {
            let live = phase < 2;
            let mut bytes = vec![0; if live { LEN } else { END }];
            bytes[..8].copy_from_slice(if live { b"SOLOLOAN" } else { b"SOLOEND1" });
            bytes[8..12].copy_from_slice(&[
                loan(&PROGRAM, &d.b, d.id).unwrap().1,
                phase,
                d.pt as u8,
                d.ct as u8,
            ]);
            bytes[16..48].copy_from_slice(d.b.as_ref());
            bytes[48..80].copy_from_slice(keys[result[2] as usize].as_ref());
            bytes[80..88].copy_from_slice(&d.id.to_le_bytes());
            let offset = if live { 192 } else { 96 };
            bytes[offset..offset + 32].copy_from_slice(d.f.as_ref());
            if live {
                bytes[160..192].copy_from_slice(d.allowed.as_ref());
                for (i, x) in [
                    p,
                    c,
                    r,
                    d.deadline as u64,
                    d.duration as u64,
                    self.activation as u64,
                    result[3] as u64,
                    result[6] as u64,
                ]
                .iter()
                .enumerate()
                {
                    bytes[88 + 8 * i..96 + 8 * i].copy_from_slice(&x.to_le_bytes())
                }
                assert_eq!(&result[4..6], &[0, 0]);
            } else {
                bytes[88..96].copy_from_slice(&self.terminal.to_le_bytes());
                bytes[128..136].copy_from_slice(&(result[5] as u64).to_le_bytes());
                bytes[136..144].copy_from_slice(&(result[4] as u64).to_le_bytes());
            }
            let after = self.e.vm.get_account(&d.l()).unwrap();
            assert_eq!(after.owner, PROGRAM);
            assert_eq!(after.data, bytes)
        }
        if accept && op == 8 {
            assert!(self.e.vm.get_account(&at(selected)).is_none())
        }
        self.oracle.hits[action as usize][accept as usize] += 1;
        self.oracle.environmental += usize::from(!feasible)
    }
}
fn slot(id: usize, asset: usize, source: usize) -> usize {
    match (asset, id) {
        (0, 1..=4) => id - 1,
        (0, 5 | 7) => 4,
        (0, 8 | 9) => id - 3,
        (0, 10) => 14 + source,
        (1, 1..=6) => id + 6,
        (1, 8 | 9) => id + 5,
        _ => panic!("bad movement"),
    }
}
pub(super) fn campaign() {
    let mut oracle = Oracle::start();
    let mut seed = 20261221u64;
    let mut next = || {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        seed >> 32
    };
    for pair in 0..4 {
        for restricted in [false, true] {
            for end in [1, 2, 4, 5] {
                let mut t = Trace::new(&mut oracle, pair, restricted);
                t.amounts[0] = [1, 99, 100, 101][pair as usize];
                t.call(0, 0, 100, Fault::Unsigned);
                t.call(0, 0, 100, Fault::NoSponsor);
                t.call(0, 0, 100, Valid);
                t.call(0, 0, 101, Valid);
                t.call(1, 0, 110, Fault::WrongActor);
                t.call(3, 0, 111, Fault::Unsigned);
                t.call(3, 0, 112, Fault::Stale);
                if restricted {
                    t.call(3, 0, 113, Fault::WrongActor)
                }
                t.call(2, 0, 199, Valid);
                if end == 2 {
                    t.call(1, 0, 200, Valid);
                    t.call(3, 0, 200, Valid);
                    t.call(3, 0, 201, Valid);
                    t.call(2, 0, 201, Valid)
                } else if end == 1 {
                    t.call(1, 0, 199, Valid)
                } else {
                    t.call(3, 0, 199, Valid);
                    t.call(3, 0, 199, Valid);
                    t.call(4, 0, 218, Fault::Unsigned);
                    t.call(5, 0, 218, Valid);
                    if end == 5 {
                        t.call(4, 0, 219, Valid);
                        t.call(4, 0, 220, Valid);
                        t.call(5, 0, 220, Valid)
                    } else {
                        t.call(4, 0, 218, Valid)
                    }
                }
                t.call(end, 0, 221, Valid);
                t.call(0, 0, 222, Valid);
                t.call(7, 0, 223, Fault::Redirect);
                t.call(7, 0, 224, Valid);
                t.call(7, 0, 225, Valid);
            }
            // Independent, monotone random traces, with successful setup and random suffixes.
            for j in 0..4 {
                let mut t = Trace::new(&mut oracle, pair, restricted);
                t.call(0, 0, 100, Valid);
                if j % 2 == 0 {
                    t.call(3, 0, 190, Valid)
                }
                let mut now = 190;
                for _ in 0..16 {
                    now += (next() % 4) as i64;
                    let op = (next() % 8) as u8;
                    let fault = if matches!(op, 1 | 3 | 4) && next() % 3 == 0 {
                        Fault::Unsigned
                    } else {
                        Valid
                    };
                    t.call(op, 0, now, fault)
                }
            }
        }
    }
    for pair in [2, 3] {
        let mut t = Trace::new(&mut oracle, pair, true);
        let d = t.e.d;
        let other = t.keys()[4];
        t.external(
            "prefund",
            solana_system_interface::instruction::transfer(&d.b, &d.l(), 1_000_000),
        );
        t.call(0, 0, 100, Valid);
        t.external(
            "donate",
            solana_system_interface::instruction::transfer(&d.b, &d.l(), 2_000_000),
        );
        t.external("pledge surplus", mint_to(d.f, d.l(), 7));
        t.call(6, 1, 101, Valid);
        t.call(3, 0, 102, Valid);
        t.call(4, 1, 103, Valid);
        t.external("wrong owner", change(d.n, d.n, other));
        let freeze = |tag| ix(TOKEN, vec![w(at(d.n)), ro(MINT), s(d.f)], vec![tag]);
        t.external("freeze", freeze(10));
        t.call(4, 1, 104, Valid);
        t.external("thaw", freeze(11));
        t.call(4, 0, 105, Valid);
        t.call(4, 1, 106, Valid);
        t.call(9, 0, 107, Valid);
        t.call(6, 0, 108, Valid);
        t.call(6, 0, 109, Valid);
        t.external("pending surplus", mint_to(d.f, d.h(), 33));
        t.call(6, 2, 110, Valid);
        t.call(6, 2, 111, Valid);
        t.call(8, 2, 112, Valid);
        t.external("restore", change(d.n, other, d.n));
        t.call(9, 0, 113, Valid);
        t.call(9, 0, 114, Valid);
        t.external(
            "extra lamports",
            solana_system_interface::instruction::transfer(&d.b, &at(d.h()), 1_000_000),
        );
        t.call(8, 2, 115, Valid);
        t.call(8, 2, 116, Valid);
        t.call(6, 0, 117, Valid);
        t.call(8, 1, 118, Valid);
        t.call(7, 0, 119, Valid)
    }
    for amounts in [
        [0, R, C],
        [P, 0, C],
        [P, R, 0],
        [u64::MAX, R, C],
        [P, u64::MAX, C],
    ] {
        let mut t = Trace::new(&mut oracle, 0, false);
        t.amounts = amounts;
        t.call(0, 0, 100, Valid);
        if amounts[1] == u64::MAX {
            t.call(3, 0, 101, Valid);
            t.call(4, 0, 102, Valid)
        }
    }
    for duration in [0, -1, i64::MAX, 1] {
        let mut t = Trace::new(&mut oracle, 0, false);
        t.e.d.duration = duration;
        t.call(0, 0, 100, Valid);
        if duration > 0 {
            t.call(3, 0, 101, Valid);
            if duration == 1 {
                t.call(5, 0, 102, Valid)
            }
        }
    }
    let mut t = Trace::new(&mut oracle, 0, false);
    t.call(0, 0, 199, Valid);
    t.call(2, 0, 200, Valid);
    for row in oracle.hits {
        assert!(row[0] > 0 && row[1] > 0, "{row:?}")
    }
    let count: usize = oracle.hits.iter().flatten().sum();
    assert!(count > 1000 && oracle.environmental > 0);
    println!(
        "DIFF seed=20261221 checked={count} environment={} reject_accept={:?}",
        oracle.environmental, oracle.hits
    )
}
