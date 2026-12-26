//! Special cases: stray coins, a USDC account made again, rent changes, tiny amounts, poor payers, broken
//! token accounts, one person in several roles, front running, unusual wallets, and compute units.
//!
//! Every scene asks the owner's two questions. `Scene` keeps books from the sentences of the design, and
//! after every single call every balance and all 129 bytes of the receipt must be exactly as booked.
//! Before a step of `run_after` that cancels, claims or pays something, the same call is tried for the
//! wrong person: only the right people get money.
//! Every scene ends in `done`: nothing is left inside, and the list of repairs is exactly the expected
//! one. A repair is only accepted as needed when the same call was refused without it.
use litesvm::LiteSVM;
use solana_account::Account;
use solana_instruction::Instruction as I;
use solana_transaction::{Message, Transaction, TransactionError};
use solo_loan_tests::{s as signer, *};
use std::collections::BTreeMap;

const SHAPES: [(u8, u8); 4] = [(0, 0), (0, 1), (1, 0), (1, 1)];
const REPAID: u8 = 3;
const DEFAULTED: u8 = 4;
const CANCELLED: u8 = 5;
const ENDS: [u8; 3] = [CANCELLED, REPAID, DEFAULTED];
/// The least an empty wallet can hold at the present rent.
const WALLET: u64 = 329_600;
const FEE: i128 = 5000;

/// A network where nobody's signature is checked, because the treasury is a vault without a key.
fn network() -> Env {
    thread_local!(static BASE: (LiteSVM, Vec<[u8; 64]>) = {
        let mut e = Env::new();
        let issuer = e.issuer();
        e.ok(&[usdc(issuer, TREASURY, 50_000_000_000)]);
        let vm = e.vm.with_sigverify(false).with_blockhash_check(false).with_transaction_history(0);
        (vm, e.keys.iter().map(|k| k.to_bytes()).collect())
    });
    BASE.with(|(vm, keys)| Env { vm: vm.clone(), keys: keys.iter().map(|k| k[..].try_into().unwrap()).collect() })
}
/// The network's refusal to leave less in `k` than an account of its size needs.
fn poor(k: K) -> No {
    No::Other(format!("rent of {k}"))
}

/// What makes a refused call work, and the one person who has to sign it.
struct Repair {
    who: K,
    what: &'static str,
    calls: Vec<I>,
}
struct Scene {
    e: Env,
    d: Deal,
    end: u8,
    payer: K,
    stranger: K,
    /// Who pays the network's fee: the issuer, who is outside the books, or a person of the scene.
    fee: K,
    /// The older rent rule, which other clusters may still have.
    strict: bool,
    start: BTreeMap<K, [i128; 2]>,
    gain: BTreeMap<K, [i128; 2]>,
    /// What is inside: money of the parties per coin, SOL of U, and all other SOL of L.
    inside: [u64; 2],
    u: u64,
    rest: u64,
    /// The receipt; the SOL owed in it is filled in from `inside`.
    record: Vec<u8>,
    repairs: Vec<String>,
    units: BTreeMap<&'static str, u64>,
}
impl Scene {
    fn new(side: u8, kind: u8, end: u8) -> Self {
        let e = network();
        let (d, p) = (e.deal(side, kind), e.people());
        Self::of(e, d, p[2], end)
    }
    fn of(e: Env, d: Deal, payer: K, end: u8) -> Self {
        let (stranger, fee) = (e.people()[3], e.issuer());
        let people = [d.maker, d.taker, payer, stranger, TREASURY];
        let start = people.map(|k| (k, [e.bal(k, SOL), e.bal(k, USDC)])).into();
        let gain = people.map(|k| (k, [0; 2])).into();
        let units = BTreeMap::new();
        Self { e, d, end, payer, stranger, fee, strict: false, start, gain, inside: [0; 2], u: 0, rest: 0, record: vec![], repairs: vec![], units }
    }

    // ------------------------------------------------------------ the calls
    fn send(&mut self, list: &[I]) -> Result<u64, No> {
        self.e.vm.expire_blockhash();
        let m = Message::new(list, Some(&self.fee));
        let keys = m.account_keys.clone();
        let look = |e: &Env| -> Vec<_> { keys[1..].iter().map(|k| e.vm.get_account(k)).collect() };
        let before = look(&self.e);
        if self.fee != self.e.issuer() {
            self.book(self.fee, SOL, -FEE)
        }
        match self.e.vm.send_transaction(Transaction::new_unsigned(m)) {
            Ok(x) => Ok(x.compute_units_consumed),
            Err(x) => {
                assert!(before == look(&self.e), "a refused call changed an account");
                Err(match x.err {
                    TransactionError::InsufficientFundsForRent { account_index } => poor(keys[account_index as usize]),
                    TransactionError::InstructionError(_, x) => match format!("{x:?}").strip_prefix("Custom(") {
                        Some(c) => No::Code(c.trim_end_matches(')').parse().unwrap()),
                        None => No::Other(format!("{x:?}")),
                    },
                    x => No::Other(format!("{x:?}")),
                })
            }
        }
    }
    #[track_caller]
    fn ok(&mut self, list: &[I]) -> u64 {
        self.send(list).unwrap_or_else(|x| panic!("{:?} end {}: refused: {x:?}", self.d, self.end))
    }
    #[track_caller]
    fn no(&mut self, why: No, list: &[I]) {
        assert_eq!(self.send(list), Err(why), "{:?} end {}", self.d, self.end)
    }
    fn call(&self, name: &str) -> I {
        let d = &self.d;
        match name {
            "prepare" => prepare(d.maker, d.l()),
            "create" => d.create(),
            "cancel" => d.cancel(),
            "accept" => d.accept(),
            "repay" => d.repay(self.payer),
            "claim" => d.claim(),
            "pay SOL" => d.pay(SOL, self.to(SOL)),
            "pay USDC" => d.pay(USDC, self.to(USDC)),
            "refund" => d.refund(),
            _ => panic!("{name}"),
        }
    }
    fn steps(&self, sol_first: bool) -> Vec<&'static str> {
        let mut v = vec!["prepare", "create"];
        v.extend(match self.end {
            CANCELLED => &["cancel"][..],
            REPAID => &["accept", "repay"],
            _ => &["accept", "claim"],
        });
        v.extend(if sol_first { ["pay SOL", "pay USDC"] } else { ["pay USDC", "pay SOL"] });
        v.push("refund");
        v
    }

    // ------------------------------------------------------------ the books, by the design
    fn book(&mut self, k: K, coin: u8, x: i128) {
        self.gain.get_mut(&k).expect("a person outside the books")[coin as usize] += x
    }
    fn coll(&self) -> u8 {
        1 - self.d.kind
    }
    /// What a side brings in: coin and amount.
    fn stake(&self, side: u8) -> (u8, u64) {
        if side == BORROWER { (self.coll(), self.d.c) } else { (self.d.kind, self.d.p + self.d.fee()) }
    }
    /// Who receives a coin at the end.
    fn to(&self, coin: u8) -> K {
        match (self.end, coin == self.d.kind) {
            (CANCELLED, _) => self.d.maker,
            (REPAID, true) | (DEFAULTED, false) => self.d.lender(),
            _ => self.d.borrower(),
        }
    }
    /// Who signs a call, and the coin and amount this person brings in.
    fn brings(&self, name: &str) -> Option<(K, u8, u64)> {
        let (k, (coin, x)) = match name {
            "create" => (self.d.maker, self.stake(self.d.side)),
            "accept" => (self.d.taker, self.stake(1 - self.d.side)),
            "repay" => (self.payer, (self.d.kind, self.d.r)),
            _ => return None,
        };
        Some((k, coin, x))
    }
    fn enter(&mut self, name: &str) {
        if let Some((k, coin, x)) = self.brings(name) {
            self.book(k, coin, -(x as i128));
            self.inside[coin as usize] += x
        }
    }
    fn leave(&mut self, k: K, coin: u8, x: u64) {
        self.book(k, coin, x as i128);
        self.inside[coin as usize] -= x
    }
    /// A lender's offer is repaid late, a borrower's in time. The claim comes in the first second allowed.
    fn wait(&mut self, name: &str) {
        let end = NOW + self.d.t as i64;
        match name {
            "claim" => self.e.time(end),
            "repay" if self.d.side == LENDER => self.e.time(end + 1),
            _ => (),
        }
    }
    /// The receipt after a call, from the table in the design.
    fn write(&mut self, name: &str) {
        let (d, now) = (self.d, self.e.vm.get_sysvar::<solana_clock::Clock>().unix_timestamp);
        match name {
            "create" => {
                let id = d.id.to_le_bytes();
                let bump = K::find_program_address(&[b"loan", d.maker.as_ref(), &id], &PROGRAM).1;
                self.record = [&[1], &d.terms()[..], &[0; 16], d.maker.as_ref(), d.maker.as_ref(), &id, &[bump], &[0; 9]].concat()
            }
            "accept" => {
                self.record[0] = 2;
                self.record[31..39].copy_from_slice(&(now + d.t as i64).to_le_bytes());
                self.record[47..79].copy_from_slice(d.borrower().as_ref());
                self.record[79..111].copy_from_slice(d.lender().as_ref())
            }
            "cancel" | "repay" | "claim" => {
                self.record[0] = self.end;
                self.record[39..47].copy_from_slice(&now.to_le_bytes())
            }
            "pay USDC" => self.record[128] = 1,
            _ => (),
        }
    }
    fn entry(&mut self, name: &str) {
        self.wait(name);
        self.write(name);
        let (d, min) = (self.d, self.e.minimum(LEN));
        match name {
            "prepare" => {
                self.u = self.e.minimum(165);
                self.book(d.maker, SOL, -(self.u as i128))
            }
            "create" => {
                let missing = min.saturating_sub(self.rest);
                self.book(d.maker, SOL, -(missing as i128));
                self.rest += missing
            }
            "accept" => {
                self.enter(name);
                self.leave(d.borrower(), d.kind, d.p);
                self.leave(TREASURY, d.kind, d.fee());
                return;
            }
            "pay SOL" => self.leave(self.to(SOL), SOL, self.inside[0]),
            "pay USDC" => {
                self.leave(self.to(USDC), USDC, self.inside[1]);
                self.rest += self.u;
                self.u = 0
            }
            "refund" => {
                let extra = self.rest.saturating_sub(min);
                self.book(d.maker, SOL, extra as i128);
                self.rest -= extra
            }
            _ => (),
        }
        self.enter(name)
    }
    /// Every balance is exactly as booked, and the loan knows what it owes.
    #[track_caller]
    fn check(&self, name: &str) {
        let (l, about) = (self.d.l(), format!("after {name}: {:?} end {}", self.d, self.end));
        for (k, had) in &self.start {
            let g = self.gain.get(k).copied().unwrap_or_default();
            assert_eq!([self.e.bal(*k, 0) - had[0], self.e.bal(*k, 1) - had[1]], g, "{k} {about}");
        }
        assert_eq!(self.e.lamports(l), self.rest + self.inside[0], "SOL in L {about}");
        assert_eq!((self.e.lamports(at(l)), self.e.usdc(l)), (self.u, self.inside[1]), "U {about}");
        let mut want = self.record.clone();
        if !want.is_empty() {
            want[120..128].copy_from_slice(&self.inside[0].to_le_bytes())
        }
        let is = self.e.vm.get_account(&l).filter(|a| a.owner == PROGRAM).map(|a| a.data).unwrap_or_default();
        assert_eq!(is, want, "the receipt {about}")
    }

    // ------------------------------------------------------------ one step
    /// Question 2: the same call for the other party (or a stranger, if one person is both) is refused,
    /// and the lender cannot claim one second early.
    #[track_caller]
    fn theft(&mut self, first: &[I], name: &str) {
        let (slot, right, coin) = match name {
            "cancel" => (0, self.d.maker, SOL),
            "claim" => (0, self.d.lender(), SOL),
            "pay SOL" if self.inside[0] > 0 => (1, self.to(SOL), SOL),
            "pay USDC" if self.inside[1] > 0 => (1, self.to(USDC), USDC),
            "refund" if self.rest > self.e.minimum(LEN) => (1, self.d.maker, SOL),
            _ => return,
        };
        let mut call = self.call(name);
        if name == "claim" {
            self.e.time(NOW + self.d.t as i64 - 1);
            self.no(No::Code(107), &[call.clone()]);
            self.wait(name)
        }
        let thief = [self.d.maker, self.d.taker, self.stranger].into_iter().find(|k| *k != right).unwrap();
        call.accounts[slot].pubkey = if coin == USDC { at(thief) } else { thief };
        self.no(No::Code(102), &[first, &[call]].concat())
    }
    /// The call works after `first`, in the same transaction.
    #[track_caller]
    fn run_after(&mut self, first: &[I], name: &'static str) {
        self.theft(first, name);
        let call = self.call(name);
        self.entry(name);
        let units = self.ok(&[first, &[call]].concat());
        let most = self.units.entry(name).or_default();
        *most = units.max(*most);
        self.check(name)
    }
    #[track_caller]
    fn run(&mut self, name: &'static str) {
        self.run_after(&[], name)
    }
    #[track_caller]
    fn run_all(&mut self, names: &[&'static str]) {
        for n in names {
            self.run(n)
        }
    }
    /// The call is refused with `why`, and works after a repair that only `fix.who` signs.
    #[track_caller]
    fn needs(&mut self, name: &'static str, why: No, fix: &Repair) {
        self.no(why, &[self.call(name)]);
        assert!(fix.calls.iter().flat_map(|i| &i.accounts).all(|a| !a.is_signer || a.pubkey == fix.who));
        self.run_after(&fix.calls, name);
        self.repairs.push(format!("{name}: {}", fix.what))
    }
    /// The call is refused because `k` would hold too little. Anybody can add exactly `missing`; one less
    /// is not enough.
    #[track_caller]
    fn short(&mut self, name: &'static str, k: K, missing: u64) {
        let (call, from) = (self.call(name), self.stranger);
        self.no(poor(k), std::slice::from_ref(&call));
        self.no(poor(k), &[sol(from, k, missing - 1), call]);
        self.book(from, SOL, -(missing as i128));
        if k == self.d.l() { self.rest += missing } else { self.book(k, SOL, missing as i128) }
        self.run_after(&[sol(from, k, missing)], name);
        self.repairs.push(format!("{name}: anybody adds {missing} lamports"))
    }
    /// Like `run`, but works out from the network's rent rule whether L needs extra SOL, and how much.
    #[track_caller]
    fn go(&mut self, name: &'static str) {
        let (before, min) = (self.rest + self.inside[0], self.e.minimum(LEN));
        let after = match name {
            "accept" if self.d.kind == SOL && self.d.side == LENDER => self.rest,
            "accept" if self.d.kind == USDC && self.d.side == LENDER => before + self.d.c,
            "repay" if self.d.kind == SOL => before + self.d.r,
            "pay SOL" => self.rest,
            "pay USDC" => before + self.u,
            _ => before,
        };
        let excused = if self.strict { before < min && after <= before } else { after >= before };
        if ["prepare", "create"].contains(&name) || after >= min || excused {
            self.run(name)
        } else {
            self.short(name, self.d.l(), min - after)
        }
    }
    /// Question 1: nothing is left inside, and exactly these repairs were needed.
    #[track_caller]
    fn done(&mut self, repairs: &[&str]) {
        self.check("the end");
        assert_eq!((self.inside, self.u), ([0; 2], 0), "locked: {:?}", self.d);
        let s = self.e.state(&self.d);
        assert_eq!((s[0], &s[120..]), (self.end, &[0, 0, 0, 0, 0, 0, 0, 0, 1][..]));
        assert!(self.rest <= self.e.minimum(LEN));
        assert_eq!(self.repairs, repairs, "{:?} end {}", self.d, self.end)
    }

    // ------------------------------------------------------------ things that happen outside
    fn stray_sol(&mut self, x: u64) {
        self.ok(&[sol(self.stranger, self.d.l(), x)]);
        self.book(self.stranger, SOL, -(x as i128));
        self.rest += x;
        self.check("stray SOL")
    }
    /// Sends USDC to the loan, and makes U first if there is none.
    fn stray_usdc(&mut self, x: u64) {
        let (from, l) = (self.stranger, self.d.l());
        self.ok(&[prepare(from, l), usdc(from, l, x)]);
        let deposit = self.e.minimum(165).saturating_sub(self.u);
        self.book(from, SOL, -(deposit as i128));
        self.book(from, USDC, -(x as i128));
        self.u += deposit;
        self.inside[1] += x;
        self.check("stray USDC")
    }
    /// `k` sends its SOL away and keeps `left`.
    fn keep(&mut self, k: K, left: u64) {
        let x = self.e.lamports(k) - left;
        self.ok(&[sol(k, self.stranger, x)]);
        self.book(k, SOL, -(x as i128));
        self.book(self.stranger, SOL, x as i128)
    }
}
fn every_scene() -> impl Iterator<Item = (u8, u8, u8, bool)> {
    let ends = |(s, k)| ENDS.into_iter().flat_map(move |e| [(s, k, e, true), (s, k, e, false)]);
    SHAPES.into_iter().flat_map(ends)
}

// ---------------------------------------------------------------- stray coins

fn orders(n: usize) -> Vec<Vec<usize>> {
    if n == 0 {
        return vec![vec![]];
    }
    let put = |v: Vec<usize>| (0..n).map(move |i| [&v[..i], &[n - 1], &v[i..]].concat());
    orders(n - 1).into_iter().flat_map(put).collect()
}
/// Both payouts, the refund, stray SOL and stray USDC in all 120 orders, then all of it once more.
#[test]
fn payouts_refunds_and_stray_coins_in_every_order() {
    let all = orders(5);
    assert_eq!(all.len(), 120);
    for (side, kind) in SHAPES {
        for end in ENDS {
            for order in &all {
                let mut s = Scene::new(side, kind, end);
                let first = s.steps(true);
                s.run_all(&first[..first.len() - 3]);
                let mut paid = false;
                for step in order.iter().copied().chain([0, 0, 3, 4, 0, 1, 1, 0, 2, 2]) {
                    match step {
                        0 => s.run("pay SOL"),
                        1 if s.u == 0 => s.no(No::Code(109), &[s.call("pay USDC")]),
                        1 => {
                            s.run("pay USDC");
                            paid = true
                        }
                        2 if s.inside[0] > 0 || !paid => s.no(No::Code(105), &[s.call("refund")]),
                        2 => s.run("refund"),
                        3 => s.stray_sol(5000),
                        _ => s.stray_usdc(77),
                    }
                }
                s.done(&[])
            }
        }
    }
}
fn thaw(issuer: K, k: K) -> Repair {
    Repair { who: issuer, what: "the issuer thaws it", calls: vec![stop(issuer, k, 11)] }
}
/// Stray coins before every single step of a life, and before all of them: SOL to the maker, USDC to the
/// receiver of the USDC payout, and neither changes what a party is owed.
#[test]
fn stray_coins_at_every_moment() {
    for (side, kind, end, sol_first) in every_scene() {
        for when in 1..8 {
            let mut s = Scene::new(side, kind, end);
            if when == s.steps(sol_first).len() {
                continue; // a cancelled offer has one step less
            }
            for (i, name) in s.steps(sol_first).into_iter().enumerate() {
                if i == when || (when == 7 && i > 0) {
                    s.stray_sol(400_000);
                    s.stray_usdc(1_234_567)
                }
                s.run(name)
            }
            if s.u > 0 {
                s.run_all(&["pay USDC", "refund"]) // U was made again after its payout
            }
            s.done(&[])
        }
    }
}
/// The usual end: both payouts and the refund in one transaction. If the USDC receiver's account is given
/// away, all three are refused together, and the SOL payout alone still works.
#[test]
fn the_usual_end_in_one_transaction() {
    for (side, kind, end, broken) in every_scene() {
        let mut s = Scene::new(side, kind, end);
        let steps = s.steps(false);
        let (first, last) = steps.split_at(steps.len() - 3);
        s.run_all(first);
        let list: Vec<I> = last.iter().map(|n| s.call(n)).collect();
        if broken && s.inside[1] > 0 {
            let fix = s.damage(s.to(USDC), Given);
            s.no(No::Code(109), &list);
            s.run("pay SOL");
            s.needs("pay USDC", No::Code(109), &fix);
            s.run("refund");
            s.done(&["pay USDC: the new owner gives it back"]);
            continue;
        }
        for name in last {
            s.entry(name)
        }
        s.ok(&list);
        s.done(&[])
    }
}
/// U made again after its payout: empty, with coins, with SOL, frozen, before and after the SOL payout.
#[test]
fn the_loans_usdc_account_made_again() {
    for (side, kind, end, sol_first) in every_scene() {
        for (coins, frozen) in [(0, false), (1, false), (5_000_000_000, false), (0, true), (1, true)] {
            let mut s = Scene::new(side, kind, end);
            let (steps, l, issuer) = (s.steps(false), s.d.l(), s.e.issuer());
            let n = steps.len();
            s.run_all(&steps[..n - 2]);
            if sol_first {
                s.run_all(&["pay SOL", "refund"])
            }
            // SOL alone at the address of the closed account is not an account to pay out.
            s.ok(&[sol(s.stranger, at(l), 1_000_000)]);
            s.book(s.stranger, SOL, -1_000_000);
            s.u = 1_000_000;
            s.no(No::Code(109), &[s.call("pay USDC")]);
            s.stray_usdc(coins);
            assert_eq!(s.u, 1_000_000);
            if frozen {
                s.ok(&[stop(issuer, l, 10)]);
            }
            // The SOL side and the refund do not wait for it.
            s.run_all(&["pay SOL", "refund"]);
            if frozen && coins > 0 {
                s.needs("pay USDC", No::Code(17), &thaw(issuer, l))
            } else {
                s.run("pay USDC")
            }
            s.run("refund");
            s.done(if frozen && coins > 0 { &["pay USDC: the issuer thaws it"] } else { &[] })
        }
    }
}

// ---------------------------------------------------------------- rent

const RATES: [u64; 5] = [696, 1322, 2575, 5080, 6960];

/// The rent changes before any step, from any rate to any other. The only repair is SOL for L, which
/// anybody can add, and `short` proves the exact amount.
fn rent_changes(strict: bool) {
    let mut table: BTreeMap<String, (u64, u64)> = BTreeMap::new();
    let mut lives = 0;
    for (side, kind, end, sol_first) in every_scene() {
        for from in RATES {
            for to in RATES {
                for when in 0..8 {
                    let mut s = Scene::new(side, kind, end);
                    let steps = s.steps(sol_first);
                    if when > steps.len() || (from == to && when > 0) {
                        continue;
                    }
                    if strict {
                        let mut f = LiteSVM::mainnet_feature_set();
                        f.deactivate(&K::from_str_const("BY4JhHLahVzS9ynfDz4exzGPbVXhFmJvEyMWsXbDBqME"));
                        s.e.vm = s.e.vm.with_feature_set(f);
                        s.strict = true
                    }
                    s.e.rent(from);
                    for (i, name) in steps.iter().enumerate() {
                        if i == when {
                            s.e.rent(to)
                        }
                        s.go(name)
                    }
                    s.e.rent(to);
                    s.go("refund"); // a later cut frees more, a later rise takes nothing
                    let repairs = s.repairs.clone();
                    if to <= from {
                        assert!(repairs.is_empty(), "a cut needs no repair")
                    }
                    for r in &repairs {
                        let (name, what) = r.split_once(": ").unwrap();
                        let x = what.split(' ').nth(2).unwrap().parse().unwrap();
                        let n = table.entry(name.into()).or_default();
                        *n = (n.0 + 1, n.1.max(x))
                    }
                    s.done(&words(&repairs));
                    lives += 1
                }
            }
        }
    }
    println!("older rent rule: {strict}. {lives} lives. Calls that needed SOL for L (times, most lamports): {table:?}");
    let names: Vec<&str> = table.keys().map(|k| &k[..]).collect();
    assert_eq!(names, if strict { vec!["accept", "pay SOL", "pay USDC"] } else { vec!["accept", "pay SOL"] });
}
#[test]
fn the_rent_changes_at_every_step() {
    rent_changes(false)
}
/// The same where SIMD-0392 is not active: also a USDC payout can need extra SOL there.
#[test]
fn the_rent_changes_under_the_older_rule() {
    rent_changes(true)
}
/// SOL that lies at the address before create: the maker pays only the difference and gets the rest back.
#[test]
fn a_prefunded_loan() {
    for (side, kind, end, sol_first) in every_scene() {
        for early in [0, 1, 661_774, 661_775, 661_776, 10_000_000_000] {
            let mut s = Scene::new(side, kind, end);
            let l = s.d.l();
            s.run("prepare");
            if early == 1 {
                // Nobody can send so little today; it could be there from other times.
                s.no(poor(l), &[sol(s.stranger, l, 1)]);
                s.e.vm.set_account(l, Account { lamports: 1, ..Default::default() }).unwrap();
                s.rest = 1
            } else if early > 1 {
                s.stray_sol(early)
            }
            let steps = s.steps(sol_first);
            s.run_all(&steps[1..]);
            assert_eq!(s.rest, 661_775);
            s.done(&[])
        }
    }
}

// ---------------------------------------------------------------- tiny amounts and poor wallets

/// Less SOL than an empty wallet needs, to an empty wallet: refused until somebody adds the difference.
#[test]
fn tiny_amounts_to_empty_wallets() {
    let mut refused = BTreeMap::new();
    for (side, kind, end, _) in every_scene().filter(|x| x.3) {
        for x in [1, WALLET - 1, WALLET] {
            for name in ["accept", "fee", "pay SOL", "refund"] {
                let mut s = Scene::new(side, kind, end);
                // The amount that goes to the empty wallet, and whose wallet it is.
                let (step, who) = match name {
                    "accept" if kind == SOL && end != CANCELLED => {
                        s.d.p = x;
                        (name, s.d.borrower())
                    }
                    "fee" if kind == SOL && end != CANCELLED => {
                        s.d.p = 100 * x;
                        ("accept", TREASURY)
                    }
                    "pay SOL" => {
                        (s.d.c, s.d.r) = (x, x);
                        if end == CANCELLED {
                            // P + fee = x, or 2, the least there is
                            s.d.p = (x - x.div_ceil(101)).max(1)
                        }
                        (name, s.to(SOL))
                    }
                    "refund" => (name, s.d.maker),
                    _ => continue,
                };
                let mut want = vec![];
                for now in s.steps(true) {
                    let amount = if step == "pay SOL" { s.inside[0] } else { x };
                    if now != step || amount == 0 {
                        s.run(now);
                        continue;
                    }
                    if step == "refund" {
                        // The first refund is large enough; a later one brings only stray SOL.
                        s.run(step);
                        s.stray_sol(x)
                    }
                    s.keep(who, 0);
                    if amount < WALLET {
                        s.short(step, who, WALLET - amount);
                        want.push(format!("{step}: anybody adds {} lamports", WALLET - amount));
                        *refused.entry(name).or_insert(0) += 1
                    } else {
                        s.run(step)
                    }
                }
                s.done(&words(&want))
            }
        }
    }
    // Two amounts each: 4 scenes lend SOL, 8 end with SOL for somebody, all 12 have a refund.
    assert_eq!(refused, [("accept", 8), ("fee", 8), ("pay SOL", 16), ("refund", 24)].into());
}
fn words(v: &[String]) -> Vec<&str> {
    v.iter().map(|x| &x[..]).collect()
}
/// Whoever pays SOL must end with nothing or with the minimum of an empty wallet, also after a rent rise.
/// The payer can repair it alone, by sending the rest away in the same transaction.
#[test]
fn a_payer_left_with_too_little() {
    let mut refused = BTreeMap::new();
    for (side, kind, end, alone) in every_scene() {
        for name in ["create", "accept", "repay"] {
            for (rate, left) in [(2575, 0), (2575, 1), (2575, WALLET - 1), (2575, WALLET), (5080, 0), (5080, WALLET), (5080, 650_239), (5080, 650_240)] {
                let mut s = Scene::new(side, kind, end);
                let steps = s.steps(true);
                let Some(n) = steps.iter().position(|x| *x == name) else { continue };
                for x in &steps[..n] {
                    s.go(x)
                }
                s.e.rent(rate);
                let (who, coin, x) = s.brings(name).unwrap();
                let cost = if coin == SOL { x } else { 0 } + if name == "create" { s.e.minimum(LEN) } else { 0 };
                if cost == 0 {
                    continue;
                }
                let least = 128 * rate;
                // One lamport less than the cost is refused by the System program.
                s.keep(who, cost - 1);
                s.no(No::Code(1), &[s.call(name)]);
                s.ok(&[sol(s.stranger, who, left + 1)]);
                s.book(s.stranger, SOL, -(left as i128 + 1));
                s.book(who, SOL, left as i128 + 1);
                let mut want = vec![];
                if left == 0 || left >= least {
                    s.go(name)
                } else if alone {
                    s.book(who, SOL, -(left as i128));
                    s.book(s.stranger, SOL, left as i128);
                    let what = "the payer sends the rest away";
                    s.needs(name, poor(who), &Repair { who, what, calls: vec![sol(who, s.stranger, left)] });
                    want.push(format!("{name}: {what}"))
                } else {
                    s.short(name, who, least - left);
                    want.push(format!("{name}: anybody adds {} lamports", least - left))
                }
                *refused.entry(name).or_insert(0) += want.len();
                for x in &steps[n + 1..] {
                    s.go(x)
                }
                // After the rent rise L itself can also need SOL, as shown above.
                if rate > 2575 && name != "create" {
                    want.extend(s.repairs.iter().filter(|r| r.starts_with("pay SOL")).cloned())
                }
                s.done(&words(&want))
            }
        }
    }
    // 4 bad remainders, 2 repairs: 12 scenes create, the taker brings SOL in 4, and 2 repay SOL.
    assert_eq!(refused, [("create", 96), ("accept", 32), ("repay", 16)].into());
}
/// The payer also pays the network's fee. A refused attempt costs that fee, so an exact balance is then short.
#[test]
fn a_poor_payer_that_also_pays_the_fee() {
    for side in [BORROWER, LENDER] {
        for left in [0, 1] {
            let mut s = Scene::new(side, SOL, REPAID);
            s.run_all(&["prepare", "create", "accept"]);
            let (who, r, fee) = (s.payer, s.d.r, FEE as u64);
            s.keep(who, r + fee + left);
            s.fee = who;
            if left == 1 {
                s.no(poor(who), &[s.call("repay")]);
                assert_eq!(s.e.lamports(who), r + 1);
                s.no(No::Code(1), &[s.call("repay")]);
                assert_eq!(s.e.lamports(who), r + 1 - fee);
                // Somebody gives the two lost fees, less the lamport that was too many.
                s.fee = s.e.issuer();
                s.ok(&[sol(s.stranger, who, 2 * fee - 1)]);
                s.book(s.stranger, SOL, 1 - 2 * FEE);
                s.book(who, SOL, 2 * FEE - 1);
                s.fee = who
            }
            s.run("repay");
            assert_eq!(s.e.lamports(who), 0);
            s.fee = s.e.issuer();
            s.run_all(&["pay SOL", "pay USDC", "refund"]);
            s.done(&[])
        }
    }
}

// ---------------------------------------------------------------- broken token accounts

#[derive(Clone, Copy, PartialEq, Debug)]
enum Broken {
    Frozen,
    Given,
    Closed,
    Delegated,
    CloseAuthority,
}
use Broken::*;
impl Scene {
    /// How a call uses the USDC account of `k`: Some(true) money leaves it, Some(false) it receives.
    /// By the design nothing else may matter.
    fn uses(&self, name: &str, k: K) -> Option<bool> {
        let brought = self.brings(name).filter(|x| x.1 == USDC && x.2 > 0);
        let sent = match name {
            "accept" => self.d.kind == USDC,
            "pay USDC" => self.inside[1] > 0,
            _ => false,
        };
        if k == self.d.l() {
            return (brought.is_some() || sent).then_some(false);
        }
        if brought.is_some_and(|x| x.0 == k) {
            return Some(true);
        }
        let gets = match name {
            "accept" => k == self.d.borrower() || k == TREASURY,
            _ => k == self.to(USDC),
        };
        (sent && gets).then_some(false)
    }
    /// Breaks the USDC account of `k`. Returns the repair, which is empty where none can be needed.
    fn damage(&mut self, k: K, how: Broken) -> Repair {
        let (x, issuer, has) = (self.stranger, self.e.issuer(), self.e.usdc(k));
        let token = |accounts, data| vec![ix(TOKEN, accounts, data)];
        let (harm, fix) = match how {
            Frozen => (vec![stop(issuer, k, 10)], thaw(issuer, k)),
            Given => (vec![give_account(k, k, x)], Repair { who: x, what: "the new owner gives it back", calls: vec![give_account(k, x, k)] }),
            Closed => {
                let close = ix(TOKEN, vec![w(at(k)), w(x), sr(k)], vec![9]);
                let calls = vec![prepare(x, k), usdc(x, k, has)];
                (vec![usdc(k, x, has), close], Repair { who: x, what: "anybody makes it again", calls })
            }
            Delegated => {
                let all = [&[4], &u64::MAX.to_le_bytes()[..]].concat();
                (token(vec![w(at(k)), ro(x), sr(k)], all), Repair { who: x, what: "", calls: vec![] })
            }
            CloseAuthority => {
                let to_x = [&[6, 3, 1], x.as_ref()].concat();
                (token(vec![w(at(k)), sr(k)], to_x), Repair { who: x, what: "", calls: vec![] })
            }
        };
        self.ok(&harm);
        fix
    }
}
/// The USDC account of each person, of the treasury and of the loan is broken all the time. It is repaired
/// only for the calls that move USDC through it, and broken again at once. All other calls work.
#[test]
fn a_broken_account_stops_only_the_calls_that_use_it() {
    let mut table: BTreeMap<String, BTreeMap<String, u32>> = BTreeMap::new();
    for (side, kind, end, sol_first) in every_scene() {
        for victim in ["maker", "taker", "payer", "treasury", "loan"] {
            for how in [Frozen, Given, Closed, Delegated, CloseAuthority] {
                if victim == "loan" && how != Frozen {
                    continue; // only the loan itself could do that, and it never does
                }
                let mut s = Scene::new(side, kind, end);
                let k = match victim {
                    "maker" => s.d.maker,
                    "taker" => s.d.taker,
                    "payer" => s.payer,
                    "treasury" => TREASURY,
                    _ => s.d.l(),
                };
                let steps = s.steps(sol_first);
                s.run("prepare");
                let mut fix = s.damage(k, how);
                let mut want = vec![];
                for name in &steps[1..] {
                    let use_ = s.uses(name, k).filter(|_| !fix.calls.is_empty());
                    let Some(source) = use_ else {
                        // Balances of a closed account are with the stranger until it is made again.
                        s.quiet(how == Closed, k, &fix.calls, name);
                        continue;
                    };
                    let why = match (how, source) {
                        (Frozen, _) => No::Code(17),
                        (Given, true) => No::Code(4),
                        (Closed, true) => No::Other("InvalidAccountData".into()),
                        _ => No::Code(109),
                    };
                    s.needs(name, why, &fix);
                    want.push(format!("{name}: {}", fix.what));
                    *table.entry(format!("{victim} {how:?}, {}", fix.what)).or_default().entry(name.to_string()).or_default() += 1;
                    if s.e.exists(at(k)) {
                        fix = s.damage(k, how)
                    }
                }
                if victim != "loan" && !fix.calls.is_empty() {
                    s.ok(&fix.calls); // for the last look at the books
                }
                s.done(&words(&want))
            }
        }
    }
    for (k, v) in &table {
        println!("{k}: {v:?}")
    }
    assert!(!table.keys().any(|k| k.contains("Delegated") || k.contains("CloseAuthority")));
}
impl Scene {
    /// Runs a call that does not use the broken account of `k`. If it was closed, it is made again for a
    /// moment to compare the books, and closed again.
    fn quiet(&mut self, closed: bool, k: K, fix: &[I], name: &'static str) {
        if !closed {
            return self.run(name);
        }
        let call = self.call(name);
        self.entry(name);
        self.ok(&[call]);
        self.ok(fix);
        self.check(name);
        self.damage(k, Closed);
    }
}
/// The issuer never thaws the loan's account. Only the USDC in it stays; all SOL that is owed comes out,
/// and an unpaid loan of USDC still gives the collateral to the lender.
#[test]
fn a_loan_account_that_stays_frozen() {
    for (side, kind, end, sol_first) in every_scene() {
        let mut s = Scene::new(side, kind, end);
        let steps = s.steps(sol_first);
        let issuer = s.e.issuer();
        let started = if end == CANCELLED { 2 } else { 3 };
        s.run_all(&steps[..started]);
        s.ok(&[stop(issuer, s.d.l(), 10)]);
        let frozen = No::Code(17);
        if end == REPAID && kind == USDC {
            // A repayment is impossible, so the lender can claim at the deadline.
            s.no(frozen.clone(), &[s.call("repay")]);
            s.end = DEFAULTED;
            s.run("claim")
        } else {
            s.run(steps[started])
        }
        s.run("pay SOL");
        if s.inside[1] == 0 {
            s.run_all(&["pay USDC", "refund"]);
            s.done(&[]);
            continue;
        }
        s.no(frozen.clone(), &[s.call("pay USDC")]);
        s.no(No::Code(105), &[s.call("refund")]);
        assert_eq!(s.inside, [0, if end == CANCELLED { s.stake(side).1 } else { s.d.c }]);
        s.needs("pay USDC", frozen, &thaw(issuer, s.d.l()));
        s.run("refund");
        s.done(&["pay USDC: the issuer thaws it"])
    }
}
/// USDC from the account of somebody else, by an allowance: exact, and one too little. An owner that gave
/// an allowance to itself is limited by it too (a rule of the Token program), until it takes it back.
#[test]
fn a_source_by_allowance() {
    for name in ["create", "accept", "repay"] {
        for (side, kind) in SHAPES {
            for own in [false, true] {
                let mut s = Scene::new(side, kind, REPAID);
                let steps = s.steps(true);
                let n = steps.iter().position(|x| *x == name).unwrap();
                s.run_all(&steps[..n]);
                let (who, coin, x) = s.brings(name).unwrap();
                if coin == SOL {
                    continue;
                }
                let from = if own { who } else { s.stranger };
                let allow = |x: u64| ix(TOKEN, vec![w(at(from)), ro(who), sr(from)], [&[4], &x.to_le_bytes()[..]].concat());
                let mut call = s.call(name);
                call.accounts[3] = w(at(from));
                if !own {
                    s.no(No::Code(4), &[call.clone()])
                }
                s.no(No::Code(1), &[allow(x - 1), call.clone()]);
                s.entry(name);
                s.book(who, USDC, x as i128);
                s.book(from, USDC, -(x as i128));
                let revoke = ix(TOKEN, vec![w(at(from)), sr(from)], vec![5]);
                s.ok(&if own { vec![allow(x - 1), revoke, call] } else { vec![allow(x), call] });
                s.check(name);
                s.run_all(&steps[n + 1..]);
                s.done(&[])
            }
        }
    }
}

// ---------------------------------------------------------------- one person in several roles

/// Maker, taker, payer and treasury fall together in every way. Every balance is exact after every call.
#[test]
fn the_same_person_in_several_roles() {
    for (side, kind, end, sol_first) in every_scene() {
        // 0 to 2 are people, 9 is the treasury: maker, taker, payer.
        for roles in [[0, 0, 2], [0, 0, 0], [0, 1, 0], [0, 1, 1], [9, 1, 2], [0, 9, 2], [0, 1, 9], [9, 1, 9], [0, 9, 9], [9, 9, 2], [9, 9, 9]] {
            let e = network();
            let [maker, taker, payer] = roles.map(|i| if i == 9 { TREASURY } else { e.people()[i] });
            let d = Deal { maker, taker, ..e.deal(side, kind) };
            let mut s = Scene::of(e, d, payer, end);
            let steps = s.steps(sol_first);
            s.run_all(&steps);
            s.done(&[])
        }
    }
}

// ---------------------------------------------------------------- front running

/// A signed accept or repay does nothing at a loan with other terms or another borrower, even when all
/// accounts are exchanged for the right ones of that loan.
#[test]
fn a_signed_call_sent_to_another_loan() {
    for (side, kind) in SHAPES {
        let signed = network().deal(side, kind);
        for other in 0..12 {
            let mut s = Scene::new(side, kind, REPAID);
            let signed = Deal { maker: s.d.maker, taker: s.d.taker, ..signed };
            s.d.id = 8;
            let (first, second) = (s.d.maker, s.d.taker);
            match other {
                0 => s.d.side ^= 1,
                1 => s.d.kind ^= 1,
                2 => s.d.p += 1,
                3 => s.d.p -= 1,
                4 => s.d.c += 1,
                5 => s.d.c -= 1,
                6 => s.d.r += 1,
                7 => s.d.r -= 1,
                8 => s.d.t += 1,
                9 => s.d.t -= 1,
                10 => (s.d.maker, s.d.taker) = (second, first), // same terms, other people
                _ => (),                                        // same terms, same people
            }
            s.run_all(&["prepare", "create"]);
            let sent = |mut own: I, data: Vec<u8>| {
                own.data = data;
                own
            };
            let accept = sent(s.call("accept"), signed.accept().data);
            if other < 10 {
                s.no(No::Code(106), &[accept])
            } else {
                assert_eq!(accept, s.call("accept")) // exactly the deal that was signed
            }
            s.run("accept");
            let repay = sent(s.call("repay"), signed.repay(s.payer).data);
            if other < 11 {
                s.no(No::Code(106), &[repay])
            } else {
                assert_eq!(repay, s.call("repay"))
            }
            s.run_all(&["repay", "pay SOL", "pay USDC", "refund"]);
            s.done(&[])
        }
    }
}
/// Two people want the same thing at the same time: the second is refused and keeps its money.
#[test]
fn the_second_one_is_too_late() {
    for (side, kind, end, sol_first) in every_scene() {
        let mut s = Scene::new(side, kind, end);
        let late = Deal { taker: s.payer, ..s.d };
        s.run_all(&["prepare", "create"]);
        let steps = s.steps(sol_first);
        let closing = steps[steps.len() - 4];
        if end != CANCELLED {
            s.run("accept");
            s.no(No::Code(105), &[late.accept()]);
            s.no(No::Code(105), &[s.d.cancel()])
        }
        s.run(closing);
        s.e.time(NOW + s.d.t as i64);
        for call in [late.accept(), s.d.accept(), s.d.cancel(), s.d.repay(s.payer), s.d.repay(s.d.borrower()), s.d.claim()] {
            s.no(No::Code(105), &[call]);
            s.check("a late call")
        }
        s.run_all(&steps[steps.len() - 3..]);
        s.done(&[])
    }
}

// ---------------------------------------------------------------- unusual wallets

/// System: Allocate 10 bytes.
fn give_data(k: K) -> I {
    ix(SYSTEM, vec![signer(k)], [&[8, 0, 0, 0], &10u64.to_le_bytes()[..]].concat())
}
/// A wallet that gets data, another owner or a program of its own during the loan still receives its SOL
/// and can still cancel and claim. It cannot bring SOL, so somebody else repays.
#[test]
fn a_wallet_that_is_no_longer_plain() {
    let path = std::env::var("LOAN_TOKEN").unwrap_or("../artifacts/token-fixtures/p-token-1.0.0.so".into());
    let elf = std::fs::read(path).unwrap();
    for (side, kind, end, sol_first) in every_scene() {
        for change in ["data", "owner", "program"] {
            for maker in [true, false] {
                if !maker && end == CANCELLED {
                    continue; // there is no taker
                }
                let mut s = Scene::new(side, kind, end);
                let k = if maker { s.d.maker } else { s.d.taker };
                for name in s.steps(sol_first) {
                    s.run(name);
                    if name != if maker { "create" } else { "accept" } {
                        continue;
                    }
                    match change {
                        "data" => {
                            s.ok(&[give_data(k)]);
                        }
                        "owner" => {
                            s.ok(&[ix(SYSTEM, vec![signer(k)], [&[1, 0, 0, 0], MINT.as_ref()].concat())]);
                        }
                        _ => {
                            let lamports = s.e.lamports(k);
                            s.e.vm.add_program(k, &elf).unwrap();
                            let a = s.e.vm.get_account(&k).unwrap();
                            assert!(a.executable);
                            s.e.vm.set_account(k, Account { lamports, ..a }).unwrap()
                        }
                    }
                    if name == "accept" && kind == SOL {
                        let why = if change == "owner" { "ExternalAccountLamportSpend" } else { "InvalidArgument" };
                        s.no(No::Other(why.into()), &[s.d.repay(k)])
                    }
                }
                s.done(&[])
            }
        }
    }
}
/// A maker with data can offer USDC, but only when the loan's address already holds its minimum.
#[test]
fn a_maker_with_data() {
    for (side, kind) in [(BORROWER, SOL), (LENDER, USDC)] {
        for end in ENDS {
            let mut s = Scene::new(side, kind, end);
            s.run("prepare");
            s.ok(&[give_data(s.d.maker)]);
            s.no(No::Other("InvalidArgument".into()), &[s.d.create()]);
            s.stray_sol(661_774);
            s.no(No::Other("InvalidArgument".into()), &[s.d.create()]);
            s.ok(&[sol(s.stranger, s.d.l(), 1)]);
            s.book(s.stranger, SOL, -1);
            s.rest += 1;
            let steps = s.steps(true);
            s.run_all(&steps[1..]);
            s.done(&[])
        }
    }
}

// ---------------------------------------------------------------- compute units

/// How many addresses are tried until the right one is found, 1500 units each.
fn tries(seeds: &[&[u8]], program: &K) -> u64 {
    256 - K::find_program_address(seeds, program).1 as u64
}
fn ata_tries(k: K) -> u64 {
    tries(&[k.as_ref(), TOKEN.as_ref(), MINT.as_ref()], &ATA)
}
/// A report, not a limit: the most units per action over all shapes and ends.
#[test]
fn compute_units() {
    let key = |i: u64| {
        let mut k = [7; 32];
        k[..8].copy_from_slice(&i.to_le_bytes());
        K::new_from_array(k)
    };
    let l_tries = |m: K, id: u64| tries(&[b"loan", m.as_ref(), &id.to_le_bytes()], &PROGRAM) + ata_tries(loan(m, id));
    // Ten ordinary sets of keys, one where every address is found at once, and the worst of many.
    const MANY: u64 = 20_000;
    let mut people: Vec<(u64, K)> = (0..MANY).map(|i| (ata_tries(key(i)), key(i))).collect();
    people.sort();
    let lucky = [people[0].1, people[1].1];
    let unlucky = [people[people.len() - 1].1, people[people.len() - 2].1];
    let id = |m: K, worst: bool| (0..MANY).max_by_key(|i| if worst { l_tries(m, *i) } else { 1000 - l_tries(m, *i) }).unwrap();
    let ordinary = (0..10).map(|i| ([key(MANY + 2 * i), key(MANY + 2 * i + 1)], i));
    let sets = [
        ("lucky", vec![(lucky, id(lucky[0], false))]),
        ("ordinary", ordinary.collect()),
        ("unlucky", vec![(unlucky, id(unlucky[0], true))]),
    ];
    let mut table: BTreeMap<&str, Vec<u64>> = BTreeMap::new();
    for (set, cases) in sets {
        let mut most: BTreeMap<&str, u64> = BTreeMap::new();
        for ([maker, taker], id) in cases {
            if set != "ordinary" {
                let l = loan(maker, id);
                println!("{set}: tries for the USDC accounts {} and {}, for L and U together {}, U alone {}", ata_tries(maker), ata_tries(taker), l_tries(maker, id), ata_tries(l));
            }
            for (side, kind, end, sol_first) in every_scene() {
                let mut e = network();
                let (issuer, payer) = (e.issuer(), e.people()[2]);
                for k in [maker, taker] {
                    e.ok(&[sol(issuer, k, 20_000_000_000), prepare(issuer, k), usdc(issuer, k, 20_000_000_000)])
                }
                let d = Deal { maker, taker, id, ..e.deal(side, kind) };
                let mut s = Scene::of(e, d, payer, end);
                let steps = s.steps(sol_first);
                s.run_all(&steps);
                s.done(&[]);
                for (name, units) in &s.units {
                    let m = most.entry(name).or_default();
                    *m = units.max(m).to_owned()
                }
            }
        }
        for (name, units) in most {
            table.entry(name).or_default().push(units)
        }
    }
    println!("the treasury's USDC account takes {} tries", ata_tries(TREASURY));
    println!("{:10}{:>10}{:>10}{:>10}", "action", "lucky", "ordinary", "unlucky");
    for (name, v) in table.iter().filter(|x| *x.0 != "prepare") {
        println!("{name:10}{:>10}{:>10}{:>10}", v[0], v[1], v[2])
    }
}
