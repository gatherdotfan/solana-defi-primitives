//! The independent answer key of Solo Loan v2.
//!
//! Written from DESIGN-V2.md and the public sources of the network only. The program
//! itself was not read. Two parts that do not call each other:
//!
//! * `step`: what one call must do, from the world before it.
//! * `observe`: a bookkeeper that remembers every loan from its creation, calculates from that memory
//!   alone who is owed what, and checks the rules of "Must always be true".
//!
//! Conventions a test harness must know:
//! * An account with 0 lamports does not exist. It never appears in an accepted world.
//! * `rent_per_byte` is the full price: rent minimum = (128 + data length) * rent_per_byte. With the
//!   Rent sysvar this is lamports_per_byte * exemption_threshold.
//! * `Data::Token` is an initialized token account (165 bytes). `Data::Raw` is never read as one.
//! * The flags of slots with the same key are joined with OR, as the network does.
//! * Transaction fees are outside the model.
//! * The network's rent rule is the present one (SIMD-0392); `verdict` also knows the older one.
//! * When several things are wrong, `step` names the program's codes first. `verdict` tells the rest.

use std::collections::{BTreeMap, BTreeSet};

pub type Key = [u8; 32];

#[derive(Clone)]
pub struct Config {
    pub program: Key,
    pub system: Key,
    pub token: Key,
    pub mint: Key,
    pub treasury: Key,
    pub ata: fn(&Key) -> Key,
    pub loan: fn(&Key, u64) -> (Key, u8),
}

#[derive(Clone, PartialEq, Debug)]
pub enum Data {
    Empty,
    Token(Token),
    Raw(Vec<u8>),
}

#[derive(Clone, PartialEq, Debug)]
pub struct Token {
    pub mint: Key,
    pub holder: Key,
    pub amount: u64,
    pub frozen: bool,
    pub delegate: Option<(Key, u64)>,
    pub close_authority: Option<Key>,
}

#[derive(Clone, PartialEq, Debug)]
pub struct Acct {
    pub lamports: u64,
    pub owner: Key,
    pub executable: bool,
    pub data: Data,
}

#[derive(Clone, PartialEq, Debug)]
pub struct World {
    pub now: i64,
    pub rent_per_byte: u64,
    pub accts: BTreeMap<Key, Acct>,
}

#[derive(Clone, Debug)]
pub struct Slot {
    pub key: Key,
    pub signer: bool,
    pub writable: bool,
}

#[derive(Clone, Debug)]
pub struct Call {
    pub slots: Vec<Slot>,
    pub data: Vec<u8>,
    pub by_cpi: bool,
}

/// `Refuse` lists every justified program code; an empty list is a refusal by the System or Token
/// program. `Runtime` is a refusal by a rule of the network itself.
#[derive(Clone, PartialEq, Debug)]
pub enum Outcome {
    Accept(World),
    Refuse(Vec<u32>),
    Runtime(&'static str),
}

pub const E_DATA: u32 = 101;
pub const E_ACCOUNT: u32 = 102;
pub const E_SIGNATURE: u32 = 103;
pub const E_NOT_A_LOAN: u32 = 104;
pub const E_PHASE: u32 = 105;
pub const E_TERMS: u32 = 106;
pub const E_EARLY: u32 = 107;
pub const E_TOO_LARGE: u32 = 108;
pub const E_TOKEN_ACCOUNT: u32 = 109;

pub const LOAN_LEN: usize = 129;
pub const TOKEN_LEN: usize = 165;
const MULTISIG_LEN: usize = 355;

const OPEN: u8 = 1;
const ACTIVE: u8 = 2;
const REPAID: u8 = 3;
const DEFAULTED: u8 = 4;
const CANCELLED: u8 = 5;

pub fn data_len(d: &Data) -> usize {
    match d {
        Data::Empty => 0,
        Data::Token(_) => TOKEN_LEN,
        Data::Raw(v) => v.len(),
    }
}

/// The rent minimum of an account with `len` data bytes.
pub fn rent_min(w: &World, len: usize) -> u64 {
    let exact = (128 + len as u128) * w.rent_per_byte as u128;
    exact.min(u64::MAX as u128) as u64
}

// ------------------------------------------------------------------------------------------------
// Part 1: step
// ------------------------------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Source {
    /// The System or the Token program.
    Program,
    /// A rule of the network.
    Network,
}

/// Everything that is known about one call. `step` is a summary of this.
#[derive(Clone, Debug)]
pub struct Verdict {
    /// Justified program codes, sorted.
    pub codes: Vec<u32>,
    /// Refusals from outside the program, in the order they would happen. Also filled, as far as that
    /// can be said, when `codes` is not empty: then one of these may come before the program's code.
    pub outside: Vec<(Source, &'static str)>,
    /// The call is accepted by the design, but an account that the design marks "w" was not marked and
    /// nothing in it changes. "The network enforces it" does not say whether that is refused.
    pub unmarked: bool,
    /// The new world. Meaningful only if `codes` and `outside` are empty.
    pub world: World,
}

pub fn step(c: &Config, w: &World, call: &Call) -> Outcome {
    let v = verdict(c, w, call, true);
    if !v.codes.is_empty() {
        return Outcome::Refuse(v.codes);
    }
    match v.outside.first() {
        Some((Source::Program, _)) => Outcome::Refuse(Vec::new()),
        Some((Source::Network, why)) => Outcome::Runtime(why),
        None => Outcome::Accept(v.world),
    }
}

/// The five agreed values, as 30 bytes in a row.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Terms {
    /// 0 the borrower made the offer, 1 the lender.
    pub side: u8,
    /// 0 SOL is borrowed, 1 USDC is borrowed.
    pub kind: u8,
    pub principal: u64,
    pub collateral: u64,
    pub repayment: u64,
    pub seconds: u32,
}

fn u64_at(b: &[u8], at: usize) -> u64 {
    let mut x = [0; 8];
    x.copy_from_slice(&b[at..at + 8]);
    u64::from_le_bytes(x)
}

fn key_at(b: &[u8], at: usize) -> Key {
    let mut x = [0; 32];
    x.copy_from_slice(&b[at..at + 32]);
    x
}

impl Terms {
    pub fn bytes(&self) -> Vec<u8> {
        let mut b = vec![self.side, self.kind];
        b.extend(self.principal.to_le_bytes());
        b.extend(self.collateral.to_le_bytes());
        b.extend(self.repayment.to_le_bytes());
        b.extend(self.seconds.to_le_bytes());
        b
    }

    fn read(b: &[u8]) -> Terms {
        Terms {
            side: b[0],
            kind: b[1],
            principal: u64_at(b, 2),
            collateral: u64_at(b, 10),
            repayment: u64_at(b, 18),
            seconds: u32::from_le_bytes([b[26], b[27], b[28], b[29]]),
        }
    }

    fn valid(&self) -> bool {
        self.side <= 1 && self.kind <= 1
    }

    fn fee(&self) -> u64 {
        self.principal / 100 + u64::from(self.principal % 100 != 0)
    }

    fn sol_borrowed(&self) -> bool {
        self.kind == 0
    }
}

/// The 129 bytes of a loan account.
#[derive(Clone, PartialEq, Debug)]
pub struct Loan {
    pub phase: u8,
    pub terms: Terms,
    pub deadline: i64,
    pub ended_at: i64,
    pub borrower: Key,
    pub lender: Key,
    pub id: u64,
    pub bump: u8,
    pub sol_owed: u64,
    pub usdc_paid: u8,
}

impl Loan {
    pub fn read(b: &[u8]) -> Option<Loan> {
        if b.len() != LOAN_LEN {
            return None;
        }
        Some(Loan {
            phase: b[0],
            terms: Terms::read(&b[1..31]),
            deadline: u64_at(b, 31) as i64,
            ended_at: u64_at(b, 39) as i64,
            borrower: key_at(b, 47),
            lender: key_at(b, 79),
            id: u64_at(b, 111),
            bump: b[119],
            sol_owed: u64_at(b, 120),
            usdc_paid: b[128],
        })
    }

    pub fn bytes(&self) -> Vec<u8> {
        let mut b = vec![self.phase];
        b.extend(self.terms.bytes());
        b.extend(self.deadline.to_le_bytes());
        b.extend(self.ended_at.to_le_bytes());
        b.extend(self.borrower);
        b.extend(self.lender);
        b.extend(self.id.to_le_bytes());
        b.push(self.bump);
        b.extend(self.sol_owed.to_le_bytes());
        b.push(self.usdc_paid);
        b
    }

    fn maker(&self) -> Key {
        if self.terms.side == 0 {
            self.borrower
        } else {
            self.lender
        }
    }

    fn is_final(&self) -> bool {
        matches!(self.phase, REPAID | DEFAULTED | CANCELLED)
    }

    /// Who receives a coin in a final phase.
    fn receiver(&self, usdc: bool) -> Key {
        // The coin of the principal is SOL when kind is 0 and USDC when kind is 1.
        let coin_is_principal = usdc == (self.terms.kind == 1);
        match self.phase {
            REPAID if coin_is_principal => self.lender,
            REPAID => self.borrower,
            DEFAULTED if coin_is_principal => self.borrower,
            DEFAULTED => self.lender,
            _ => self.maker(),
        }
    }
}

struct Run<'a> {
    c: &'a Config,
    call: &'a Call,
    w: World,
    codes: BTreeSet<u32>,
    outside: Vec<(Source, &'static str)>,
}

impl Run<'_> {
    fn deny(&mut self, code: u32) {
        self.codes.insert(code);
    }

    fn need(&mut self, ok: bool, code: u32) {
        if !ok {
            self.deny(code);
        }
    }

    fn network(&mut self, why: &'static str) -> bool {
        self.outside.push((Source::Network, why));
        false
    }

    fn program(&mut self, why: &'static str) -> bool {
        self.outside.push((Source::Program, why));
        false
    }

    fn key(&self, slot: usize) -> Option<Key> {
        self.call.slots.get(slot).map(|s| s.key)
    }

    /// Code 102 if the slot is there and holds another key.
    fn need_key(&mut self, slot: usize, key: &Key) {
        if let Some(k) = self.key(slot) {
            self.need(k == *key, E_ACCOUNT);
        }
    }

    fn need_signer(&mut self, slot: usize) {
        if let Some(k) = self.key(slot) {
            let ok = self.call.slots.iter().any(|s| s.key == k && s.signer);
            self.need(ok, E_SIGNATURE);
        }
    }

    fn writable(&self, key: &Key) -> bool {
        self.call.slots.iter().any(|s| s.key == *key && s.writable)
    }

    fn need_writable(&mut self, keys: &[Key]) -> bool {
        if keys.iter().all(|k| self.writable(k)) {
            true
        } else {
            self.network("an account that changes is not marked writable")
        }
    }

    /// A called program must be one of the accounts of the calling instruction.
    fn need_program(&mut self, id: &Key) -> bool {
        if self.call.slots.iter().any(|s| s.key == *id) {
            true
        } else {
            self.network("the called program is not among the accounts")
        }
    }

    fn acct(&self, key: &Key) -> Option<&Acct> {
        self.w.accts.get(key)
    }

    fn token(&self, key: &Key) -> Option<Token> {
        match self.acct(key) {
            Some(Acct { owner, data: Data::Token(t), .. }) if *owner == self.c.token => {
                Some(t.clone())
            }
            _ => None,
        }
    }

    fn set_token(&mut self, key: &Key, t: Token) {
        if let Some(a) = self.w.accts.get_mut(key) {
            a.data = Data::Token(t);
        }
    }

    fn lamports(&self, key: &Key) -> u64 {
        self.acct(key).map_or(0, |a| a.lamports)
    }

    /// Changes a balance. A credit to a missing account makes an empty System account; an account
    /// that reaches 0 is gone.
    fn set_lamports(&mut self, key: &Key, lamports: u64) {
        let system = self.c.system;
        if lamports == 0 {
            self.w.accts.remove(key);
        } else {
            self.w
                .accts
                .entry(*key)
                .or_insert(Acct { lamports: 0, owner: system, executable: false, data: Data::Empty })
                .lamports = lamports;
        }
    }

    fn move_lamports(&mut self, from: &Key, to: &Key, amount: u64) -> bool {
        let Some(left) = self.lamports(from).checked_sub(amount) else {
            return self.program("not enough SOL");
        };
        if from == to {
            return true;
        }
        let Some(sum) = self.lamports(to).checked_add(amount) else {
            return self.network("more SOL than can exist");
        };
        self.set_lamports(from, left);
        self.set_lamports(to, sum);
        true
    }

    /// System program: create the loan account, also when SOL is already there.
    fn create_loan_account(&mut self, l: &Key, maker: &Key, shortfall: u64) -> bool {
        if !self.need_program(&self.c.system.clone()) || !self.need_writable(&[*l]) {
            return false;
        }
        let taken = self
            .acct(l)
            .is_some_and(|a| a.owner != self.c.system || a.data != Data::Empty);
        if taken {
            return self.program("System: the address is in use");
        }
        // For a moment it may hold 0 lamports, so it is not removed here.
        let owner = self.c.program;
        let held = self.lamports(l);
        self.w.accts.insert(
            *l,
            Acct { lamports: held, owner, executable: false, data: Data::Raw(vec![0; LOAN_LEN]) },
        );
        self.system_transfer(maker, l, shortfall)
    }

    /// System program: Transfer from a signer. Zero is not made.
    fn system_transfer(&mut self, from: &Key, to: &Key, amount: u64) -> bool {
        if amount == 0 {
            return true;
        }
        if !self.need_program(&self.c.system.clone()) || !self.need_writable(&[*from, *to]) {
            return false;
        }
        match self.acct(from) {
            None => return self.program("System: not enough SOL"),
            Some(a) if a.data != Data::Empty => {
                return self.program("System: the payer has data");
            }
            Some(a) if a.owner != self.c.system => {
                return self.program("System: the payer is not a System account");
            }
            Some(a) if a.executable => {
                return self.network("an executable account cannot pay through a call");
            }
            _ => {}
        }
        self.move_lamports(from, to, amount)
    }

    /// Token program: Transfer. Zero is not made.
    fn token_transfer(&mut self, from: &Key, to: &Key, authority: &Key, amount: u64) -> bool {
        if amount == 0 {
            return true;
        }
        if !self.need_program(&self.c.token.clone()) || !self.need_writable(&[*from, *to]) {
            return false;
        }
        let (Some(mut source), Some(mut target)) = (self.token(from), self.token(to)) else {
            return self.program("Token: not a token account");
        };
        if source.frozen || target.frozen {
            return self.program("Token: frozen");
        }
        if source.mint != target.mint {
            return self.program("Token: another mint");
        }
        let Some(left) = source.amount.checked_sub(amount) else {
            return self.program("Token: not enough tokens");
        };
        // A token multisig needs further signers, which the program never passes.
        let multisig = self.acct(authority).is_some_and(|a| {
            a.owner == self.c.token && matches!(&a.data, Data::Raw(v) if v.len() == MULTISIG_LEN)
        });
        if multisig {
            return self.program("Token: the authority is a multisig");
        }
        match source.delegate {
            // The delegate rule comes first, also when the holder is its own delegate.
            Some((delegate, allowed)) if delegate == *authority => {
                let Some(rest) = allowed.checked_sub(amount) else {
                    return self.program("Token: more than the delegate may spend");
                };
                source.delegate = (rest > 0).then_some((delegate, rest));
            }
            _ if source.holder == *authority => {}
            _ => return self.program("Token: not the holder and not the delegate"),
        }
        if from == to {
            return true;
        }
        let Some(sum) = target.amount.checked_add(amount) else {
            return self.program("Token: overflow");
        };
        source.amount = left;
        target.amount = sum;
        self.set_token(from, source);
        self.set_token(to, target);
        true
    }

    /// Token program: CloseAccount of U into L, signed by L.
    fn close(&mut self, u: &Key, l: &Key) -> bool {
        if !self.need_program(&self.c.token.clone()) || !self.need_writable(&[*u, *l]) {
            return false;
        }
        let Some(t) = self.token(u) else {
            return self.program("Token: not a token account");
        };
        if t.amount != 0 {
            return self.program("Token: the account is not empty");
        }
        if t.close_authority.unwrap_or(t.holder) != *l {
            return self.program("Token: not the close authority");
        }
        let deposit = self.lamports(u);
        self.move_lamports(u, l, deposit)
    }

    /// The program's own direct credit out of L. Zero is not made.
    fn direct(&mut self, l: &Key, to: &Key, amount: u64) -> bool {
        if amount == 0 {
            return true;
        }
        self.need_writable(&[*l, *to]) && self.move_lamports(l, to, amount)
    }

    /// The one rule for all outgoing money, checked only when an amount above zero is sent.
    fn need_receiver(&mut self, slot: usize, person: &Key, usdc: bool) {
        let Some(k) = self.key(slot) else { return };
        if usdc {
            let ata = (self.c.ata)(person);
            self.need(k == ata, E_ACCOUNT);
            let theirs = self.token(&k).is_some_and(|t| t.holder == *person);
            self.need(theirs, E_TOKEN_ACCOUNT);
        } else {
            self.need(k == *person, E_ACCOUNT);
        }
    }

    fn save(&mut self, l: &Key, loan: &Loan) -> bool {
        let new = Data::Raw(loan.bytes());
        if self.acct(l).is_some_and(|a| a.data == new) {
            return true;
        }
        if !self.need_writable(&[*l]) {
            return false;
        }
        if let Some(a) = self.w.accts.get_mut(l) {
            a.data = new;
        }
        true
    }

    /// Checks 104 and reads the loan.
    fn read_loan(&mut self, slot: usize) -> Option<(Key, Loan)> {
        let k = self.key(slot)?;
        let loan = match self.acct(&k) {
            Some(Acct { owner, data: Data::Raw(b), .. }) if *owner == self.c.program => {
                Loan::read(b)
            }
            _ => None,
        };
        if loan.is_none() {
            self.deny(E_NOT_A_LOAN);
        }
        let loan = loan?;
        if !(OPEN..=CANCELLED).contains(&loan.phase) || !loan.terms.valid() {
            // Zeros, or bytes that the program can never have written.
            self.deny(E_PHASE);
            return None;
        }
        Some((k, loan))
    }

    // ---- the seven actions ----

    fn create(&mut self, args: Option<&[u8]>) {
        self.need_signer(0);
        // "create checks that it is owned by the Token program", in every case.
        if let Some(u) = self.key(2) {
            let ok = self.acct(&u).is_some_and(|a| a.owner == self.c.token);
            self.need(ok, E_TOKEN_ACCOUNT);
        }
        let (Some(args), Some(maker)) = (args, self.key(0)) else { return };
        let id = u64_at(args, 0);
        let terms = Terms::read(&args[8..38]);
        let (l, bump) = (self.c.loan)(&maker, id);
        let u = (self.c.ata)(&l);
        self.need_key(1, &l);
        self.need_key(2, &u);
        self.need(terms.valid(), E_DATA);
        let total = terms.principal.checked_add(terms.fee());
        self.need(total.is_some(), E_TOO_LARGE);
        let (Some(total), true) = (total, terms.valid() && self.call.slots.len() == 6) else {
            return;
        };

        let (amount, usdc) = if terms.side == 0 {
            (terms.collateral, terms.sol_borrowed())
        } else {
            (total, !terms.sol_borrowed())
        };
        let shortfall = rent_min(&self.w, LOAN_LEN).saturating_sub(self.lamports(&l));
        if !self.create_loan_account(&l, &maker, shortfall) {
            return;
        }
        if usdc {
            let source = self.call.slots[3].key;
            self.token_transfer(&source, &u, &maker, amount);
        } else {
            self.system_transfer(&maker, &l, amount);
        }
        let loan = Loan {
            phase: OPEN,
            terms,
            deadline: 0,
            ended_at: 0,
            borrower: maker,
            lender: maker,
            id,
            bump,
            sol_owed: if usdc { 0 } else { amount },
            usdc_paid: 0,
        };
        self.save(&l, &loan);
    }

    fn cancel(&mut self) {
        self.need_signer(0);
        let Some((l, mut loan)) = self.read_loan(1) else { return };
        self.need(loan.phase == OPEN, E_PHASE);
        self.need_key(0, &loan.maker());
        loan.phase = CANCELLED;
        loan.ended_at = self.w.now;
        self.save(&l, &loan);
    }

    fn accept(&mut self, args: Option<&[u8]>) {
        self.need_signer(0);
        let Some((l, mut loan)) = self.read_loan(1) else { return };
        let u = (self.c.ata)(&l);
        self.need_key(2, &u);
        self.need(loan.phase == OPEN, E_PHASE);
        if let Some(args) = args {
            self.need(args[..] == loan.terms.bytes()[..], E_TERMS);
        }
        let t = loan.terms;
        let deadline = self.w.now.checked_add(i64::from(t.seconds));
        self.need(deadline.is_some(), E_TOO_LARGE);
        let total = t.principal.checked_add(t.fee());
        self.need(total.is_some(), E_TOO_LARGE); // cannot happen after create
        let Some(taker) = self.key(0) else { return };
        if t.side == 0 {
            loan.lender = taker;
        } else {
            loan.borrower = taker;
        }
        let out_usdc = !t.sol_borrowed();
        if t.principal > 0 {
            self.need_receiver(4, &loan.borrower, out_usdc);
            self.need_receiver(5, &self.c.treasury.clone(), out_usdc);
        }
        let (Some(deadline), Some(total), 8, OPEN) =
            (deadline, total, self.call.slots.len(), loan.phase)
        else {
            return;
        };

        // The taker's side comes in.
        let (amount, usdc) = if t.side == 0 {
            (total, !t.sol_borrowed())
        } else {
            (t.collateral, t.sol_borrowed())
        };
        if usdc {
            let source = self.call.slots[3].key;
            self.token_transfer(&source, &u, &taker, amount);
        } else {
            self.system_transfer(&taker, &l, amount);
        }
        loan.deadline = deadline;
        loan.sol_owed = if t.sol_borrowed() { 0 } else { t.collateral };
        loan.phase = ACTIVE;
        // The principal and the fee go out.
        let (to_borrower, to_treasury) = (self.call.slots[4].key, self.call.slots[5].key);
        if out_usdc {
            self.token_transfer(&u, &to_borrower, &l, t.principal);
            self.token_transfer(&u, &to_treasury, &l, t.fee());
        }
        self.save(&l, &loan);
        if !out_usdc {
            self.direct(&l, &to_borrower, t.principal);
            self.direct(&l, &to_treasury, t.fee());
        }
    }

    fn repay(&mut self, args: Option<&[u8]>) {
        self.need_signer(0);
        let Some((l, mut loan)) = self.read_loan(1) else { return };
        let u = (self.c.ata)(&l);
        self.need_key(2, &u);
        self.need(loan.phase == ACTIVE, E_PHASE);
        if let Some(args) = args {
            let same = args[..30] == loan.terms.bytes()[..] && args[30..] == loan.borrower[..];
            self.need(same, E_TERMS);
        }
        if self.call.slots.len() != 6 || loan.phase != ACTIVE {
            return;
        }
        let payer = self.call.slots[0].key;
        let amount = loan.terms.repayment;
        if loan.terms.sol_borrowed() {
            self.system_transfer(&payer, &l, amount);
            loan.sol_owed = amount;
        } else {
            let source = self.call.slots[3].key;
            self.token_transfer(&source, &u, &payer, amount);
        }
        loan.phase = REPAID;
        loan.ended_at = self.w.now;
        self.save(&l, &loan);
    }

    fn claim(&mut self) {
        self.need_signer(0);
        let Some((l, mut loan)) = self.read_loan(1) else { return };
        self.need(loan.phase == ACTIVE, E_PHASE);
        self.need_key(0, &loan.lender);
        self.need(self.w.now >= loan.deadline, E_EARLY);
        loan.phase = DEFAULTED;
        loan.ended_at = self.w.now;
        self.save(&l, &loan);
    }

    fn pay_out_sol(&mut self) {
        let Some((l, mut loan)) = self.read_loan(0) else { return };
        self.need(loan.is_final(), E_PHASE);
        if !loan.is_final() || loan.sol_owed == 0 {
            return;
        }
        let person = loan.receiver(false);
        self.need_receiver(1, &person, false);
        let amount = loan.sol_owed;
        loan.sol_owed = 0;
        self.save(&l, &loan);
        self.direct(&l, &person, amount);
    }

    fn pay_out_usdc(&mut self) {
        let Some((l, mut loan)) = self.read_loan(0) else { return };
        let u = (self.c.ata)(&l);
        self.need_key(2, &u);
        self.need(loan.is_final(), E_PHASE);
        let Some(given) = self.key(2) else { return };
        let Some(held) = self.token(&given) else {
            self.deny(E_TOKEN_ACCOUNT); // a USDC payout without U fails
            return;
        };
        if !loan.is_final() {
            return;
        }
        let person = loan.receiver(true);
        if held.amount > 0 {
            self.need_receiver(1, &person, true);
        }
        if given != u {
            return;
        }
        let target = (self.c.ata)(&person);
        if self.token_transfer(&u, &target, &l, held.amount) {
            self.close(&u, &l);
        }
        loan.usdc_paid = 1;
        self.save(&l, &loan);
    }

    fn refund(&mut self) {
        let Some((l, loan)) = self.read_loan(0) else { return };
        let ready = loan.is_final() && loan.sol_owed == 0 && loan.usdc_paid != 0;
        self.need(ready, E_PHASE);
        let extra = self.lamports(&l).saturating_sub(rent_min(&self.w, LOAN_LEN));
        if !ready || extra == 0 {
            return;
        }
        let maker = loan.maker();
        self.need_receiver(1, &maker, false);
        self.direct(&l, &maker, extra);
    }

    /// The rules the network applies to every account that changed.
    fn network_end_rules(&mut self, before: &World, relaxed: bool) {
        let mut keys: BTreeSet<Key> = before.accts.keys().copied().collect();
        keys.extend(self.w.accts.keys().copied());
        for k in keys {
            let (old, new) = (before.accts.get(&k), self.w.accts.get(&k).cloned());
            if old == new.as_ref() {
                continue;
            }
            let (pre, post) = (old.map_or(0, |a| a.lamports), new.as_ref().map_or(0, |a| a.lamports));
            if self.call.by_cpi && pre != post && old.is_some_and(|a| a.executable) {
                self.network("the SOL of an executable account changed through another program");
            }
            let Some(new) = new else { continue };
            let new_len = data_len(&new.data);
            if post == 0 || post >= rent_min(&self.w, new_len) {
                continue;
            }
            let allowed = old.is_some_and(|o| {
                let old_len = data_len(&o.data);
                if relaxed {
                    o.owner == new.owner && new_len <= old_len && post >= pre
                } else {
                    pre < rent_min(&self.w, old_len) && new_len == old_len && post <= pre
                }
            });
            if !allowed {
                self.network("an account would hold less than its rent minimum");
            }
        }
    }
}

/// Decides one call completely. `relaxed` chooses the network's rent rule: true is SIMD-0392 (an
/// account below the minimum may stay there if it loses nothing), false the older rule.
pub fn verdict(c: &Config, before: &World, call: &Call, relaxed: bool) -> Verdict {
    let mut before = before.clone();
    before.accts.retain(|_, a| a.lamports > 0);
    let mut run = Run {
        c,
        call,
        w: before.clone(),
        codes: BTreeSet::new(),
        outside: Vec::new(),
    };

    let n = call.slots.len();
    // Per action: length of the call data, positions that must be marked writable.
    let coin = call.data.get(1).copied();
    let table: Option<(usize, usize, &[usize])> = match call.data.first() {
        Some(0) => Some((39, 6, &[0, 1, 2, 3])),
        Some(1) => Some((1, 2, &[1])),
        Some(2) => Some((31, 8, &[0, 1, 2, 3, 4, 5])),
        Some(3) => Some((63, 6, &[0, 1, 2, 3])),
        Some(4) => Some((1, 2, &[1])),
        Some(5) if coin == Some(1) => Some((2, 4, &[0, 1, 2])),
        Some(5) => Some((2, 2, &[0, 1])),
        Some(6) => Some((1, 2, &[0, 1])),
        _ => None,
    };
    let mut marks: &[usize] = &[];
    match table {
        None => run.deny(E_DATA),
        Some((len, count, writable)) => {
            marks = writable;
            let good = call.data.len() == len;
            run.need(good, E_DATA);
            let args = if good { Some(&call.data[1..]) } else { None };
            let known_coin = matches!(coin, Some(0 | 1));
            if call.data[0] == 5 && !known_coin {
                run.deny(E_DATA);
                run.need(n == 2 || n == 4, E_ACCOUNT);
            } else {
                run.need(n == count, E_ACCOUNT);
            }
            match call.data[0] {
                0 => run.create(args),
                1 => run.cancel(),
                2 => {
                    if let Some(a) = args {
                        run.need(a[0] <= 1 && a[1] <= 1, E_DATA);
                    }
                    run.accept(args)
                }
                3 => {
                    if let Some(a) = args {
                        run.need(a[0] <= 1 && a[1] <= 1, E_DATA);
                    }
                    run.repay(args)
                }
                4 => run.claim(),
                5 if coin == Some(1) => run.pay_out_usdc(),
                5 if coin == Some(0) => run.pay_out_sol(),
                5 => {
                    if let Some((_, loan)) = run.read_loan(0) {
                        run.need(loan.is_final(), E_PHASE);
                    }
                }
                _ => run.refund(),
            }
        }
    }
    if run.codes.is_empty() && run.outside.is_empty() {
        run.network_end_rules(&before, relaxed);
    }
    let unmarked = run.codes.is_empty()
        && run.outside.is_empty()
        && marks.iter().any(|i| call.slots.get(*i).is_some_and(|s| !run.writable(&s.key)));
    let world = if run.codes.is_empty() && run.outside.is_empty() { run.w } else { before };
    Verdict { codes: run.codes.into_iter().collect(), outside: run.outside, unmarked, world }
}

// ------------------------------------------------------------------------------------------------
// Part 2: observe. Nothing below calls `step`, `verdict`, `Run`, `Loan` or `Terms`.
// ------------------------------------------------------------------------------------------------

/// What the bookkeeper remembers about one loan. The bytes of the loan account are never a source of
/// this, they are only compared with it.
#[derive(Clone, Debug)]
pub struct Life {
    pub maker: Key,
    pub id: u64,
    pub by_lender: bool,
    pub usdc_loan: bool,
    pub principal: u64,
    pub fee: u64,
    pub collateral: u64,
    pub repayment: u64,
    pub seconds: u32,
    pub borrower: Key,
    pub lender: Key,
    pub phase: u8,
    pub deadline: i64,
    pub ended_at: i64,
    pub rent_at_create: u64,
    /// SOL and USDC of the parties that came in and went out. Deposit and stray money do not count.
    pub sol_in: u128,
    pub sol_out: u128,
    pub usdc_in: u128,
    pub usdc_out: u128,
    pub sol_side_paid: bool,
    pub usdc_side_paid: bool,
    /// The loan never holds less than this: the rent minimum at create, or at a later refund.
    pub floor: u64,
    last_loan: Acct,
    last_usdc: Option<Acct>,
}

#[derive(Clone, Debug, Default)]
pub struct History {
    pub loans: BTreeMap<Key, Life>,
}

impl History {
    pub fn new() -> History {
        History::default()
    }
}

impl Life {
    /// SOL and USDC held for the parties by phase: the table of the design, and its SOL twin.
    pub fn held_by_table(&self) -> (u64, u64) {
        let with_fee = self.principal.saturating_add(self.fee);
        let (sol, usdc) = match (self.phase, self.usdc_loan) {
            (1 | 5, false) if self.by_lender => (with_fee, 0),
            (1 | 5, false) => (0, self.collateral),
            (1 | 5, true) if self.by_lender => (0, with_fee),
            (1 | 5, true) => (self.collateral, 0),
            (2 | 4, false) => (0, self.collateral),
            (2 | 4, true) => (self.collateral, 0),
            (_, false) => (self.repayment, self.collateral),
            (_, true) => (self.collateral, self.repayment),
        };
        (if self.sol_side_paid { 0 } else { sol }, if self.usdc_side_paid { 0 } else { usdc })
    }

    /// Who is owed the SOL and who the USDC, in a final phase.
    pub fn people(&self) -> (Key, Key) {
        match (self.phase, self.usdc_loan) {
            (3, false) => (self.lender, self.borrower),
            (3, true) => (self.borrower, self.lender),
            (4, false) => (self.borrower, self.lender),
            (4, true) => (self.lender, self.borrower),
            _ => (self.maker, self.maker),
        }
    }

    fn picture(&self, bump: u8) -> Vec<u8> {
        let mut b = Vec::with_capacity(129);
        b.push(self.phase);
        b.push(self.by_lender as u8);
        b.push(self.usdc_loan as u8);
        for x in [self.principal, self.collateral, self.repayment] {
            b.extend_from_slice(&x.to_le_bytes());
        }
        b.extend_from_slice(&self.seconds.to_le_bytes());
        b.extend_from_slice(&self.deadline.to_le_bytes());
        b.extend_from_slice(&self.ended_at.to_le_bytes());
        b.extend_from_slice(&self.borrower);
        b.extend_from_slice(&self.lender);
        b.extend_from_slice(&self.id.to_le_bytes());
        b.push(bump);
        b.extend_from_slice(&self.held_by_table().0.to_le_bytes());
        b.push(self.usdc_side_paid as u8);
        b
    }
}

fn live<'a>(w: &'a World, k: &Key) -> Option<&'a Acct> {
    w.accts.get(k).filter(|a| a.lamports > 0)
}

fn coins(c: &Config, a: Option<&Acct>) -> u64 {
    match a {
        Some(Acct { owner, data: Data::Token(t), .. }) if *owner == c.token && t.mint == c.mint => {
            t.amount
        }
        _ => 0,
    }
}

fn totals(c: &Config, w: &World) -> (u128, u128) {
    let mut sum = (0u128, 0u128);
    for a in w.accts.values().filter(|a| a.lamports > 0) {
        sum.0 += u128::from(a.lamports);
        sum.1 += u128::from(coins(c, Some(a)));
    }
    sum
}

/// Rules 1, 2 and the conditions behind rule 6, for one loan in one world.
fn check_loan(c: &Config, l: &Key, life: &Life, w: &World) -> Result<(), String> {
    let (key, bump) = (c.loan)(&life.maker, life.id);
    if key != *l {
        return Err("the loan is not at its derived address".into());
    }
    let a = live(w, l).ok_or("rule 2: a loan account is gone")?;
    if a.owner != c.program {
        return Err("rule 2: a loan account has another owner".into());
    }
    let (sol, usdc) = life.held_by_table();
    if life.sol_in - life.sol_out != u128::from(sol) {
        return Err(format!("bookkeeper: SOL in - out is not the table's {sol}"));
    }
    if life.usdc_in - life.usdc_out != u128::from(usdc) {
        return Err(format!("bookkeeper: USDC in - out is not the table's {usdc}"));
    }
    if a.data != Data::Raw(life.picture(bump)) {
        return Err(format!(
            "the stored state differs from history (phase {}, SOL owed {sol}, USDC paid {})",
            life.phase, life.usdc_side_paid
        ));
    }
    let all_paid = matches!(life.phase, 3..=5) && sol == 0 && life.usdc_side_paid;
    let least = if all_paid {
        u128::from(life.floor)
    } else {
        u128::from(sol) + u128::from(life.rent_at_create)
    };
    if u128::from(a.lamports) < least {
        return Err(format!("rule 1: L holds {} SOL units, needs {least}", a.lamports));
    }
    if !life.usdc_side_paid {
        let u = live(w, &(c.ata)(l)).ok_or("rule 6: U is gone before the USDC payout")?;
        let Data::Token(t) = &u.data else {
            return Err("rule 6: U is not a token account".into());
        };
        if u.owner != c.token || t.mint != c.mint || t.holder != *l {
            return Err("rule 6: U does not belong to L".into());
        }
        if t.delegate.is_some() || t.close_authority.is_some() {
            return Err("rule 3: somebody else has power over U".into());
        }
        if t.amount < usdc {
            return Err(format!("rule 1: U holds {} USDC units, needs {usdc}", t.amount));
        }
    }
    Ok(())
}

/// What may happen to a loan between two observed calls: only gifts, and a freeze of U.
fn check_between(c: &Config, l: &Key, life: &Life, w: &World) -> Result<(), String> {
    let a = live(w, l).ok_or("rule 2: a loan account disappeared between calls")?;
    let old = &life.last_loan;
    if a.data != old.data || a.owner != old.owner || a.lamports < old.lamports {
        return Err("a loan account changed or lost SOL outside a call".into());
    }
    if let Some(old) = &life.last_usdc {
        let u = live(w, &(c.ata)(l)).ok_or("U disappeared outside a call")?;
        if coins(c, Some(u)) < coins(c, Some(old)) || u.lamports < old.lamports {
            return Err("U lost money outside a call".into());
        }
    }
    Ok(())
}

/// Watches one call. Give it every call that was accepted. A refused call may be given too, with
/// `after` equal to `before`. An accepted call that wrongly did nothing looks the same as a refused
/// one here; only `step` finds that.
pub fn observe(
    c: &Config,
    h: &mut History,
    before: &World,
    call: &Call,
    after: &World,
) -> Result<(), String> {
    for (l, life) in &h.loans {
        check_between(c, l, life, before)?;
        check_loan(c, l, life, before).map_err(|e| format!("before the call: {e}"))?;
    }
    if before.now != after.now || before.rent_per_byte != after.rent_per_byte {
        return Err("the clock or the rent changed inside a call".into());
    }
    if totals(c, before) != totals(c, after) {
        return Err(format!(
            "conservation: (SOL, USDC) {:?} became {:?}",
            totals(c, before),
            totals(c, after)
        ));
    }
    let mut keys: BTreeSet<Key> = before.accts.keys().copied().collect();
    keys.extend(after.accts.keys().copied());
    keys.retain(|k| live(before, k) != live(after, k));

    if !keys.is_empty() {
        let (l, life, flow) = expect(c, h, before, call)?;
        compare(c, before, after, call, &keys, &l, &flow)?;
        h.loans.insert(l, life);
    }
    for (l, life) in h.loans.iter_mut() {
        check_loan(c, l, life, after)?;
        life.last_loan = live(after, l).ok_or("rule 2: a loan account is gone")?.clone();
        life.last_usdc = live(after, &(c.ata)(l)).cloned();
    }
    Ok(())
}

/// Expected changes of balances, by account.
#[derive(Default)]
struct Flow {
    sol: BTreeMap<Key, i128>,
    usdc: BTreeMap<Key, i128>,
    /// USDC spent from a party's token account by a signature, before anything comes back to it.
    spent: Option<(Key, u64)>,
    /// U is closed by this call.
    closes: Option<Key>,
}

impl Flow {
    fn sol(&mut self, from: Key, to: Key, x: u64) {
        *self.sol.entry(from).or_default() -= i128::from(x);
        *self.sol.entry(to).or_default() += i128::from(x);
    }
    /// USDC that the caller of the action brings from the account in slot 3.
    fn bring(&mut self, from: Key, u: Key, x: u64) {
        self.spent = Some((from, x));
        self.usdc(from, u, x);
    }
    fn usdc(&mut self, from: Key, to: Key, x: u64) {
        *self.usdc.entry(from).or_default() -= i128::from(x);
        *self.usdc.entry(to).or_default() += i128::from(x);
    }
}

/// From the memory and the request: which loan, its next memory, and who must gain and lose what.
fn expect(
    c: &Config,
    h: &History,
    before: &World,
    call: &Call,
) -> Result<(Key, Life, Flow), String> {
    let slot = |i: usize| -> Result<Key, String> {
        call.slots.get(i).map(|s| s.key).ok_or("something changed although accounts are missing".into())
    };
    let signed = |k: &Key| call.slots.iter().any(|s| s.key == *k && s.signer);
    let action = *call.data.first().ok_or("something changed on a call without data")?;
    let mut flow = Flow::default();
    let rent = (257u128 * u128::from(before.rent_per_byte)).min(u128::from(u64::MAX)) as u64;

    if action == 0 {
        let d: &[u8; 39] = call.data[..].try_into().map_err(|_| "create with a wrong length")?;
        let num = |at: usize| (0..8).fold(0u64, |n, i| n | u64::from(d[at + i]) << (8 * i));
        let maker = slot(0)?;
        let id = num(1);
        let l = (c.loan)(&maker, id).0;
        if h.loans.contains_key(&l) || live(before, &l).is_some_and(|a| a.owner != c.system) {
            return Err("rule 2: an address was used for a second offer".into());
        }
        if d[9] > 1 || d[10] > 1 {
            return Err("create with an invalid side or kind".into());
        }
        if !signed(&maker) {
            return Err("rule 3: create without the maker's signature".into());
        }
        let principal = num(11);
        let fee = principal.div_ceil(100);
        let life = Life {
            maker,
            id,
            by_lender: d[9] == 1,
            usdc_loan: d[10] == 1,
            principal,
            fee,
            collateral: num(19),
            repayment: num(27),
            seconds: (0..4).fold(0, |n, i| n | u32::from(d[35 + i]) << (8 * i)),
            borrower: maker,
            lender: maker,
            phase: 1,
            deadline: 0,
            ended_at: 0,
            rent_at_create: rent,
            sol_in: 0,
            sol_out: 0,
            usdc_in: 0,
            usdc_out: 0,
            sol_side_paid: false,
            usdc_side_paid: false,
            floor: rent,
            // Replaced after the comparison.
            last_loan: Acct { lamports: 0, owner: c.system, executable: false, data: Data::Empty },
            last_usdc: None,
        };
        if principal.checked_add(fee).is_none() {
            return Err("create although principal + fee does not fit".into());
        }
        let mut life = life;
        let there = live(before, &l).map_or(0, |a| a.lamports);
        flow.sol(maker, l, rent.saturating_sub(there));
        let (sol, usdc) = life.held_by_table();
        flow.sol(maker, l, sol);
        life.sol_in = u128::from(sol);
        life.usdc_in = u128::from(usdc);
        if usdc > 0 {
            flow.bring(slot(3)?, (c.ata)(&l), usdc);
        }
        return Ok((l, life, flow));
    }

    let l = slot(if action >= 5 { 0 } else { 1 })?;
    let u = (c.ata)(&l);
    let mut life = h.loans.get(&l).ok_or("a call changed something of an unknown loan")?.clone();
    let ended = matches!(life.phase, 3..=5);
    match action {
        1 => {
            if life.phase != 1 || !signed(&life.maker) || slot(0)? != life.maker {
                return Err("cancel of a loan that is not open, or not by its maker".into());
            }
            life.phase = 5;
            life.ended_at = before.now;
        }
        2 => {
            let taker = slot(0)?;
            if life.phase != 1 || !signed(&taker) {
                return Err("accept of a loan that is not open, or without a signature".into());
            }
            if life.by_lender {
                life.borrower = taker;
            } else {
                life.lender = taker;
            }
            life.phase = 2;
            life.deadline = before
                .now
                .checked_add(i64::from(life.seconds))
                .ok_or("accept although the deadline does not fit")?;
            let (p, fee, all) = (life.principal, life.fee, life.principal + life.fee);
            let paid_in = if life.by_lender { life.collateral } else { all };
            // The taker brings USDC when a lender takes a USDC loan or a borrower a SOL loan.
            if life.usdc_loan != life.by_lender {
                if paid_in > 0 {
                    flow.bring(slot(3)?, u, paid_in);
                }
                life.usdc_in += u128::from(paid_in);
            } else {
                flow.sol(taker, l, paid_in);
                life.sol_in += u128::from(paid_in);
            }
            if life.usdc_loan {
                flow.usdc(u, (c.ata)(&life.borrower), p);
                flow.usdc(u, (c.ata)(&c.treasury), fee);
                life.usdc_out += u128::from(all);
            } else {
                flow.sol(l, life.borrower, p);
                flow.sol(l, c.treasury, fee);
                life.sol_out += u128::from(all);
            }
        }
        3 => {
            let payer = slot(0)?;
            if life.phase != 2 || !signed(&payer) {
                return Err("rule 5: repay of a loan that is not active, or unsigned".into());
            }
            life.phase = 3;
            life.ended_at = before.now;
            let r = life.repayment;
            if life.usdc_loan {
                if r > 0 {
                    flow.bring(slot(3)?, u, r);
                }
                life.usdc_in += u128::from(r);
            } else {
                flow.sol(payer, l, r);
                life.sol_in += u128::from(r);
            }
        }
        4 => {
            if life.phase != 2 || !signed(&life.lender) || slot(0)? != life.lender {
                return Err("rule 5: claim of a loan that is not active, or not by the lender".into());
            }
            if before.now < life.deadline {
                return Err("rule 5: claim before the deadline".into());
            }
            life.phase = 4;
            life.ended_at = before.now;
        }
        5 if !ended => return Err("a payout before the loan has ended".into()),
        5 if call.data[1..] == [0] => {
            let owed = life.held_by_table().0;
            flow.sol(l, life.people().0, owed);
            life.sol_out += u128::from(owed);
            life.sol_side_paid = true;
        }
        5 if call.data[1..] == [1] => {
            let owed = life.held_by_table().1;
            let closing = live(before, &u).ok_or("a USDC payout without U")?;
            let all = coins(c, Some(closing));
            flow.usdc(u, (c.ata)(&life.people().1), all);
            flow.sol(u, l, closing.lamports);
            flow.closes = Some(u);
            life.usdc_out += u128::from(owed);
            life.usdc_side_paid = true;
        }
        6 => {
            if !ended || life.held_by_table().0 != 0 || !life.usdc_side_paid {
                return Err("a refund before both sides are paid".into());
            }
            let holds = live(before, &l).map_or(0, |a| a.lamports);
            flow.sol(l, life.maker, holds.saturating_sub(rent));
            life.floor = life.floor.min(rent);
        }
        _ => return Err("an unknown action changed something".into()),
    }
    Ok((l, life, flow))
}

/// Rule 3: every change of every account is exactly the expected one, and signed by whoever loses.
fn compare(
    c: &Config,
    before: &World,
    after: &World,
    call: &Call,
    keys: &BTreeSet<Key>,
    l: &Key,
    flow: &Flow,
) -> Result<(), String> {
    let signed = |k: &Key| call.slots.iter().any(|s| s.key == *k && s.signer);
    let u = (c.ata)(l);
    let mut all = keys.clone();
    all.extend(flow.sol.keys().copied());
    all.extend(flow.usdc.keys().copied());
    if flow.spent.is_some_and(|(k, _)| k == u) {
        return Err("rule 3: the source of a payment was U itself".into());
    }
    for k in &all {
        let (a, b) = (live(before, k), live(after, k));
        let sol = i128::from(b.map_or(0, |x| x.lamports)) - i128::from(a.map_or(0, |x| x.lamports));
        let usdc = i128::from(coins(c, b)) - i128::from(coins(c, a));
        let want_sol = flow.sol.get(k).copied().unwrap_or(0);
        let want_usdc = flow.usdc.get(k).copied().unwrap_or(0);
        if sol != want_sol {
            return Err(format!("rule 3: SOL of {:02x?} changed by {sol}, not {want_sol}", &k[..4]));
        }
        if usdc != want_usdc {
            return Err(format!("rule 3: USDC of {:02x?} changed by {usdc}, not {want_usdc}", &k[..4]));
        }
        if sol < 0 && k != l && *k != u && !signed(k) {
            return Err("rule 3: SOL left a wallet without its signature".into());
        }
        if k == l {
            continue; // its bytes are compared with the history
        }
        if flow.closes == Some(*k) {
            if b.is_some() {
                return Err("U was not closed by its payout".into());
            }
            continue;
        }
        let (Some(a), Some(b)) = (a, b) else {
            // Only a plain wallet may appear or be emptied.
            let one = a.or(b);
            if one.is_some_and(|x| x.owner != c.system || x.data != Data::Empty) {
                return Err("an account that is not a plain wallet appeared or vanished".into());
            }
            continue;
        };
        if a.owner != b.owner || a.executable != b.executable {
            return Err("the owner or the executable mark of an account changed".into());
        }
        match (&a.data, &b.data) {
            (Data::Token(x), Data::Token(y)) => {
                let mut same = x.clone();
                same.amount = y.amount;
                let spent = flow.spent.filter(|(from, _)| from == k).map_or(0, |(_, x)| x);
                if usdc < 0 && spent == 0 && *k != u {
                    return Err("rule 3: USDC left an account nobody spent from".into());
                }
                if spent > 0 {
                    match x.delegate {
                        Some((d, left)) if d == call.slots[0].key && signed(&d) => {
                            let rest = left
                                .checked_sub(spent)
                                .ok_or("rule 3: a delegate spent more than allowed")?;
                            same.delegate = (rest > 0).then_some((d, rest));
                        }
                        _ if signed(&x.holder) => {}
                        _ => return Err("rule 3: USDC left without the holder's signature".into()),
                    }
                }
                if same != *y {
                    return Err("a token account changed in more than its amount".into());
                }
            }
            (x, y) if x == y => {}
            _ => return Err("the data of an account outside the loan changed".into()),
        }
    }
    Ok(())
}

// ------------------------------------------------------------------------------------------------
// Tests. All expected numbers were written by hand.
// ------------------------------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    const PROGRAM: Key = [201; 32];
    const SYSTEM: Key = [0; 32];
    const TOKEN: Key = [202; 32];
    const MINT: Key = [203; 32];
    const LOADER: Key = [204; 32];
    const TREASURY: Key = [205; 32];
    const A: Key = [1; 32];
    const B: Key = [2; 32];
    const X: Key = [3; 32];

    // Stand-ins for the real address rules: different inputs give different outputs.
    fn ata(k: &Key) -> Key {
        let mut x = *k;
        x[0] ^= 0x40;
        x[1] = x[1].wrapping_add(77);
        x
    }
    fn loan_at(maker: &Key, id: u64) -> (Key, u8) {
        let mut x = *maker;
        x[2] = 0xAA;
        x[8..16].copy_from_slice(&id.to_le_bytes());
        (x, 250)
    }
    fn cfg() -> Config {
        Config {
            program: PROGRAM,
            system: SYSTEM,
            token: TOKEN,
            mint: MINT,
            treasury: TREASURY,
            ata,
            loan: loan_at,
        }
    }

    fn wallet(lamports: u64) -> Acct {
        Acct { lamports, owner: SYSTEM, executable: false, data: Data::Empty }
    }
    fn usdc_acct(holder: Key, amount: u64) -> Acct {
        let t = Token {
            mint: MINT,
            holder,
            amount,
            frozen: false,
            delegate: None,
            close_authority: None,
        };
        Acct { lamports: 2930, owner: TOKEN, executable: false, data: Data::Token(t) }
    }

    /// Price 10 per byte: a loan account needs 2570, a token account 2930, a wallet 1280.
    fn start() -> World {
        let mut m = BTreeMap::new();
        for k in [A, B, X] {
            m.insert(k, wallet(1_000_000));
            m.insert(ata(&k), usdc_acct(k, 10_000));
        }
        m.insert(TREASURY, wallet(5_000));
        m.insert(ata(&TREASURY), usdc_acct(TREASURY, 0));
        let l = loan_at(&A, 7).0;
        m.insert(ata(&l), usdc_acct(l, 0));
        World { now: 1000, rent_per_byte: 10, accts: m }
    }

    fn terms(side: u8, kind: u8) -> Terms {
        Terms { side, kind, principal: 1001, collateral: 500, repayment: 1100, seconds: 60 }
    }

    fn call(data: Vec<u8>, slots: &[(Key, &str)]) -> Call {
        Call {
            data,
            by_cpi: false,
            slots: slots
                .iter()
                .map(|(k, f)| Slot {
                    key: *k,
                    signer: f.contains('s'),
                    writable: f.contains('w'),
                })
                .collect(),
        }
    }
    fn ids() -> (Key, Key) {
        let l = loan_at(&A, 7).0;
        (l, ata(&l))
    }
    fn create(t: &Terms) -> Call {
        let (l, u) = ids();
        let mut d = vec![0];
        d.extend(7u64.to_le_bytes());
        d.extend(t.bytes());
        call(d, &[(A, "sw"), (l, "w"), (u, "w"), (ata(&A), "w"), (SYSTEM, ""), (TOKEN, "")])
    }
    fn cancel() -> Call {
        call(vec![1], &[(A, "s"), (ids().0, "w")])
    }
    fn accept_by(t: &Terms, taker: Key) -> Call {
        let (l, u) = ids();
        let borrower = if t.side == 0 { A } else { taker };
        let (to, fee_to) =
            if t.kind == 0 { (borrower, TREASURY) } else { (ata(&borrower), ata(&TREASURY)) };
        let mut d = vec![2];
        d.extend(t.bytes());
        call(
            d,
            &[
                (taker, "sw"),
                (l, "w"),
                (u, "w"),
                (ata(&taker), "w"),
                (to, "w"),
                (fee_to, "w"),
                (SYSTEM, ""),
                (TOKEN, ""),
            ],
        )
    }
    fn repay_by(t: &Terms, payer: Key, borrower: Key) -> Call {
        let (l, u) = ids();
        let mut d = vec![3];
        d.extend(t.bytes());
        d.extend(borrower);
        call(
            d,
            &[(payer, "sw"), (l, "w"), (u, "w"), (ata(&payer), "w"), (SYSTEM, ""), (TOKEN, "")],
        )
    }
    fn claim_by(lender: Key) -> Call {
        call(vec![4], &[(lender, "s"), (ids().0, "w")])
    }
    fn pay_sol(to: Key) -> Call {
        call(vec![5, 0], &[(ids().0, "w"), (to, "w")])
    }
    fn pay_usdc(to: Key) -> Call {
        let (l, u) = ids();
        call(vec![5, 1], &[(l, "w"), (ata(&to), "w"), (u, "w"), (TOKEN, "")])
    }
    fn refund() -> Call {
        call(vec![6], &[(ids().0, "w"), (A, "w")])
    }

    /// Runs an accepted call and lets the bookkeeper check it.
    fn go(h: &mut History, w: &mut World, k: &Call) {
        match step(&cfg(), w, k) {
            Outcome::Accept(n) => {
                observe(&cfg(), h, w, k, &n).expect("bookkeeper");
                *w = n;
            }
            other => panic!("{other:?}"),
        }
    }
    fn refused(w: &World, k: &Call, codes: &[u32]) {
        assert_eq!(step(&cfg(), w, k), Outcome::Refuse(codes.to_vec()));
    }
    fn stopped(w: &World, k: &Call) {
        let o = step(&cfg(), w, k);
        assert!(matches!(o, Outcome::Runtime(_)), "{o:?}");
    }
    fn sol(w: &World, k: &Key) -> u64 {
        w.accts.get(k).map_or(0, |a| a.lamports)
    }
    fn usdc(w: &World, k: &Key) -> u64 {
        coins(&cfg(), w.accts.get(&ata(k)))
    }
    fn state(w: &World) -> Loan {
        match &w.accts[&ids().0].data {
            Data::Raw(b) => Loan::read(b).unwrap(),
            _ => panic!("no loan"),
        }
    }
    /// SOL of A, B, L; USDC of A, B, U; sol_owed.
    fn see(w: &World) -> [u64; 7] {
        let (l, u) = ids();
        [
            sol(w, &A),
            sol(w, &B),
            sol(w, &l),
            usdc(w, &A),
            usdc(w, &B),
            coins(&cfg(), w.accts.get(&u)),
            state(w).sol_owed,
        ]
    }

    struct Shape {
        t: Terms,
        created: [u64; 7],
        active: [u64; 7],
        repaid: [u64; 7],
        end_repaid: [u64; 7],
        end_default: [u64; 7],
        /// Receives SOL and USDC after a repayment; after a default they swap.
        sol_to: Key,
        usdc_to: Key,
        borrower: Key,
        lender: Key,
    }

    fn shapes() -> Vec<Shape> {
        vec![
            // A borrows 1001 SOL units against 500 USDC units.
            Shape {
                t: terms(0, 0),
                created: [997_430, 1_000_000, 2570, 9_500, 10_000, 500, 0],
                active: [998_431, 998_988, 2570, 9_500, 10_000, 500, 0],
                repaid: [997_331, 998_988, 3670, 9_500, 10_000, 500, 1100],
                end_repaid: [1_000_261, 1_000_088, 2570, 10_000, 10_000, 0, 0],
                end_default: [1_001_361, 998_988, 2570, 9_500, 10_500, 0, 0],
                sol_to: B,
                usdc_to: A,
                borrower: A,
                lender: B,
            },
            // A lends 1001 SOL units against 500 USDC units.
            Shape {
                t: terms(1, 0),
                created: [996_418, 1_000_000, 3582, 10_000, 10_000, 0, 1012],
                active: [996_418, 1_001_001, 2570, 10_000, 9_500, 500, 0],
                repaid: [996_418, 999_901, 3670, 10_000, 9_500, 500, 1100],
                end_repaid: [1_000_448, 999_901, 2570, 10_000, 10_000, 0, 0],
                end_default: [999_348, 1_001_001, 2570, 10_500, 9_500, 0, 0],
                sol_to: A,
                usdc_to: B,
                borrower: B,
                lender: A,
            },
            // A borrows 1001 USDC units against 500 SOL units.
            Shape {
                t: terms(0, 1),
                created: [996_930, 1_000_000, 3070, 10_000, 10_000, 0, 500],
                active: [996_930, 1_000_000, 3070, 11_001, 8_988, 0, 500],
                repaid: [996_930, 1_000_000, 3070, 9_901, 8_988, 1100, 500],
                end_repaid: [1_000_360, 1_000_000, 2570, 9_901, 10_088, 0, 0],
                end_default: [999_860, 1_000_500, 2570, 11_001, 8_988, 0, 0],
                sol_to: A,
                usdc_to: B,
                borrower: A,
                lender: B,
            },
            // A lends 1001 USDC units against 500 SOL units.
            Shape {
                t: terms(1, 1),
                created: [997_430, 1_000_000, 2570, 8_988, 10_000, 1012, 0],
                active: [997_430, 999_500, 3070, 8_988, 11_001, 0, 500],
                repaid: [997_430, 999_500, 3070, 8_988, 9_901, 1100, 500],
                end_repaid: [1_000_360, 1_000_000, 2570, 10_088, 9_901, 0, 0],
                end_default: [1_000_860, 999_500, 2570, 8_988, 11_001, 0, 0],
                sol_to: B,
                usdc_to: A,
                borrower: B,
                lender: A,
            },
        ]
    }

    #[test]
    fn four_shapes_repaid() {
        for s in shapes() {
            let (mut w, mut h) = (start(), History::new());
            go(&mut h, &mut w, &create(&s.t));
            assert_eq!(see(&w), s.created);
            assert_eq!((state(&w).phase, state(&w).borrower, state(&w).lender), (1, A, A));
            assert_eq!((state(&w).id, state(&w).bump, state(&w).deadline), (7, 250, 0));
            go(&mut h, &mut w, &accept_by(&s.t, B));
            assert_eq!(see(&w), s.active);
            let n = state(&w);
            assert_eq!((n.phase, n.borrower, n.lender), (2, s.borrower, s.lender));
            assert_eq!((n.deadline, n.ended_at), (1060, 0));
            let fee = if s.t.kind == 0 { (5_011, 0) } else { (5_000, 11) };
            assert_eq!((sol(&w, &TREASURY), usdc(&w, &TREASURY)), fee);
            // Late, and still accepted.
            w.now = 5_000;
            go(&mut h, &mut w, &repay_by(&s.t, s.borrower, s.borrower));
            assert_eq!(see(&w), s.repaid);
            assert_eq!((state(&w).phase, state(&w).ended_at), (3, 5_000));
            refused(&w, &refund(), &[105]);
            go(&mut h, &mut w, &pay_usdc(s.usdc_to));
            assert_eq!(state(&w).usdc_paid, 1);
            assert!(!w.accts.contains_key(&ids().1));
            refused(&w, &refund(), &[105]);
            go(&mut h, &mut w, &pay_sol(s.sol_to));
            go(&mut h, &mut w, &refund());
            assert_eq!(see(&w), s.end_repaid);
            // Again: nothing to move.
            let same = w.clone();
            go(&mut h, &mut w, &pay_sol(X));
            go(&mut h, &mut w, &refund());
            assert_eq!(w, same);
            refused(&w, &pay_usdc(s.usdc_to), &[109]);
        }
    }

    #[test]
    fn four_shapes_defaulted() {
        for s in shapes() {
            let (mut w, mut h) = (start(), History::new());
            go(&mut h, &mut w, &create(&s.t));
            go(&mut h, &mut w, &accept_by(&s.t, B));
            w.now = 1059;
            refused(&w, &claim_by(s.lender), &[107]);
            w.now = 1060;
            refused(&w, &claim_by(s.borrower), &[102]);
            go(&mut h, &mut w, &claim_by(s.lender));
            assert_eq!((state(&w).phase, state(&w).ended_at), (4, 1060));
            assert_eq!(see(&w), s.active); // a claim moves no money
            refused(&w, &repay_by(&s.t, B, s.borrower), &[105]);
            // The collateral, and stray coins of the other kind, by the swapped rule.
            go(&mut h, &mut w, &pay_sol(s.usdc_to));
            go(&mut h, &mut w, &pay_usdc(s.sol_to));
            go(&mut h, &mut w, &refund());
            assert_eq!(see(&w), s.end_default);
        }
    }

    #[test]
    fn four_shapes_cancelled() {
        for s in shapes() {
            let (mut w, mut h) = (start(), History::new());
            go(&mut h, &mut w, &create(&s.t));
            w.now = 1001;
            go(&mut h, &mut w, &cancel());
            assert_eq!(see(&w), s.created);
            assert_eq!((state(&w).phase, state(&w).ended_at), (5, 1001));
            refused(&w, &accept_by(&s.t, B), &[105]);
            refused(&w, &cancel(), &[105]);
            go(&mut h, &mut w, &pay_usdc(A));
            go(&mut h, &mut w, &pay_sol(A));
            go(&mut h, &mut w, &refund());
            assert_eq!(see(&w), [1_000_360, 1_000_000, 2570, 10_000, 10_000, 0, 0]);
            // The address is never used again, also when somebody makes U again.
            refused(&w, &create(&s.t), &[109]);
            w.accts.insert(ids().1, usdc_acct(ids().0, 0));
            refused(&w, &create(&s.t), &[]);
        }
    }

    #[test]
    fn fee_is_rounded_up() {
        for (p, fee) in [(0, 0), (1, 1), (99, 1), (100, 1), (101, 2), (200, 2), (1001, 11)] {
            assert_eq!(Terms { principal: p, ..terms(0, 0) }.fee(), fee);
        }
        let most = 18_264_103_043_276_783_777u64; // fee 182_641_030_432_767_838, sum 2^64 - 1
        assert_eq!(Terms { principal: most, ..terms(0, 0) }.fee(), 182_641_030_432_767_838);
        assert_eq!(most.checked_add(182_641_030_432_767_838), Some(u64::MAX));
        let w = start();
        let t = |p| Terms { principal: p, ..terms(0, 0) };
        assert!(matches!(step(&cfg(), &w, &create(&t(most))), Outcome::Accept(_)));
        refused(&w, &create(&t(most + 1)), &[108]);
        refused(&w, &create(&t(u64::MAX)), &[108]);
        // The maker cannot pay that much: refused by the System or the Token program.
        refused(&w, &create(&Terms { principal: most, ..terms(1, 0) }), &[]);
        refused(&w, &create(&Terms { principal: most, ..terms(1, 1) }), &[]);
    }

    #[test]
    fn create_checks_its_accounts() {
        let w = start();
        let t = terms(0, 0);
        let (l, u) = ids();
        let mut k = create(&t);
        // A key of the maker's own that signs is not the loan.
        k.slots[1] = Slot { key: X, signer: true, writable: true };
        refused(&w, &k, &[102]);
        let mut k = create(&t);
        k.slots[2].key = ata(&A);
        refused(&w, &k, &[102]);
        k.slots[2].key = X;
        refused(&w, &k, &[102, 109]);
        let mut k = create(&t);
        k.slots[0].signer = false;
        refused(&w, &k, &[103]);
        k.slots.pop();
        refused(&w, &k, &[102, 103]);
        let mut v = w.clone();
        v.accts.remove(&u);
        refused(&v, &create(&t), &[109]);
        let mut v = w.clone();
        v.accts.insert(l, Acct { lamports: 9_000, owner: PROGRAM, executable: false, data: Data::Raw(vec![0; 129]) });
        refused(&v, &create(&t), &[]);
        // Bad call data.
        for (at, x) in [(9, 2), (10, 2)] {
            let mut k = create(&t);
            k.data[at] = x;
            refused(&w, &k, &[101]);
        }
        let mut k = create(&t);
        k.data.push(0);
        refused(&w, &k, &[101]);
        refused(&w, &call(vec![], &[]), &[101]);
        refused(&w, &call(vec![7], &[]), &[101]);
        // Any source may be named when no USDC moves; a foreign one is refused by Token otherwise.
        let mut k = create(&t);
        k.slots[3].key = ata(&B);
        refused(&w, &k, &[]);
        k = create(&terms(1, 0));
        k.slots[3].key = X;
        assert!(matches!(step(&cfg(), &w, &k), Outcome::Accept(_)));
        // The called program must be there.
        let mut k = create(&t);
        k.slots[5].key = X;
        stopped(&w, &k);
        let mut k = create(&t);
        k.slots[0].writable = false;
        stopped(&w, &k);
    }

    #[test]
    fn sol_already_at_the_loan_address() {
        let (l, _) = ids();
        for (there, maker_after, l_after) in
            [(1_570, 998_500, 3_070), (2_570, 999_500, 3_070), (9_000, 999_500, 9_500)]
        {
            let (mut w, mut h) = (start(), History::new());
            w.accts.insert(l, wallet(there));
            go(&mut h, &mut w, &create(&terms(0, 1)));
            assert_eq!((sol(&w, &A), sol(&w, &l)), (maker_after, l_after));
            assert_eq!(state(&w).sol_owed, 500);
        }
    }

    #[test]
    fn accept_checks_terms_and_receivers() {
        for s in shapes() {
            let (mut w, mut h) = (start(), History::new());
            go(&mut h, &mut w, &create(&s.t));
            for at in 1..31 {
                let mut k = accept_by(&s.t, B);
                k.data[at] ^= 1;
                refused(&w, &k, &[106]);
            }
            let mut k = accept_by(&s.t, B);
            k.data[1] = 9;
            refused(&w, &k, &[101, 106]);
            for at in [4, 5] {
                let mut k = accept_by(&s.t, B);
                k.slots[at].key = if s.t.kind == 0 { X } else { ata(&X) };
                let codes: &[u32] = if s.t.kind == 0 { &[102] } else { &[102, 109] };
                refused(&w, &k, codes);
            }
            let mut k = accept_by(&s.t, B);
            k.slots[2].key = ata(&A);
            refused(&w, &k, &[102]);
            let mut k = accept_by(&s.t, B);
            k.slots[1].key = X;
            assert!(matches!(step(&cfg(), &w, &k), Outcome::Refuse(c) if c.contains(&104)));
            w.now = i64::MAX - 59;
            refused(&w, &accept_by(&s.t, B), &[108]);
            w.now = i64::MAX - 60;
            assert!(matches!(step(&cfg(), &w, &accept_by(&s.t, B)), Outcome::Accept(_)));
            // The receiving token account now belongs to somebody else, is missing, or is frozen.
            if s.t.kind == 1 {
                let k = accept_by(&s.t, B);
                for r in [ata(&s.borrower), ata(&TREASURY)] {
                    let mut v = w.clone();
                    v.accts.insert(r, usdc_acct(X, 5_000));
                    refused(&v, &k, &[109]);
                    v.accts.remove(&r);
                    refused(&v, &k, &[109]);
                    let mut a = usdc_acct(if r == ata(&TREASURY) { TREASURY } else { s.borrower }, 5_000);
                    if let Data::Token(t) = &mut a.data {
                        t.frozen = true;
                    }
                    v.accts.insert(r, a);
                    refused(&v, &k, &[]);
                }
            }
        }
    }

    #[test]
    fn repay_checks_terms_and_borrower() {
        let s = &shapes()[2];
        let (mut w, mut h) = (start(), History::new());
        go(&mut h, &mut w, &create(&s.t));
        refused(&w, &repay_by(&s.t, B, A), &[105]);
        go(&mut h, &mut w, &accept_by(&s.t, B));
        refused(&w, &repay_by(&s.t, X, X), &[106]);
        refused(&w, &repay_by(&terms(0, 0), X, A), &[106]);
        refused(&w, &accept_by(&s.t, X), &[105]);
        refused(&w, &pay_sol(A), &[105]);
        refused(&w, &pay_usdc(B), &[105]);
        // Paid by a stranger, as a delegate of B with room for exactly the repayment.
        if let Data::Token(t) = &mut w.accts.get_mut(&ata(&B)).unwrap().data {
            t.delegate = Some((X, 1100));
        }
        let mut k = repay_by(&s.t, X, A);
        k.slots[3].key = ata(&B);
        go(&mut h, &mut w, &k);
        assert_eq!(usdc(&w, &B), 7_888);
        let Data::Token(t) = &w.accts[&ata(&B)].data else { panic!() };
        assert_eq!(t.delegate, None);
        // Receivers of the payouts.
        refused(&w, &pay_sol(B), &[102]);
        refused(&w, &pay_usdc(A), &[102, 109]);
        let mut k = pay_usdc(B);
        k.slots[2].key = X;
        refused(&w, &k, &[102, 109]);
        refused(&w, &call(vec![5, 2], &[(ids().0, "w"), (A, "w")]), &[101]);
        refused(&w, &call(vec![5], &[(ids().0, "w"), (A, "w")]), &[101]);
        w.accts.insert(ata(&B), usdc_acct(X, 0));
        refused(&w, &pay_usdc(B), &[109]);
        // B's broken account does not hold up A.
        go(&mut h, &mut w, &pay_sol(A));
        assert_eq!(sol(&w, &A), 997_430);
    }

    #[test]
    fn a_delegate_limit_binds_the_holder_too() {
        let mut w = start();
        if let Data::Token(t) = &mut w.accts.get_mut(&ata(&A)).unwrap().data {
            t.delegate = Some((A, 499));
        }
        refused(&w, &create(&terms(0, 0)), &[]);
    }

    #[test]
    fn stray_money_goes_where_the_design_says() {
        for (i, usdc_after) in [(0, (10_000, 10_000 + 530)), (2, (11_001 + 30, 8_988))] {
            let s = &shapes()[i];
            let (l, u) = ids();
            let (mut w, mut h) = (start(), History::new());
            go(&mut h, &mut w, &create(&s.t));
            go(&mut h, &mut w, &accept_by(&s.t, B));
            w.accts.get_mut(&l).unwrap().lamports += 40;
            if let Data::Token(t) = &mut w.accts.get_mut(&u).unwrap().data {
                t.amount += 30;
            }
            w.now = 1060;
            go(&mut h, &mut w, &claim_by(B));
            go(&mut h, &mut w, &pay_usdc(if i == 0 { B } else { A }));
            assert_eq!(
                (usdc(&w, &A), usdc(&w, &B)),
                (usdc_after.0 - if i == 0 { 500 } else { 0 }, usdc_after.1)
            );
            go(&mut h, &mut w, &pay_sol(B));
            go(&mut h, &mut w, &refund());
            assert_eq!(sol(&w, &A), s.end_default[0] + 40);
            assert_eq!(sol(&w, &l), 2570);
            // U is made again by a stranger and gets 5 more; the payout runs once more.
            w.accts.insert(u, usdc_acct(l, 5));
            go(&mut h, &mut w, &pay_usdc(if i == 0 { B } else { A }));
            go(&mut h, &mut w, &refund());
            assert_eq!(sol(&w, &A), s.end_default[0] + 40 + 2930);
        }
    }

    #[test]
    fn zero_amounts_look_at_no_extra_account() {
        let t = Terms { principal: 0, collateral: 0, repayment: 0, seconds: 0, ..terms(0, 1) };
        let (mut w, mut h) = (start(), History::new());
        let mut k = create(&t);
        k.slots[3].key = X;
        go(&mut h, &mut w, &k);
        assert_eq!(sol(&w, &A), 997_430);
        let mut k = accept_by(&t, A); // taker = maker
        for i in 3..8 {
            k.slots[i] = Slot { key: MINT, signer: false, writable: false };
        }
        go(&mut h, &mut w, &k);
        assert_eq!(state(&w).deadline, 1000);
        let mut v = w.clone();
        let mut g = h.clone();
        go(&mut g, &mut v, &claim_by(A)); // at the same second
        let mut k = repay_by(&t, X, A);
        for i in 3..6 {
            k.slots[i].key = MINT;
        }
        go(&mut h, &mut w, &k);
        let mut k = pay_usdc(A);
        k.slots[1].key = X; // nothing is sent, so the receiver is not looked at
        go(&mut h, &mut w, &k);
        go(&mut h, &mut w, &pay_sol(X));
        go(&mut h, &mut w, &refund());
        assert_eq!(sol(&w, &A), 1_000_360);
    }

    #[test]
    fn one_person_in_every_role() {
        let mut c = cfg();
        c.treasury = A;
        for s in shapes() {
            let (mut w, mut h) = (start(), History::new());
            let mut run = |w: &mut World, k: Call| match step(&c, w, &k) {
                Outcome::Accept(n) => {
                    observe(&c, &mut h, w, &k, &n).unwrap();
                    *w = n;
                }
                o => panic!("{o:?}"),
            };
            run(&mut w, create(&s.t));
            let mut k = accept_by(&s.t, A);
            k.slots[5].key = if s.t.kind == 0 { A } else { ata(&A) };
            run(&mut w, k);
            run(&mut w, repay_by(&s.t, A, A));
            run(&mut w, pay_sol(A));
            run(&mut w, pay_usdc(A));
            run(&mut w, refund());
            assert_eq!((sol(&w, &A), usdc(&w, &A)), (1_000_360, 10_000));
        }
    }

    #[test]
    fn rent_rules_of_the_network() {
        // A payer may not be left with 1..1279; exactly 0 or 1280 is fine. Create costs 3070.
        for (has, fine) in [(3_070, true), (3_071, false), (4_349, false), (4_350, true)] {
            let mut w = start();
            w.accts.insert(A, wallet(has));
            let k = create(&terms(0, 1));
            if fine {
                let Outcome::Accept(n) = step(&cfg(), &w, &k) else { panic!() };
                assert_eq!(n.accts.contains_key(&A), has != 3_070);
            } else {
                stopped(&w, &k);
            }
        }
        let mut w = start();
        w.accts.insert(A, wallet(3_069));
        refused(&w, &create(&terms(0, 1)), &[]);

        // A tiny payout to an empty wallet: 500 < 1280.
        let s = &shapes()[3];
        let (mut w, mut h) = (start(), History::new());
        go(&mut h, &mut w, &create(&s.t));
        go(&mut h, &mut w, &accept_by(&s.t, B));
        go(&mut h, &mut w, &repay_by(&s.t, B, B));
        let mut v = w.clone();
        v.accts.remove(&B);
        stopped(&v, &pay_sol(B));
        v.accts.insert(B, wallet(780));
        assert!(matches!(step(&cfg(), &v, &pay_sol(B)), Outcome::Accept(_)));

        // Rent rises to 11: L needs 2827 but would keep 2570. The USDC payout first brings 2930.
        w.rent_per_byte = 11;
        stopped(&w, &pay_sol(B));
        let mut v = w.clone();
        v.accts.get_mut(&ids().0).unwrap().lamports += 257;
        assert!(matches!(step(&cfg(), &v, &pay_sol(B)), Outcome::Accept(_)));
        go(&mut h, &mut w, &pay_usdc(A));
        go(&mut h, &mut w, &pay_sol(B));
        assert_eq!(sol(&w, &ids().0), 5_500);
        go(&mut h, &mut w, &refund());
        assert_eq!(sol(&w, &ids().0), 2_827);
        // Rent falls to 5: a second refund frees 2827 - 1285.
        w.rent_per_byte = 5;
        let had = sol(&w, &A);
        go(&mut h, &mut w, &refund());
        assert_eq!((sol(&w, &A) - had, sol(&w, &ids().0)), (1_542, 1_285));
        // Rent rises again: L holds less than the minimum, the refund does nothing and succeeds.
        w.rent_per_byte = 20;
        let same = w.clone();
        go(&mut h, &mut w, &refund());
        assert_eq!(w, same);
    }

    #[test]
    fn executable_receiver_only_through_another_program() {
        let s = &shapes()[3];
        let (mut w, mut h) = (start(), History::new());
        go(&mut h, &mut w, &create(&s.t));
        go(&mut h, &mut w, &accept_by(&s.t, B));
        go(&mut h, &mut w, &repay_by(&s.t, X, B));
        w.accts.insert(B, Acct { lamports: 5_000, owner: LOADER, executable: true, data: Data::Raw(vec![1; 36]) });
        let mut k = pay_sol(B);
        assert!(matches!(step(&cfg(), &w, &k), Outcome::Accept(_)));
        k.by_cpi = true;
        stopped(&w, &k);
        let mut k = pay_usdc(A);
        k.by_cpi = true;
        go(&mut h, &mut w, &k);
    }

    #[test]
    fn missing_marks() {
        let s = &shapes()[2];
        let (mut w, mut h) = (start(), History::new());
        go(&mut h, &mut w, &create(&s.t));
        for i in 1..6 {
            let mut k = accept_by(&s.t, B);
            k.slots[i].writable = false;
            stopped(&w, &k);
        }
        // The taker pays no SOL here, so the network has nothing to enforce.
        let mut k = accept_by(&s.t, B);
        k.slots[0].writable = false;
        assert!(verdict(&cfg(), &w, &k, true).unmarked);
        assert!(!verdict(&cfg(), &w, &accept_by(&s.t, B), true).unmarked);
        let mut k = cancel();
        k.slots[1].writable = false;
        stopped(&w, &k);
    }

    #[test]
    fn not_a_loan() {
        let (l, _) = ids();
        let mut w = start();
        for a in [
            wallet(9_000),
            Acct { lamports: 9_000, owner: PROGRAM, executable: false, data: Data::Raw(vec![1; 128]) },
            Acct { lamports: 9_000, owner: LOADER, executable: false, data: Data::Raw(vec![1; 129]) },
        ] {
            w.accts.insert(l, a);
            for k in [cancel(), claim_by(A), pay_sol(A), pay_usdc(A), refund()] {
                refused(&w, &k, &[104]);
            }
            refused(&w, &accept_by(&terms(0, 0), B), &[104]);
            refused(&w, &repay_by(&terms(0, 0), B, A), &[104]);
        }
        let zeros = Acct { lamports: 9_000, owner: PROGRAM, executable: false, data: Data::Raw(vec![0; 129]) };
        w.accts.insert(l, zeros);
        for k in [cancel(), claim_by(A), pay_sol(A), pay_usdc(A), refund()] {
            refused(&w, &k, &[105]);
        }
    }

    /// The bookkeeper must notice each of these false results.
    #[test]
    fn bookkeeper_notices_errors() {
        let (l, u) = ids();
        let c = cfg();
        for s in shapes() {
            let (mut w, mut h) = (start(), History::new());
            go(&mut h, &mut w, &create(&s.t));
            go(&mut h, &mut w, &accept_by(&s.t, B));
            let k = repay_by(&s.t, X, s.borrower);
            let Outcome::Accept(good) = step(&c, &w, &k) else { panic!() };
            assert!(observe(&c, &mut h.clone(), &w, &k, &good).is_ok());
            let bad = |f: &dyn Fn(&mut World)| {
                let mut v = good.clone();
                f(&mut v);
                assert!(observe(&c, &mut h.clone(), &w, &k, &v).is_err());
            };
            for at in 0..129 {
                bad(&|v| {
                    if let Data::Raw(b) = &mut v.accts.get_mut(&l).unwrap().data {
                        b[at] ^= 1;
                    }
                });
            }
            bad(&|v| v.accts.get_mut(&l).unwrap().lamports += 1);
            bad(&|v| {
                v.accts.get_mut(&l).unwrap().lamports -= 1;
                v.accts.get_mut(&B).unwrap().lamports += 1;
            });
            bad(&|v| {
                v.accts.get_mut(&A).unwrap().lamports -= 1;
                v.accts.get_mut(&B).unwrap().lamports += 1;
            });
            for (from, to) in [(ata(&A), ata(&B)), (ata(&X), u)] {
                bad(&|v| {
                    for (k, up) in [(from, false), (to, true)] {
                        if let Data::Token(t) = &mut v.accts.get_mut(&k).unwrap().data {
                            t.amount = if up { t.amount + 1 } else { t.amount - 1 };
                        }
                    }
                });
            }
            bad(&|v| {
                if let Data::Token(t) = &mut v.accts.get_mut(&u).unwrap().data {
                    t.close_authority = Some(X);
                }
            });
            bad(&|v| v.now += 1);
            // The same change without the payer's signature.
            let mut unsigned = k.clone();
            unsigned.slots[0].signer = false;
            assert!(observe(&c, &mut h.clone(), &w, &unsigned, &good).is_err());
            // A payout to the wrong person.
            go(&mut h, &mut w, &k);
            let k = pay_sol(s.sol_to);
            let Outcome::Accept(mut v) = step(&c, &w, &k) else { panic!() };
            let n = state(&w).sol_owed;
            v.accts.get_mut(&s.sol_to).unwrap().lamports -= n;
            v.accts.get_mut(&X).unwrap().lamports += n;
            assert!(observe(&c, &mut h, &w, &k, &v).is_err());
        }
    }

    /// Garbage in every place: the model must always answer.
    #[test]
    fn garbage_is_answered() {
        let mut seed = 77u64;
        let mut rnd = move |n: u64| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            (seed >> 11) % n
        };
        let c = cfg();
        for _ in 0..200_000 {
            let mut w = start();
            let (l, u) = ids();
            w.now = [0, i64::MIN, i64::MAX, 1000][rnd(4) as usize];
            let mut b: Vec<u8> = (0..129).map(|_| [0, 1, 255, rnd(256) as u8][rnd(4) as usize]).collect();
            b[0] = rnd(7) as u8;
            b[1] = rnd(3) as u8;
            b[2] = rnd(3) as u8;
            b[47..79].copy_from_slice(&A);
            b[79..111].copy_from_slice(&B);
            let lamports = [1, 2570, 9_000, u64::MAX][rnd(4) as usize];
            w.accts.insert(l, Acct { lamports, owner: PROGRAM, executable: false, data: Data::Raw(b) });
            if rnd(4) == 0 {
                w.accts.insert(u, usdc_acct([l, X][rnd(2) as usize], u64::MAX));
            }
            let all: Vec<Key> = w.accts.keys().copied().chain([SYSTEM, TOKEN]).collect();
            let good = [create(&terms(0, 0)), cancel(), accept_by(&terms(1, 1), B),
                repay_by(&terms(0, 0), X, A), claim_by(B), pay_sol(A), pay_usdc(B), refund()];
            let mut k = good[rnd(8) as usize].clone();
            for s in &mut k.slots {
                if rnd(3) == 0 {
                    s.key = all[rnd(all.len() as u64) as usize];
                }
            }
            if rnd(3) == 0 {
                k.data = (0..rnd(70)).map(|_| rnd(8) as u8).collect();
            }
            k.slots.truncate(rnd(12) as usize);
            k.by_cpi = rnd(2) == 0;
            let sum = |w: &World| w.accts.values().map(|a| u128::from(a.lamports)).sum::<u128>();
            if let Outcome::Accept(n) = step(&c, &w, &k) {
                assert_eq!(sum(&w), sum(&n));
                assert!(n.accts.values().all(|a| a.lamports > 0));
            }
            // A stranger to the history: any change is an error, never a panic.
            let _ = observe(&c, &mut History::new(), &w, &k, &start());
        }
    }

    /// Long random histories: whatever `step` accepts, the bookkeeper must find right.
    #[test]
    fn step_and_bookkeeper_agree() {
        let mut seed = 0x9E37_79B9_7F4A_7C15u64;
        let mut rnd = move |n: u64| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            (seed >> 11) % n
        };
        let c = cfg();
        let mut accepted = [0u32; 7];
        let mut refusals = [0u32; 3];
        for _ in 0..4_000 {
            let (mut w, mut h) = (start(), History::new());
            let pick = |n: u64| [0, 1, 50, 100, 1001, 3000][n as usize];
            let t = Terms {
                side: rnd(2) as u8,
                kind: rnd(2) as u8,
                principal: pick(rnd(6)),
                collateral: pick(rnd(6)),
                repayment: pick(rnd(6)),
                seconds: [0, 1, 60][rnd(3) as usize],
            };
            let (l, u) = ids();
            for _ in 0..40 {
                // The outside world.
                match rnd(12) {
                    0 => w.now += rnd(70) as i64,
                    1 => w.accts.entry(l).or_insert(wallet(0)).lamports += rnd(3_000),
                    2 => w.rent_per_byte = 8 + rnd(5),
                    3 => {
                        if let Some(Acct { data: Data::Token(t), .. }) = w.accts.get_mut(&u) {
                            t.amount += rnd(50);
                        } else {
                            w.accts.insert(u, usdc_acct(l, rnd(50)));
                        }
                    }
                    4 => {
                        let k = ata(&[A, B, X][rnd(3) as usize]);
                        if let Some(Acct { data: Data::Token(t), .. }) = w.accts.get_mut(&k) {
                            t.frozen = !t.frozen;
                            t.delegate = [None, Some((X, rnd(2_000)))][rnd(2) as usize];
                        }
                    }
                    _ => {}
                }
                let who = [A, B, X][rnd(3) as usize];
                let other = [A, B, X][rnd(3) as usize];
                let mut k = match rnd(10) {
                    0 | 1 => create(&t),
                    2 => cancel(),
                    3 => accept_by(&t, who),
                    4 => repay_by(&t, who, other),
                    5 => claim_by(who),
                    6 => pay_sol(who),
                    7 | 8 => pay_usdc(who),
                    _ => refund(),
                };
                if rnd(8) == 0 {
                    let i = rnd(k.slots.len() as u64) as usize;
                    let all: Vec<Key> = w.accts.keys().copied().collect();
                    match rnd(5) {
                        0 => k.slots[i].key = all[rnd(all.len() as u64) as usize],
                        1 => k.slots[i].writable ^= true,
                        2 => k.slots[i].signer ^= true,
                        3 => {
                            let j = rnd(k.data.len() as u64) as usize;
                            k.data[j] = rnd(256) as u8;
                        }
                        _ => {
                            k.slots.truncate(i);
                        }
                    }
                }
                w.accts.retain(|_, a| a.lamports > 0);
                match step(&c, &w, &k) {
                    Outcome::Accept(n) => {
                        observe(&c, &mut h, &w, &k, &n)
                            .unwrap_or_else(|e| panic!("{e}\n{k:?}\n{t:?}"));
                        accepted[k.data[0] as usize] += 1;
                        w = n;
                    }
                    Outcome::Refuse(v) => {
                        assert!(v.iter().all(|x| (101..=109).contains(x)));
                        refusals[usize::from(v.is_empty())] += 1;
                        observe(&c, &mut h, &w, &k, &w).unwrap();
                    }
                    Outcome::Runtime(_) => refusals[2] += 1,
                }
            }
        }
        println!("accepted per action {accepted:?}, refused by code/outside/network {refusals:?}");
        assert!(accepted.iter().all(|n| *n > 200), "{accepted:?}");
        assert!(refusals.iter().all(|n| *n > 200), "{refusals:?}");
    }
}
