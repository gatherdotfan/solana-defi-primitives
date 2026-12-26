//! The decisions and the arithmetic of Solo Loan. No accounts, no calls: plain bytes and
//! integers only, so that Charon and Aeneas can translate this file to Lean.
//!
//! A loan is handled as its 129 stored bytes. `decode` must accept the call data before any
//! other function here sees it.

pub type Key = [u8; 32];
pub const LEN: usize = 129;
pub type State = [u8; LEN];

// Where each field starts in the state. All numbers are little-endian.
pub const PHASE: usize = 0;
pub const TERMS: usize = 1; // the terms block: the next six fields, 30 bytes
pub const SIDE: usize = 1; // 0 the borrower made the offer, 1 the lender
pub const KIND: usize = 2; // the coin that is borrowed
pub const PRINCIPAL: usize = 3;
pub const COLLATERAL: usize = 11;
pub const REPAYMENT: usize = 19;
pub const DURATION: usize = 27; // u32, seconds
pub const DEADLINE: usize = 31;
pub const ENDED_AT: usize = 39;
pub const BORROWER: usize = 47;
pub const LENDER: usize = 79;
pub const ID: usize = 111;
pub const BUMP: usize = 119;
pub const SOL_OWED: usize = 120;
pub const USDC_PAID: usize = 128;

pub const OPEN: u8 = 1;
pub const ACTIVE: u8 = 2;
pub const REPAID: u8 = 3;
pub const DEFAULTED: u8 = 4;
pub const CANCELLED: u8 = 5;

pub const SOL: u8 = 0;
pub const USDC: u8 = 1;

pub const CREATE: u8 = 0;
pub const CANCEL: u8 = 1;
pub const ACCEPT: u8 = 2;
pub const REPAY: u8 = 3;
pub const CLAIM: u8 = 4;
pub const PAY_OUT: u8 = 5;
pub const REFUND: u8 = 6;

/// Why a call is refused: one of the codes below, or the error of the network, the System program
/// or the Token program, unchanged.
pub struct Error(pub u64);

impl Error {
    /// Wrong length, action, side, kind or coin in the call data.
    pub const DATA: Error = Error(101);
    /// A wrong account, or a wrong number of accounts.
    pub const ACCOUNT: Error = Error(102);
    /// The first account did not sign.
    pub const SIGNER: Error = Error(103);
    /// Not a loan of this program.
    pub const LOAN: Error = Error(104);
    /// The loan is not in the right phase, or not yet paid out.
    pub const PHASE: Error = Error(105);
    /// The terms or the borrower are not the stored ones.
    pub const TERMS: Error = Error(106);
    /// The deadline has not been reached.
    pub const EARLY: Error = Error(107);
    /// An amount or the deadline is too large.
    pub const AMOUNT: Error = Error(108);
    /// Not a token account, or it belongs to someone else.
    pub const TOKEN: Error = Error(109);
}

pub type R<T> = Result<T, Error>;

/// Money that a signer brings into the loan.
pub struct Payment {
    pub coin: u8,
    pub amount: u64,
}

// ---------------------------------------------------------------- bytes

/// The `n`-byte number at `i`, for `n` up to 8.
pub fn num(v: &[u8], i: usize, n: usize) -> u64 {
    let mut x = 0;
    let mut j = 0;
    while j < n {
        x |= (v[i + j] as u64) << (8 * j);
        j += 1;
    }
    x
}

/// Writes `x` as 8 bytes at `i`.
pub fn put(st: &mut State, i: usize, x: u64) {
    let mut j = 0;
    while j < 8 {
        st[i + j] = (x >> (8 * j)) as u8;
        j += 1;
    }
}

/// The key at `i`.
pub fn key(st: &State, i: usize) -> Key {
    let mut k = [0; 32];
    let mut j = 0;
    while j < 32 {
        k[j] = st[i + j];
        j += 1;
    }
    k
}

/// Copies `n` bytes of `v` from `i` into the state at `at`.
pub fn copy(st: &mut State, at: usize, v: &[u8], i: usize, n: usize) {
    let mut j = 0;
    while j < n {
        st[at + j] = v[i + j];
        j += 1;
    }
}

/// Whether the `n` state bytes at `at` equal those of `v` at `i`.
pub fn same(st: &State, at: usize, v: &[u8], i: usize, n: usize) -> bool {
    let mut j = 0;
    while j < n {
        if st[at + j] != v[i + j] {
            return false;
        }
        j += 1;
    }
    true
}

// ---------------------------------------------------------------- rules

/// The exact length of the call data of an action, 0 if there is no such action.
fn length(action: u8) -> usize {
    match action {
        CREATE => 39,
        ACCEPT => 31,
        REPAY => 63,
        PAY_OUT => 2,
        CANCEL | CLAIM | REFUND => 1,
        _ => 0,
    }
}

/// The action, if the call data is well formed.
pub fn decode(d: &[u8]) -> R<u8> {
    if d.len() == 0 {
        return Err(Error::DATA);
    }
    let action = d[0];
    if d.len() != length(action) {
        return Err(Error::DATA);
    }
    // Side, kind and coin are 0 or 1. Accept and repay compare theirs with the stored terms.
    if action == CREATE && (d[9] > 1 || d[10] > 1) {
        return Err(Error::DATA);
    }
    if action == PAY_OUT && d[1] > 1 {
        return Err(Error::DATA);
    }
    Ok(action)
}

pub fn add(x: u64, y: u64) -> R<u64> {
    match x.checked_add(y) {
        Some(z) => Ok(z),
        None => Err(Error::AMOUNT),
    }
}

pub fn sub(x: u64, y: u64) -> R<u64> {
    match x.checked_sub(y) {
        Some(z) => Ok(z),
        None => Err(Error::AMOUNT),
    }
}

/// 1% of the principal, rounded up.
pub fn fee(p: u64) -> u64 {
    p / 100 + if p % 100 == 0 { 0 } else { 1 }
}

/// The other side, or the other coin.
pub fn other(x: u8) -> u8 {
    if x == 0 {
        1
    } else {
        0
    }
}

/// Where the key of a side is stored.
pub fn party(side: u8) -> usize {
    if side == 0 {
        BORROWER
    } else {
        LENDER
    }
}

/// Where the key of the maker is stored.
pub fn maker(st: &State) -> usize {
    party(st[SIDE])
}

/// What a side brings in: the borrower the collateral, the lender the principal and the fee.
/// Refuses a principal whose fee does not fit, for both sides.
pub fn stake(st: &State, side: u8) -> R<Payment> {
    let p = num(st, PRINCIPAL, 8);
    let total = add(p, fee(p))?;
    if side == 0 {
        return Ok(Payment {
            coin: other(st[KIND]),
            amount: num(st, COLLATERAL, 8),
        });
    }
    Ok(Payment {
        coin: st[KIND],
        amount: total,
    })
}

/// Fills an all-zero state with a new offer. Returns what the maker brings in.
pub fn create(st: &mut State, d: &[u8], signer: &Key, bump: u8) -> R<Payment> {
    st[PHASE] = OPEN;
    copy(st, TERMS, d, 9, 30);
    copy(st, BORROWER, signer, 0, 32);
    copy(st, LENDER, signer, 0, 32);
    copy(st, ID, d, 1, 8);
    st[BUMP] = bump;
    let side = st[SIDE];
    let stake = stake(st, side)?;
    if stake.coin == SOL {
        put(st, SOL_OWED, stake.amount);
    }
    Ok(stake)
}

/// Starts the loan. Returns what the taker brings in.
pub fn accept(st: &mut State, d: &[u8], signer: &Key, now: i64) -> R<Payment> {
    if st[PHASE] != OPEN {
        return Err(Error::PHASE);
    }
    if !same(st, TERMS, d, 1, 30) {
        return Err(Error::TERMS);
    }
    let side = other(st[SIDE]);
    copy(st, party(side), signer, 0, 32);
    let deadline = match now.checked_add(num(st, DURATION, 4) as i64) {
        Some(t) => t,
        None => return Err(Error::AMOUNT),
    };
    put(st, DEADLINE, deadline as u64);
    // The principal and the fee leave in this same call; only collateral stays.
    let owed = if st[KIND] == SOL {
        0
    } else {
        num(st, COLLATERAL, 8)
    };
    put(st, SOL_OWED, owed);
    st[PHASE] = ACTIVE;
    stake(st, side)
}

/// Ends a loan as repaid. Returns what the payer brings in.
pub fn repay(st: &mut State, d: &[u8], now: i64) -> R<Payment> {
    if st[PHASE] != ACTIVE {
        return Err(Error::PHASE);
    }
    if !same(st, TERMS, d, 1, 30) || !same(st, BORROWER, d, 31, 32) {
        return Err(Error::TERMS);
    }
    let coin = st[KIND];
    let amount = num(st, REPAYMENT, 8);
    if coin == SOL {
        put(st, SOL_OWED, amount);
    }
    finish(st, REPAID, now);
    Ok(Payment { coin, amount })
}

/// Withdraws an offer.
pub fn cancel(st: &mut State, signer: &Key, now: i64) -> R<()> {
    if st[PHASE] != OPEN {
        return Err(Error::PHASE);
    }
    let maker = maker(st);
    if !same(st, maker, signer, 0, 32) {
        return Err(Error::ACCOUNT);
    }
    finish(st, CANCELLED, now);
    Ok(())
}

/// Ends an unpaid loan.
pub fn claim(st: &mut State, signer: &Key, now: i64) -> R<()> {
    if st[PHASE] != ACTIVE {
        return Err(Error::PHASE);
    }
    if !same(st, LENDER, signer, 0, 32) {
        return Err(Error::ACCOUNT);
    }
    if now < num(st, DEADLINE, 8) as i64 {
        return Err(Error::EARLY);
    }
    finish(st, DEFAULTED, now);
    Ok(())
}

/// Ends the loan or the offer.
fn finish(st: &mut State, phase: u8, now: i64) {
    st[PHASE] = phase;
    put(st, ENDED_AT, now as u64);
}

/// Refuses a loan that has not ended.
fn ended(st: &State) -> R<()> {
    let phase = st[PHASE];
    if phase == REPAID || phase == DEFAULTED || phase == CANCELLED {
        return Ok(());
    }
    Err(Error::PHASE)
}

/// Where the key that receives `coin` is stored: the lender for the coin of the principal, the
/// borrower for the other, swapped after a default. After a cancel both keys are the maker.
fn receiver(st: &State, coin: u8) -> usize {
    let coin = if st[PHASE] == DEFAULTED {
        other(coin)
    } else {
        coin
    };
    if coin == st[KIND] {
        LENDER
    } else {
        BORROWER
    }
}

/// Marks the SOL as paid. Returns where its receiver is stored, and the amount.
pub fn pay_sol(st: &mut State) -> R<(usize, u64)> {
    ended(st)?;
    let amount = num(st, SOL_OWED, 8);
    put(st, SOL_OWED, 0);
    Ok((receiver(st, SOL), amount))
}

/// Marks the USDC as paid. Returns where the receiver of all of it is stored.
pub fn pay_usdc(st: &mut State) -> R<usize> {
    ended(st)?;
    st[USDC_PAID] = 1;
    Ok(receiver(st, USDC))
}

/// What the maker gets back once both sides are paid: all SOL above the rent minimum.
pub fn refund(st: &State, balance: u64, minimum: u64) -> R<u64> {
    ended(st)?;
    if num(st, SOL_OWED, 8) != 0 || st[USDC_PAID] == 0 {
        return Err(Error::PHASE);
    }
    if balance <= minimum {
        return Ok(0);
    }
    Ok(balance - minimum)
}
