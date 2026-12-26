//! The seven actions of Solo Loan: which accounts are checked, who is paid, in which order.
//!
//! `logic` decides about the stored bytes. Everything that touches Solana goes through `Host`,
//! which `lib.rs` implements with one runtime call per method. So Charon and Aeneas can translate
//! this file and `logic` to Lean. Accounts are named by their place in the list of the call.
//!
//! Order in every action: check and decide, call other programs, save the state, move SOL
//! directly. A transfer of zero is not made.
use crate::logic::{self, Error, Key, Payment, State, BORROWER, KIND, LEN, PRINCIPAL, R};

/// What the program needs from Solana. `i`, `l`, `u`, ... are places in the list of accounts.
pub trait Host {
    /// How many accounts the call has.
    fn count(&self) -> usize;
    fn key(&self, i: usize) -> Key;
    fn is_signer(&self, i: usize) -> bool;
    /// Whether this program owns the account.
    fn is_ours(&self, i: usize) -> bool;
    fn data_len(&self, i: usize) -> usize;
    /// The data of an account of exactly `LEN` bytes.
    fn data(&self, i: usize) -> R<State>;
    /// Owner and amount of a token account, or nothing if it is not one.
    fn token(&self, i: usize) -> Option<(Key, u64)>;
    fn lamports(&self, i: usize) -> u64;

    /// The canonical address of ["loan", maker, id] and its bump.
    fn loan_address(&self, maker: &Key, id: u64) -> (Key, u8);
    /// The USDC account of `owner`.
    fn ata(&self, owner: &Key) -> Key;
    fn treasury(&self) -> Key;
    fn now(&self) -> R<i64>;
    /// The present rent minimum for `LEN` bytes.
    fn rent(&self) -> R<u64>;

    // Calls to other programs. With `st`, the loan account signs with the seeds stored there.
    /// System: makes `l` an account of this program; `payer` adds what is missing for the rent.
    fn create_loan(&mut self, payer: usize, l: usize, st: &State) -> R<()>;
    fn sol_in(&mut self, from: usize, l: usize, amount: u64) -> R<()>;
    fn usdc_in(&mut self, from: usize, u: usize, signer: usize, amount: u64) -> R<()>;
    fn usdc_out(&mut self, u: usize, to: usize, l: usize, amount: u64, st: &State) -> R<()>;
    /// Token: closes the empty `u`; its SOL goes to `l`.
    fn close(&mut self, u: usize, l: usize, st: &State) -> R<()>;

    // Direct writes to accounts.
    fn save(&mut self, l: usize, st: &State) -> R<()>;
    fn set_lamports(&mut self, i: usize, x: u64);
}

pub fn run<H: Host>(h: &mut H, d: &[u8]) -> R<()> {
    match logic::decode(d)? {
        logic::CREATE => create(h, d),
        logic::ACCEPT => accept(h, d),
        logic::REPAY => repay(h, d),
        logic::PAY_OUT => pay_out(h, d[1]),
        logic::REFUND => refund(h),
        action => cancel_or_claim(h, action),
    }
}

// ---------------------------------------------------------------- actions

fn create<H: Host>(h: &mut H, d: &[u8]) -> R<()> {
    let (maker, l, u, source) = (0, 1, 2, 3); // 4 System, 5 Token
    count(h, 6)?;
    signed(h, maker)?;
    let key = h.key(maker);
    let (address, bump) = h.loan_address(&key, logic::num(d, 1, 8));
    is(h, l, &address)?;
    usdc_account(h, u, l)?;
    token(h, u)?;
    let mut st = [0; LEN];
    let stake = logic::create(&mut st, d, &key, bump)?;
    // The System program refuses an `l` that has data or another owner, so a loan or a receipt
    // can never be created again.
    h.create_loan(maker, l, &st)?;
    bring(h, &stake, maker, source, l, u)?;
    h.save(l, &st)
}

fn accept<H: Host>(h: &mut H, d: &[u8]) -> R<()> {
    let (taker, l, u, source, borrower, treasury) = (0, 1, 2, 3, 4, 5); // 6 System, 7 Token
    count(h, 8)?;
    signed(h, taker)?;
    let mut st = load(h, l)?;
    usdc_account(h, u, l)?;
    let stake = logic::accept(&mut st, d, &h.key(taker), h.now()?)?;
    bring(h, &stake, taker, source, l, u)?;
    h.save(l, &st)?;
    let principal = logic::num(&st, PRINCIPAL, 8);
    send(
        h,
        &st,
        l,
        u,
        borrower,
        &logic::key(&st, BORROWER),
        principal,
    )?;
    send(h, &st, l, u, treasury, &h.treasury(), logic::fee(principal))
}

fn repay<H: Host>(h: &mut H, d: &[u8]) -> R<()> {
    let (payer, l, u, source) = (0, 1, 2, 3); // 4 System, 5 Token
    count(h, 6)?;
    signed(h, payer)?;
    let mut st = load(h, l)?;
    usdc_account(h, u, l)?;
    let payment = logic::repay(&mut st, d, h.now()?)?;
    bring(h, &payment, payer, source, l, u)?;
    h.save(l, &st)
}

fn cancel_or_claim<H: Host>(h: &mut H, action: u8) -> R<()> {
    let (signer, l) = (0, 1);
    count(h, 2)?;
    signed(h, signer)?;
    let mut st = load(h, l)?;
    if action == logic::CANCEL {
        logic::cancel(&mut st, &h.key(signer), h.now()?)?;
    } else {
        logic::claim(&mut st, &h.key(signer), h.now()?)?;
    }
    h.save(l, &st)
}

fn pay_out<H: Host>(h: &mut H, coin: u8) -> R<()> {
    if coin == logic::SOL {
        pay_out_sol(h)
    } else {
        pay_out_usdc(h)
    }
}

fn pay_out_sol<H: Host>(h: &mut H) -> R<()> {
    let (l, receiver) = (0, 1);
    count(h, 2)?;
    let mut st = load(h, l)?;
    let (to, amount) = logic::pay_sol(&mut st)?;
    h.save(l, &st)?;
    send_sol(h, l, receiver, &logic::key(&st, to), amount)
}

fn pay_out_usdc<H: Host>(h: &mut H) -> R<()> {
    let (l, receiver, u) = (0, 1, 2); // 3 Token
    count(h, 4)?;
    let mut st = load(h, l)?;
    usdc_account(h, u, l)?;
    let to = logic::pay_usdc(&mut st)?;
    let (_, amount) = token(h, u)?;
    send_usdc(h, &st, l, u, receiver, &logic::key(&st, to), amount)?;
    h.close(u, l, &st)?;
    h.save(l, &st)
}

fn refund<H: Host>(h: &mut H) -> R<()> {
    let (l, maker) = (0, 1);
    count(h, 2)?;
    let st = load(h, l)?;
    let amount = logic::refund(&st, h.lamports(l), h.rent()?)?;
    send_sol(h, l, maker, &logic::key(&st, logic::maker(&st)), amount)
}

// ---------------------------------------------------------------- money

/// The only way in: the signer pays the loan.
fn bring<H: Host>(
    h: &mut H,
    p: &Payment,
    signer: usize,
    source: usize,
    l: usize,
    u: usize,
) -> R<()> {
    if p.amount == 0 {
        return Ok(());
    }
    if p.coin == logic::SOL {
        h.sol_in(signer, l, p.amount)
    } else {
        h.usdc_in(source, u, signer, p.amount)
    }
}

/// The principal and the fee leave in the coin that is borrowed.
fn send<H: Host>(
    h: &mut H,
    st: &State,
    l: usize,
    u: usize,
    to: usize,
    key: &Key,
    amount: u64,
) -> R<()> {
    if st[KIND] == logic::SOL {
        send_sol(h, l, to, key, amount)
    } else {
        send_usdc(h, st, l, u, to, key, amount)
    }
}

/// SOL out: a direct credit to `key` itself. No call to another program may follow.
fn send_sol<H: Host>(h: &mut H, l: usize, to: usize, key: &Key, amount: u64) -> R<()> {
    if amount == 0 {
        return Ok(());
    }
    is(h, to, key)?;
    h.set_lamports(l, logic::sub(h.lamports(l), amount)?);
    h.set_lamports(to, logic::add(h.lamports(to), amount)?);
    Ok(())
}

/// USDC out: to the ATA of `key`, which must still belong to `key`.
fn send_usdc<H: Host>(
    h: &mut H,
    st: &State,
    l: usize,
    u: usize,
    to: usize,
    key: &Key,
    amount: u64,
) -> R<()> {
    if amount == 0 {
        return Ok(());
    }
    is(h, to, &h.ata(key))?;
    let (owner, _) = token(h, to)?;
    if owner != *key {
        return Err(Error::TOKEN);
    }
    h.usdc_out(u, to, l, amount, st)
}

// ---------------------------------------------------------------- accounts

fn count<H: Host>(h: &H, n: usize) -> R<()> {
    if h.count() != n {
        return Err(Error::ACCOUNT);
    }
    Ok(())
}

fn signed<H: Host>(h: &H, i: usize) -> R<()> {
    if !h.is_signer(i) {
        return Err(Error::SIGNER);
    }
    Ok(())
}

fn is<H: Host>(h: &H, i: usize, key: &Key) -> R<()> {
    if h.key(i) != *key {
        return Err(Error::ACCOUNT);
    }
    Ok(())
}

/// `u` must be the USDC account of `l`.
fn usdc_account<H: Host>(h: &H, u: usize, l: usize) -> R<()> {
    is(h, u, &h.ata(&h.key(l)))
}

fn token<H: Host>(h: &H, i: usize) -> R<(Key, u64)> {
    match h.token(i) {
        Some(x) => Ok(x),
        None => Err(Error::TOKEN),
    }
}

fn load<H: Host>(h: &H, l: usize) -> R<State> {
    if !h.is_ours(l) || h.data_len(l) != LEN {
        return Err(Error::LOAN);
    }
    h.data(l)
}
