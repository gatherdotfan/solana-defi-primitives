#![no_std]
//! Relay: a caller for the tests of Solo Loan. It has no rules at all. Never deploy it.
//!
//! The call data is a list of steps, done one after the other. `i` is a place in the account list.
//!
//! | Step | Bytes |
//! |---|---|
//! | 0 call | program i, number of accounts, number of own signers, (n, bump) for each own signer, (i, flags) for each account, length u16, data |
//! | 1 the bytes of an account are | i, offset, length, bytes |
//! | 2 the SOL of an account is | i, u64 |
//! | 3 move SOL directly | from i, to i, u64 |
//! | 4 write a byte | i, offset, byte |
//!
//! flags: 1 signer, 2 writable. Own signer n is the program address of ["pda", n].
use core::array::from_fn;
use pinocchio::{
    cpi::{invoke_signed_with_bounds, Seed, Signer},
    error::ProgramError,
    instruction::{InstructionAccount, InstructionView},
    AccountView, Address, ProgramResult,
};

const MAX: usize = 32;
const SIGNERS: usize = 3;

#[cfg(not(feature = "no-entrypoint"))]
mod entrypoint {
    pinocchio::program_entrypoint!(crate::process_instruction, 32);
    pinocchio::no_allocator!();
    pinocchio::nostd_panic_handler!();
}

fn take<'a>(data: &mut &'a [u8], n: usize) -> Result<&'a [u8], ProgramError> {
    let (head, tail) = data
        .split_at_checked(n)
        .ok_or(ProgramError::InvalidInstructionData)?;
    *data = tail;
    Ok(head)
}
fn byte(data: &mut &[u8]) -> Result<usize, ProgramError> {
    Ok(take(data, 1)?[0] as usize)
}
fn number(data: &mut &[u8]) -> Result<u64, ProgramError> {
    let bytes = take(data, 8)?;
    Ok(u64::from_le_bytes(from_fn(|i| bytes[i])))
}

pub fn process_instruction(
    _program: &Address,
    accounts: &mut [AccountView],
    mut data: &[u8],
) -> ProgramResult {
    let data = &mut data;
    while !data.is_empty() {
        match byte(data)? {
            0 => call(accounts, data)?,
            1 => {
                let (i, at, n) = (byte(data)?, byte(data)?, byte(data)?);
                let want = take(data, n)?;
                if accounts[i].try_borrow()?.get(at..at + n) != Some(want) {
                    return Err(ProgramError::Custom(301));
                }
            }
            2 => {
                let i = byte(data)?;
                if accounts[i].lamports() != number(data)? {
                    return Err(ProgramError::Custom(302));
                }
            }
            3 => {
                let (from, to, x) = (byte(data)?, byte(data)?, number(data)?);
                let less = accounts[from].lamports().wrapping_sub(x);
                accounts[from].set_lamports(less);
                let more = accounts[to].lamports().wrapping_add(x);
                accounts[to].set_lamports(more);
            }
            4 => {
                let (i, at, x) = (byte(data)?, byte(data)?, byte(data)?);
                accounts[i].try_borrow_mut()?[at] = x as u8;
            }
            _ => return Err(ProgramError::InvalidInstructionData),
        }
    }
    Ok(())
}

#[inline(never)]
fn call(accounts: &[AccountView], data: &mut &[u8]) -> ProgramResult {
    let (program, count, own) = (byte(data)?, byte(data)?, byte(data)?);
    let own_list = take(data, 2 * own)?;
    let list = take(data, 2 * count)?;
    let n = take(data, 2)?;
    let payload = take(data, u16::from_le_bytes([n[0], n[1]]) as usize)?;
    if count > MAX || own > SIGNERS {
        return Err(ProgramError::InvalidInstructionData);
    }
    // Places that are not used repeat the called program; only the first `count` are passed on.
    let place = |i: usize| list.get(2 * i).map_or(program, |x| *x as usize);
    let flags = |i: usize| list.get(2 * i + 1).map_or(0, |x| *x);
    let metas: [InstructionAccount; MAX] = from_fn(|i| {
        let key = accounts[place(i)].address();
        InstructionAccount::new(key, flags(i) & 2 != 0, flags(i) & 1 != 0)
    });
    let views: [&AccountView; MAX] = from_fn(|i| &accounts[place(i)]);
    let none = [0, 0];
    let pair = |i: usize| own_list.get(2 * i..2 * i + 2).unwrap_or(&none);
    let pairs: [&[u8]; SIGNERS] = from_fn(pair);
    let seeds: [[Seed; 3]; SIGNERS] = from_fn(|i| {
        [
            Seed::from(b"pda"),
            Seed::from(&pairs[i][..1]),
            Seed::from(&pairs[i][1..]),
        ]
    });
    let signers: [Signer; SIGNERS] = from_fn(|i| Signer::from(&seeds[i]));
    invoke_signed_with_bounds::<MAX, _>(
        &InstructionView {
            program_id: accounts[program].address(),
            accounts: &metas[..count],
            data: payload,
        },
        &views[..count],
        &signers[..own],
    )
}
