#![no_std]
use pinocchio::{
    cpi::{invoke_signed, Seed, Signer},
    error::ProgramError,
    instruction::{InstructionAccount, InstructionView},
    sysvars::{rent::Rent, Sysvar},
    AccountView, Address, ProgramResult,
};
#[cfg(not(feature = "no-entrypoint"))]
pinocchio::program_entrypoint!(process_instruction);
#[cfg(not(feature = "no-entrypoint"))]
pinocchio::no_allocator!();
#[cfg(not(feature = "no-entrypoint"))]
pinocchio::nostd_panic_handler!();

pub const LEN: usize = 115;
pub const MAGIC: &[u8; 8] = b"SOLOVLT1";
pub const SYSTEM: Address = Address::new_from_array([0; 32]);
pub const SEED: &[u8] = b"solo-vault";
#[repr(u32)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    InvalidInstruction = 1,
    AccountCount,
    Duplicate,
    NotWritable,
    MissingSignature,
    InvalidSystem,
    InvalidRecipient,
    AlreadyInitialized,
    InvalidVault,
    InvalidState,
    InvalidPda,
    Unauthorized,
    ZeroAmount,
    InsufficientFunds,
    Reserve,
    Overflow,
}
impl From<Error> for ProgramError {
    fn from(e: Error) -> Self {
        Self::Custom(e as u32)
    }
}
type Result<T> = core::result::Result<T, Error>;
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Instruction {
    Create { id: u64, backup: bool },
    Withdraw { amount: u64 },
}
pub fn decode(d: &[u8]) -> Result<Instruction> {
    match d.first() {
        Some(0) if d.len() == 10 && d[9] <= 1 => Ok(Instruction::Create {
            id: u64::from_le_bytes(d[1..9].try_into().unwrap()),
            backup: d[9] == 1,
        }),
        Some(1) if d.len() == 9 => Ok(Instruction::Withdraw {
            amount: u64::from_le_bytes(d[1..9].try_into().unwrap()),
        }),
        _ => Err(Error::InvalidInstruction),
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct State {
    pub recipient: [u8; 32],
    pub authority: [u8; 32],
    pub backup: Option<[u8; 32]>,
    pub id: u64,
    pub bump: u8,
}
impl State {
    pub fn encode(&self) -> [u8; LEN] {
        let mut d = [0; LEN];
        d[..8].copy_from_slice(MAGIC);
        d[8] = 1;
        d[9] = self.backup.is_some() as u8;
        d[10..42].copy_from_slice(&self.recipient);
        d[42..74].copy_from_slice(&self.authority);
        if let Some(b) = self.backup {
            d[74..106].copy_from_slice(&b);
        }
        d[106..114].copy_from_slice(&self.id.to_le_bytes());
        d[114] = self.bump;
        d
    }
    pub fn decode(d: &[u8]) -> Result<Self> {
        if d.len() != LEN || &d[..8] != MAGIC || d[8] != 1 || d[9] > 1 {
            return Err(Error::InvalidState);
        }
        let s = Self {
            recipient: d[10..42].try_into().unwrap(),
            authority: d[42..74].try_into().unwrap(),
            backup: if d[9] == 1 {
                Some(d[74..106].try_into().unwrap())
            } else {
                None
            },
            id: u64::from_le_bytes(d[106..114].try_into().unwrap()),
            bump: d[114],
        };
        if s.recipient == s.authority
            || s.backup
                .is_some_and(|b| b == s.recipient || b == s.authority)
            || (s.backup.is_none() && d[74..106] != [0; 32])
        {
            return Err(Error::InvalidState);
        }
        Ok(s)
    }
}
pub fn balances(v: u64, r: u64, amount: u64, reserve: u64) -> Result<(u64, u64)> {
    if amount == 0 {
        return Err(Error::ZeroAmount);
    }
    let after = v.checked_sub(amount).ok_or(Error::InsufficientFunds)?;
    if after < reserve || after == 0 {
        return Err(Error::Reserve);
    }
    Ok((after, r.checked_add(amount).ok_or(Error::Overflow)?))
}
pub fn pda(program: &Address, recipient: &[u8; 32], id: u64) -> Result<(Address, u8)> {
    Address::try_find_program_address(&[SEED, recipient, &id.to_le_bytes()], program)
        .ok_or(Error::InvalidPda)
}
fn writable(a: &AccountView) -> ProgramResult {
    if a.is_writable() {
        Ok(())
    } else {
        Err(Error::NotWritable.into())
    }
}
fn signer(a: &AccountView) -> ProgramResult {
    if a.is_signer() {
        Ok(())
    } else {
        Err(Error::MissingSignature.into())
    }
}
pub fn process_instruction(
    program: &Address,
    accounts: &mut [AccountView],
    data: &[u8],
) -> ProgramResult {
    let ix = decode(data)?;
    let count = match ix {
        Instruction::Create { backup, .. } => 4 + backup as usize,
        _ => 3,
    };
    if accounts.len() != count {
        return Err(Error::AccountCount.into());
    }
    for i in 0..accounts.len() {
        for j in 0..i {
            if accounts[i].address() == accounts[j].address() {
                return Err(Error::Duplicate.into());
            }
        }
    }
    match ix {
        Instruction::Create { id, backup } => {
            let (vaults, rest) = accounts.split_at_mut(1);
            let vault = &mut vaults[0];
            let recipient = &rest[0];
            let authority = &rest[1];
            let system = &rest[2];
            writable(vault)?;
            signer(authority)?;
            if backup {
                signer(&rest[3])?;
            }
            if system.address() != &SYSTEM || !system.executable() {
                return Err(Error::InvalidSystem.into());
            }
            if recipient.owner() != SYSTEM || recipient.data_len() != 0 || recipient.executable() {
                return Err(Error::InvalidRecipient.into());
            }
            if vault.owner() == *program {
                return Err(Error::AlreadyInitialized.into());
            }
            if vault.owner() != SYSTEM || vault.data_len() != 0 || vault.executable() {
                return Err(Error::InvalidVault.into());
            }
            let (expected, bump) = pda(program, recipient.address().as_array(), id)?;
            if vault.address() != &expected {
                return Err(Error::InvalidPda.into());
            }
            let reserve = Rent::get()?.try_minimum_balance(LEN)?;
            if vault.lamports() < reserve || vault.lamports() == 0 {
                return Err(Error::Reserve.into());
            }
            let state = State {
                recipient: *recipient.address().as_array(),
                authority: *authority.address().as_array(),
                backup: if backup {
                    Some(*rest[3].address().as_array())
                } else {
                    None
                },
                id,
                bump,
            };
            let id_bytes = id.to_le_bytes();
            let bump_bytes = [bump];
            let seeds = [
                Seed::from(SEED),
                Seed::from(recipient.address().as_ref()),
                Seed::from(&id_bytes),
                Seed::from(&bump_bytes),
            ];
            let signers = [Signer::from(&seeds)];
            let metas = [InstructionAccount::writable_signer(vault.address())];
            let mut allocate = [0u8; 12];
            allocate[0] = 8;
            allocate[4..].copy_from_slice(&(LEN as u64).to_le_bytes());
            invoke_signed(
                &InstructionView {
                    program_id: &SYSTEM,
                    accounts: &metas,
                    data: &allocate,
                },
                &[&*vault],
                &signers,
            )?;
            let mut assign = [0u8; 36];
            assign[0] = 1;
            assign[4..].copy_from_slice(program.as_ref());
            invoke_signed(
                &InstructionView {
                    program_id: &SYSTEM,
                    accounts: &metas,
                    data: &assign,
                },
                &[&*vault],
                &signers,
            )?;
            vault.try_borrow_mut()?.copy_from_slice(&state.encode());
        }
        Instruction::Withdraw { amount } => {
            let [vault, recipient, authority] = accounts else {
                unreachable!()
            };
            writable(vault)?;
            writable(recipient)?;
            signer(authority)?;
            if vault.owner() != *program || vault.executable() {
                return Err(Error::InvalidVault.into());
            }
            let state = State::decode(&vault.try_borrow()?)?;
            if recipient.address().as_array() != &state.recipient {
                return Err(Error::InvalidRecipient.into());
            }
            if authority.address().as_array() != &state.authority
                && state.backup.as_ref() != Some(authority.address().as_array())
            {
                return Err(Error::Unauthorized.into());
            }
            let (expected, bump) = pda(program, &state.recipient, state.id)?;
            if vault.address() != &expected || bump != state.bump {
                return Err(Error::InvalidPda.into());
            }
            let reserve = Rent::get()?.try_minimum_balance(LEN)?;
            let (v, r) = balances(vault.lamports(), recipient.lamports(), amount, reserve)?;
            vault.set_lamports(v);
            recipient.set_lamports(r);
        }
    }
    Ok(())
}
