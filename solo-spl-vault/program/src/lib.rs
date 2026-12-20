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

pub const LEN: usize = 212;
pub const MAGIC: &[u8; 8] = b"SOLOSPL2";
pub const SYSTEM: Address = Address::new_from_array([0; 32]);
pub const SEED: &[u8] = b"solo-spl-vault";
#[repr(u32)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    InvalidInstruction = 1,
    AccountCount,
    Duplicate,
    NotWritable,
    MissingSignature,
    InvalidSystem,
    InvalidTokenProgram,
    InvalidMint,
    InvalidRecipient,
    InvalidVaultTokenAccount,
    AlreadyInitialized,
    InvalidVault,
    InvalidState,
    InvalidPda,
    Unauthorized,
    ZeroAmount,
    Reserve,
    DecimalsMismatch,
    InsufficientFunds,
    Overflow,
    RecipientOwnerMismatch,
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
    pub mint: [u8; 32],
    pub decimals: u8,
    pub token: [u8; 32],
    pub recipient: [u8; 32],
    pub recipient_owner: [u8; 32],
    pub authority: [u8; 32],
    pub backup: Option<[u8; 32]>,
    pub id: u64,
    pub bump: u8,
}
impl State {
    pub fn encode(&self) -> [u8; LEN] {
        let mut d = [0; LEN];
        d[..8].copy_from_slice(MAGIC);
        d[8] = 2;
        d[9] = self.backup.is_some() as u8;
        d[10..42].copy_from_slice(&self.mint);
        d[42] = self.decimals;
        d[43..75].copy_from_slice(&self.recipient);
        d[75..107].copy_from_slice(&self.token);
        d[107..139].copy_from_slice(&self.authority);
        if let Some(b) = self.backup {
            d[139..171].copy_from_slice(&b);
        }
        d[171..179].copy_from_slice(&self.id.to_le_bytes());
        d[179] = self.bump;
        d[180..212].copy_from_slice(&self.recipient_owner);
        d
    }
    pub fn decode(d: &[u8]) -> Result<Self> {
        if d.len() != LEN || &d[..8] != MAGIC || d[8] != 2 || d[9] > 1 {
            return Err(Error::InvalidState);
        }
        let s = Self {
            mint: d[10..42].try_into().unwrap(),
            decimals: d[42],
            token: d[75..107].try_into().unwrap(),
            recipient: d[43..75].try_into().unwrap(),
            recipient_owner: d[180..212].try_into().unwrap(),
            authority: d[107..139].try_into().unwrap(),
            backup: if d[9] == 1 {
                Some(d[139..171].try_into().unwrap())
            } else {
                None
            },
            id: u64::from_le_bytes(d[171..179].try_into().unwrap()),
            bump: d[179],
        };
        if s.recipient_owner == s.authority
            || s.backup == Some(s.recipient_owner)
            || s.recipient == s.authority
            || s.backup
                .is_some_and(|b| b == s.recipient || b == s.authority)
            || (s.backup.is_none() && d[139..171] != [0; 32])
        {
            return Err(Error::InvalidState);
        }
        let keys = [s.mint, s.recipient, s.token, s.authority];
        for (i, key) in keys.iter().enumerate() {
            if keys[..i].contains(key) || s.backup == Some(*key) {
                return Err(Error::InvalidState);
            }
        }
        Ok(s)
    }
}
pub fn balances(v: u64, r: u64, amount: u64) -> Result<(u64, u64)> {
    if amount == 0 {
        return Err(Error::ZeroAmount);
    }
    let after = v.checked_sub(amount).ok_or(Error::InsufficientFunds)?;
    Ok((after, r.checked_add(amount).ok_or(Error::Overflow)?))
}
pub fn pda(
    program: &Address,
    recipient: &[u8; 32],
    mint: &[u8; 32],
    id: u64,
) -> Result<(Address, u8)> {
    Address::try_find_program_address(&[SEED, recipient, mint, &id.to_le_bytes()], program)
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

pub const TOKEN: Address = Address::new_from_array([
    6, 221, 246, 225, 215, 101, 161, 147, 217, 203, 225, 70, 206, 235, 121, 172, 28, 180, 133, 237,
    95, 91, 55, 145, 58, 140, 245, 133, 126, 255, 0, 169,
]);
pub const NATIVE_MINT: Address = Address::new_from_array([
    6, 155, 136, 87, 254, 171, 129, 132, 251, 104, 127, 99, 70, 24, 192, 53, 218, 196, 57, 220, 26,
    235, 59, 85, 152, 160, 240, 0, 0, 0, 0, 1,
]);
fn option_tag(d: &[u8]) -> bool {
    d == [0, 0, 0, 0] || d == [1, 0, 0, 0]
}
fn mint_decimals(a: &AccountView) -> core::result::Result<u8, ProgramError> {
    if a.owner() != TOKEN || a.executable() || a.address() == &NATIVE_MINT {
        return Err(Error::InvalidMint.into());
    }
    let d = a.try_borrow()?;
    if d.len() != 82 || d[45] != 1 || !option_tag(&d[..4]) || !option_tag(&d[46..50]) {
        return Err(Error::InvalidMint.into());
    }
    Ok(d[44])
}
fn token(
    a: &AccountView,
    mint: &Address,
    custody: Option<&Address>,
) -> core::result::Result<([u8; 32], u64), ProgramError> {
    let err = if custody.is_some() {
        Error::InvalidVaultTokenAccount
    } else {
        Error::InvalidRecipient
    };
    if a.owner() != TOKEN || a.executable() {
        return Err(err.into());
    }
    let d = a.try_borrow()?;
    if d.len() != 165
        || &d[..32] != mint.as_ref()
        || d[108] != 1
        || d[109..113] != [0; 4]
        || !option_tag(&d[72..76])
        || !option_tag(&d[129..133])
    {
        return Err(err.into());
    }
    if let Some(owner) = custody {
        if &d[32..64] != owner.as_ref()
            || d[72..76] != [0; 4]
            || d[121..129] != [0; 8]
            || d[129..133] != [0; 4]
        {
            return Err(err.into());
        }
    }
    Ok((
        d[32..64].try_into().unwrap(),
        u64::from_le_bytes(d[64..72].try_into().unwrap()),
    ))
}
pub fn process_instruction(
    program: &Address,
    accounts: &mut [AccountView],
    data: &[u8],
) -> ProgramResult {
    let ix = decode(data)?;
    let count = match ix {
        Instruction::Create { backup, .. } => 7 + backup as usize,
        _ => 6,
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
            let (v, rest) = accounts.split_at_mut(1);
            let vault = &mut v[0];
            let recipient = &rest[0];
            let mint = &rest[1];
            let custody = &rest[2];
            let authority = &rest[3];
            writable(vault)?;
            signer(authority)?;
            if backup {
                signer(&rest[6])?;
            }
            if rest[4].address() != &TOKEN || !rest[4].executable() {
                return Err(Error::InvalidTokenProgram.into());
            }
            if rest[5].address() != &SYSTEM || !rest[5].executable() {
                return Err(Error::InvalidSystem.into());
            }
            let decimals = mint_decimals(mint)?;
            let (owner, _) = token(recipient, mint.address(), None)?;
            if &owner == authority.address().as_array()
                || &owner == vault.address().as_array()
                || (backup && &owner == rest[6].address().as_array())
            {
                return Err(Error::InvalidRecipient.into());
            }
            token(custody, mint.address(), Some(vault.address()))?;
            if vault.owner() == *program {
                return Err(Error::AlreadyInitialized.into());
            }
            if vault.owner() != SYSTEM || vault.data_len() != 0 || vault.executable() {
                return Err(Error::InvalidVault.into());
            }
            let (expected, bump) = pda(
                program,
                recipient.address().as_array(),
                mint.address().as_array(),
                id,
            )?;
            if vault.address() != &expected {
                return Err(Error::InvalidPda.into());
            }
            if vault.lamports() == 0 || vault.lamports() < Rent::get()?.try_minimum_balance(LEN)? {
                return Err(Error::Reserve.into());
            }
            let state = State {
                mint: *mint.address().as_array(),
                decimals,
                token: *custody.address().as_array(),
                recipient: *recipient.address().as_array(),
                recipient_owner: owner,
                authority: *authority.address().as_array(),
                backup: if backup {
                    Some(*rest[6].address().as_array())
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
                Seed::from(mint.address().as_ref()),
                Seed::from(&id_bytes),
                Seed::from(&bump_bytes),
            ];
            let signers = [Signer::from(&seeds)];
            let metas = [InstructionAccount::writable_signer(vault.address())];
            let mut allocate = [0; 12];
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
            let mut assign = [0; 36];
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
            let [vault, recipient, mint, custody, authority, token_program] = accounts else {
                unreachable!()
            };
            writable(recipient)?;
            writable(custody)?;
            signer(authority)?;
            if token_program.address() != &TOKEN || !token_program.executable() {
                return Err(Error::InvalidTokenProgram.into());
            }
            if vault.owner() != *program || vault.executable() {
                return Err(Error::InvalidVault.into());
            }
            let state = State::decode(&vault.try_borrow()?)?;
            if recipient.address().as_array() != &state.recipient {
                return Err(Error::InvalidRecipient.into());
            }
            if mint.address().as_array() != &state.mint {
                return Err(Error::InvalidMint.into());
            }
            if custody.address().as_array() != &state.token {
                return Err(Error::InvalidVaultTokenAccount.into());
            }
            if authority.address().as_array() != &state.authority
                && state.backup.as_ref() != Some(authority.address().as_array())
            {
                return Err(Error::Unauthorized.into());
            }
            let (expected, bump) = pda(program, &state.recipient, &state.mint, state.id)?;
            if vault.address() != &expected || bump != state.bump {
                return Err(Error::InvalidPda.into());
            }
            if mint_decimals(mint)? != state.decimals {
                return Err(Error::DecimalsMismatch.into());
            }
            let (owner, r) = token(recipient, mint.address(), None)?;
            if owner != state.recipient_owner {
                return Err(Error::RecipientOwnerMismatch.into());
            }
            let (_, v) = token(custody, mint.address(), Some(vault.address()))?;
            balances(v, r, amount)?;
            let id_bytes = state.id.to_le_bytes();
            let bump_bytes = [state.bump];
            let seeds = [
                Seed::from(SEED),
                Seed::from(&state.recipient),
                Seed::from(&state.mint),
                Seed::from(&id_bytes),
                Seed::from(&bump_bytes),
            ];
            let signers = [Signer::from(&seeds)];
            let metas = [
                InstructionAccount::writable(custody.address()),
                InstructionAccount::readonly(mint.address()),
                InstructionAccount::writable(recipient.address()),
                InstructionAccount::readonly_signer(vault.address()),
            ];
            let mut transfer = [0; 10];
            transfer[0] = 12;
            transfer[1..9].copy_from_slice(&amount.to_le_bytes());
            transfer[9] = state.decimals;
            invoke_signed(
                &InstructionView {
                    program_id: &TOKEN,
                    accounts: &metas,
                    data: &transfer,
                },
                &[&*custody, &*mint, &*recipient, &*vault],
                &signers,
            )?;
        }
    }
    Ok(())
}
