//! Local fixture only. No access control. Never deploy. Mode 16 signs a mock indexed Squads custody.
#![no_std]
use pinocchio::{
    cpi::{invoke_signed_with_bounds, Seed, Signer},
    error::ProgramError,
    instruction::{InstructionAccount, InstructionView},
    AccountView, Address, ProgramResult,
};
pinocchio::program_entrypoint!(process_instruction);
pinocchio::no_allocator!();
pinocchio::nostd_panic_handler!();
const TARGET: Address = Address::new_from_array([77; 32]);

fn process_instruction(
    program: &Address,
    accounts: &mut [AccountView],
    data: &[u8],
) -> ProgramResult {
    let (mode, payload) = data
        .split_first()
        .ok_or(ProgramError::InvalidInstructionData)?;
    if *mode > 16 {
        return Err(ProgramError::InvalidInstructionData);
    }
    let (target, forwarded) = accounts
        .split_last()
        .ok_or(ProgramError::NotEnoughAccountKeys)?;
    if target.address() != &TARGET || !target.executable() {
        return Err(ProgramError::IncorrectProgramId);
    }
    if !(2..=14).contains(&forwarded.len()) {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let q = forwarded.last().unwrap().address();
    let vault: &[&[u8]] = &[b"multisig", q.as_ref(), b"vault", &[0]];
    let (primary, p_bump) = Address::try_find_program_address(
        if *mode == 16 {
            vault
        } else {
            &[b"authority", &[0]]
        },
        program,
    )
    .ok_or(ProgramError::InvalidSeeds)?;
    let (backup, b_bump) = Address::try_find_program_address(&[b"authority", &[1]], program)
        .ok_or(ProgramError::InvalidSeeds)?;
    let mut metas = core::array::from_fn::<_, 14, _>(|_| InstructionAccount::readonly(&TARGET));
    let mut views = [&forwarded[0]; 14];
    for (i, account) in forwarded.iter().enumerate() {
        let requested_pda = (account.address() == &primary && (mode & 5 != 0 || *mode == 16))
            || (account.address() == &backup && mode & 6 != 0);
        metas[i] = InstructionAccount::new(
            account.address(),
            account.is_writable() || (i == 0 && mode & 8 != 0),
            account.is_signer() || requested_pda,
        );
        views[i] = account;
    }
    let primary_bump = [p_bump];
    let backup_bump = [b_bump];
    let p_seeds = [
        Seed::from(b"authority"),
        Seed::from(&[0u8]),
        Seed::from(&primary_bump),
    ];
    let b_seeds = [
        Seed::from(b"authority"),
        Seed::from(&[1u8]),
        Seed::from(&backup_bump),
    ];
    let both = [Signer::from(&p_seeds), Signer::from(&b_seeds)];
    let seeds = [
        Seed::from(b"multisig"),
        Seed::from(q.as_ref()),
        Seed::from(b"vault"),
        Seed::from(&[0u8]),
        Seed::from(&primary_bump),
    ];
    let vault_sign = [Signer::from(&seeds)];
    let signers = if *mode == 16 {
        &vault_sign[..]
    } else {
        match mode & 3 {
            0 => &both[0..0],
            1 => &both[0..1],
            2 => &both[1..2],
            _ => &both[..],
        }
    };
    invoke_signed_with_bounds::<14, _>(
        &InstructionView {
            program_id: &TARGET,
            accounts: &metas[..forwarded.len()],
            data: payload,
        },
        &views[..forwarded.len()],
        signers,
    )
}
