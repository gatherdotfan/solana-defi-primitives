//! A tiny program around the CPI sample of the guide. Never deploy it: anyone may use its hands.
//!
//! Its PDA ["hand", owner, bump] is the borrower. Call data:
//!   0, terms (30), owner (32), bump, loan (32): the sample `repay_by_cpi`, exactly as printed. A real
//!      program takes terms and loan from its own storage
//!   1, owner (32), bump, call data: any other action, signed by the hand. The accounts are the
//!      list of the action, then the loan program. The flags come from the outer transaction.
#![allow(dead_code)]
include!(env!("GUIDE_RS"));

// The printed `settle` wants an `Entry`. It is compiled here too, for the chain.
struct Entry {
    principal_booked: bool,
    end_booked: [bool; 2],
    free: [u64; 2],
}
impl Entry {
    fn add(&mut self, coin: u8, amount: u64) {
        self.free[coin as usize] += amount
    }
}

pinocchio::entrypoint!(process_instruction, 9);

pub fn process_instruction(_program: &Address, accounts: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let bad = ProgramError::InvalidInstructionData;
    match data {
        [0, rest @ ..] if rest.len() == 95 => {
            let own_loan = Address::new_from_array(rest[63..].try_into().unwrap());
            let own_usdc = ata(accounts[0].address());
            let (terms, owner) = (rest[..30].try_into().unwrap(), rest[30..62].try_into().unwrap());
            repay_by_cpi(accounts, &own_loan, &own_usdc, terms, owner, rest[62])
        }
        [1, rest @ ..] if rest.len() > 33 => {
            let (owner, bump, call) = (&rest[..32], &rest[32..33], &rest[33..]);
            let (_, accounts) = accounts.split_last().ok_or(ProgramError::NotEnoughAccountKeys)?;
            let list: Vec<InstructionAccount> = accounts
                .iter()
                .enumerate()
                .map(|(i, a)| InstructionAccount::new(a.address(), a.is_writable(), i == 0 || a.is_signer()))
                .collect();
            let views: Vec<&AccountView> = accounts.iter().collect();
            let seeds = [Seed::from(b"hand"), Seed::from(owner), Seed::from(bump)];
            pinocchio::cpi::invoke_signed_with_slice(
                &InstructionView { program_id: &LOAN_PROGRAM, accounts: &list, data: call },
                &views,
                &[Signer::from(&seeds)],
            )
        }
        _ => Err(bad),
    }
}
