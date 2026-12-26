#![no_std]
//! Solo Loan: a loan between two people, SOL against USDC. See DESIGN-V2.md.
//!
//! `actions` is the program and `logic` its arithmetic; neither knows Solana. This file only
//! connects them to Solana: every method below is one read, one write or one call. It decides nothing.
use pinocchio::{
    cpi::{Seed, Signer},
    error::ProgramError,
    sysvars::{clock::Clock, rent::Rent, Sysvar},
    AccountView, Address, ProgramResult,
};
use pinocchio_system::instructions::{CreateAccountAllowPrefund, Transfer as SolTransfer};
use pinocchio_token::{
    instructions::{CloseAccount, Transfer as UsdcTransfer},
    state::Account as TokenAccount,
};

pub mod actions;
pub mod logic;
use logic::{Error, Key, State, BUMP, ID, LEN, R};

mod entrypoint {
    // 9 is one more than any action takes, so that a list that is too long is seen and refused.
    pinocchio::program_entrypoint!(crate::process_instruction, 9);
    pinocchio::no_allocator!();
    pinocchio::nostd_panic_handler!();
}

// Exactly one network must be named: with none these names are missing, with both they are
// defined twice, and neither compiles.
#[cfg(feature = "mainnet")]
pub const MINT: Address = Address::from_str_const("EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v");
#[cfg(feature = "mainnet")]
compile_error!("TREASURY is not decided yet for mainnet");
#[cfg(feature = "devnet")]
pub const MINT: Address = Address::from_str_const("4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU");
#[cfg(feature = "devnet")]
pub const TREASURY: Address =
    Address::from_str_const("7UYjvyr5D4yK1Lsbwbee8mDFymchmQpifoWpDJjSFzE5");

const ATA_PROGRAM: Address =
    Address::from_str_const("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL");

/// The call, as `actions` sees it.
struct Call<'a> {
    program: &'a Address,
    accounts: &'a mut [AccountView],
}

pub fn process_instruction(
    program: &Address,
    accounts: &mut [AccountView],
    data: &[u8],
) -> ProgramResult {
    actions::run(&mut Call { program, accounts }, data).map_err(|e| ProgramError::from(e.0))
}

/// Errors of the network and of other programs pass through unchanged.
fn pass<T>(r: Result<T, ProgramError>) -> R<T> {
    r.map_err(|e| Error(e.into()))
}

/// The seeds with which the loan account signs.
fn seeds(st: &State) -> [Seed<'_>; 4] {
    let maker = logic::maker(st);
    [
        Seed::from(b"loan"),
        Seed::from(&st[maker..maker + 32]),
        Seed::from(&st[ID..ID + 8]),
        Seed::from(&st[BUMP..BUMP + 1]),
    ]
}

impl actions::Host for Call<'_> {
    fn count(&self) -> usize {
        self.accounts.len()
    }
    fn key(&self, i: usize) -> Key {
        self.accounts[i].address().to_bytes()
    }
    fn is_signer(&self, i: usize) -> bool {
        self.accounts[i].is_signer()
    }
    fn is_ours(&self, i: usize) -> bool {
        self.accounts[i].owned_by(self.program)
    }
    fn data_len(&self, i: usize) -> usize {
        self.accounts[i].data_len()
    }
    fn data(&self, i: usize) -> R<State> {
        let mut st = [0; LEN];
        st.copy_from_slice(&pass(self.accounts[i].try_borrow())?);
        Ok(st)
    }
    fn token(&self, i: usize) -> Option<(Key, u64)> {
        let t = TokenAccount::from_account_view(&self.accounts[i]).ok()?;
        Some((t.owner().to_bytes(), t.amount()))
    }
    fn lamports(&self, i: usize) -> u64 {
        self.accounts[i].lamports()
    }

    fn loan_address(&self, maker: &Key, id: u64) -> (Key, u8) {
        let (key, bump) =
            Address::find_program_address(&[b"loan", maker, &id.to_le_bytes()], self.program);
        (key.to_bytes(), bump)
    }
    fn ata(&self, owner: &Key) -> Key {
        let seeds = [owner, pinocchio_token::ID.as_ref(), MINT.as_ref()];
        Address::find_program_address(&seeds, &ATA_PROGRAM)
            .0
            .to_bytes()
    }
    fn treasury(&self) -> Key {
        TREASURY.to_bytes()
    }
    fn now(&self) -> R<i64> {
        Ok(pass(Clock::get())?.unix_timestamp)
    }
    fn rent(&self) -> R<u64> {
        pass(pass(Rent::get())?.try_minimum_balance(LEN))
    }

    #[inline(never)]
    fn create_loan(&mut self, payer: usize, l: usize, st: &State) -> R<()> {
        let (payer, l) = (&self.accounts[payer], &self.accounts[l]);
        let create = CreateAccountAllowPrefund::with_minimum_balance(
            payer,
            l,
            LEN as u64,
            self.program,
            None,
        );
        pass(pass(create)?.invoke_signed(&[Signer::from(&seeds(st))]))
    }
    #[inline(never)]
    fn sol_in(&mut self, from: usize, l: usize, lamports: u64) -> R<()> {
        let (from, to) = (&self.accounts[from], &self.accounts[l]);
        pass(SolTransfer { from, to, lamports }.invoke())
    }
    #[inline(never)]
    fn usdc_in(&mut self, from: usize, u: usize, signer: usize, amount: u64) -> R<()> {
        let a = &*self.accounts;
        pass(UsdcTransfer::new(&a[from], &a[u], &a[signer], amount).invoke())
    }
    #[inline(never)]
    fn usdc_out(&mut self, u: usize, to: usize, l: usize, amount: u64, st: &State) -> R<()> {
        let a = &*self.accounts;
        let transfer = UsdcTransfer::new(&a[u], &a[to], &a[l], amount);
        pass(transfer.invoke_signed(&[Signer::from(&seeds(st))]))
    }
    #[inline(never)]
    fn close(&mut self, u: usize, l: usize, st: &State) -> R<()> {
        let (u, l) = (&self.accounts[u], &self.accounts[l]);
        pass(CloseAccount::new(u, l, l).invoke_signed(&[Signer::from(&seeds(st))]))
    }

    fn save(&mut self, l: usize, st: &State) -> R<()> {
        pass(self.accounts[l].try_borrow_mut())?.copy_from_slice(st);
        Ok(())
    }
    fn set_lamports(&mut self, i: usize, x: u64) {
        self.accounts[i].set_lamports(x)
    }
}
