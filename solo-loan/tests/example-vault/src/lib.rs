#![no_std]
//! Example lending vault: how another program can use Solo Loan. Test material, never deployed.
//!
//! A vault has one owner. It lends or borrows through the loan program with its own money.
//!
//! * **Book**: program address of ["book", owner], holds the data of the vault.
//! * **Hand**: program address of ["hand", owner], a System-owned address without data. It holds the
//!   SOL, owns the USDC account, and is the maker, taker and payer. The book cannot do this: the
//!   System program takes no SOL from an account with data.
//!
//! What this example wants to show:
//!
//! 1. The book never looks at a balance. Money going out is booked from the terms the owner signed,
//!    money coming back from the phase and the terms of the ended loan. Strangers can make payouts
//!    at any time and send stray coins, so a change of balance says nothing.
//! 2. All money coming in is booked by `settle`, and each part once. A borrower gets money at two
//!    moments: P when the offer is accepted, which can happen in a transaction of a stranger, and
//!    the collateral after the end. So P has a mark of its own. After the end the loan leaves the
//!    list. It can never come back, because a loan address is never used twice.
//! 3. cancel, repay and claim never make a payout. Anyone can send the payouts and the refund
//!    straight to the loan program, later, and then call `settle`.
//! 4. Terms always come from the owner's call data, never from the loan account.
//!
//! A limit of this example: coins that are not in the book (gifts, returned storage deposits) can be withdrawn
//! only while no loan is in the list. A real vault could give them a book of their own.
//!
//! The first five actions have the number and the call data of the loan program.
//!
//! | Action | Accounts (s signer, w writable) |
//! |---|---|
//! | 0 offer (id, terms) | owner (s,w), book (w), hand (w), L (w), U (w), hand's USDC (w), System, Token, loan program |
//! | 1 cancel | owner (s), book (w), hand, L (w), loan program |
//! | 2 take (terms) | owner (s), book (w), hand (w), L (w), U (w), hand's USDC (w), borrower's receiving account (w), treasury's receiving account (w), System, Token, loan program |
//! | 3 repay (terms) | owner (s), book (w), hand (w), L (w), U (w), hand's USDC (w), System, Token, loan program |
//! | 4 claim | owner (s), book (w), hand, L (w), loan program |
//! | 5 deposit (coin, amount) | owner (s,w), book (w), hand (w), hand's USDC (w), owner's USDC source (w), System, Token |
//! | 6 withdraw (coin, amount) | owner (s), book (w), hand (w), hand's USDC (w), receiver (w), System, Token |
//! | 7 settle | book (w), L |
//! | 8 open | owner (s,w), book (w), System |

use core::array::from_fn;
use pinocchio::{
    account::RefMut,
    cpi::{invoke_signed_with_bounds, Seed, Signer},
    error::ProgramError,
    instruction::{InstructionAccount, InstructionView},
    sysvars::{rent::Rent, Sysvar},
    AccountView, Address, ProgramResult,
};
use pinocchio_system::instructions::{CreateAccountAllowPrefund, Transfer as SolTransfer};
use pinocchio_token::instructions::Transfer as UsdcTransfer;

#[cfg(not(feature = "no-entrypoint"))]
mod entrypoint {
    // One more than any action takes, so that a list that is too long is refused.
    pinocchio::program_entrypoint!(crate::process_instruction, 12);
    pinocchio::no_allocator!();
    pinocchio::nostd_panic_handler!();
}

#[cfg(all(feature = "devnet", feature = "mainnet"))]
compile_error!("name one network, not both");
#[cfg(not(any(feature = "devnet", feature = "mainnet")))]
compile_error!("name the network: devnet or mainnet");

#[cfg(feature = "mainnet")]
const USDC: Address = Address::from_str_const("EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v");
#[cfg(not(feature = "mainnet"))]
const USDC: Address = Address::from_str_const("4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU");
const ATA_PROGRAM: Address =
    Address::from_str_const("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL");
/// Where the tests load the loan program. A real vault puts the published address here.
const LOAN_PROGRAM: Address = Address::new_from_array(*b"0123456789abcdefghijklmnopqrstuv");

// Actions. 0 to 4 are also the numbers of the loan program.
const OFFER: u8 = 0;
const CANCEL: u8 = 1;
const TAKE: u8 = 2;
const REPAY: u8 = 3;
const CLAIM: u8 = 4;
const DEPOSIT: u8 = 5;
const WITHDRAW: u8 = 6;
const SETTLE: u8 = 7;
const OPEN: u8 = 8;

const SOL: usize = 0;

// The 129 bytes of a loan.
const LOAN_LEN: usize = 129;
const PHASE: usize = 0;
const TERMS: usize = 1;
const BORROWER: usize = 47;
const LENDER: usize = 79;
const SOL_OWED: usize = 120;
const USDC_PAID: usize = 128;
const ACTIVE: u8 = 2;
const REPAID: u8 = 3;
const DEFAULTED: u8 = 4;
const CANCELLED: u8 = 5;

const TERMS_LEN: usize = 30;

/// Away from the numbers of the loan program (101 to 109) and of the Token program (0 to 19).
#[derive(Clone, Copy)]
pub enum Error {
    CallData = 201,
    Account = 202,
    Signature = 203,
    /// The book does not have this much free money.
    NotEnough = 204,
    /// The list of loans is full, or this loan is already in it.
    List = 205,
    /// The loan is not in the list: never ours, or booked before.
    NotInList = 206,
    /// Nothing to book now: the loan has not ended, or our payout has not been made yet.
    NotYet = 207,
    Overflow = 208,
}

impl From<Error> for ProgramError {
    fn from(error: Error) -> Self {
        ProgramError::Custom(error as u32)
    }
}

/// Only bytes, so it needs no alignment and every content is valid.
#[repr(C)]
struct Book {
    owner: Address,
    hand: Address,
    /// The associated USDC account of the hand.
    hand_usdc: Address,
    hand_bump: u8,
    /// Free SOL and free USDC, u64 little-endian. The hand always holds at least this much.
    free: [[u8; 8]; 2],
    /// Loans that are not booked yet. All zeros = an empty place.
    loans: [Address; 8],
    /// 1 = we are the borrower of this loan and P is booked.
    principal_booked: [u8; 8],
}

const NO_LOAN: Address = Address::new_from_array([0; 32]);
const _: () = assert!(size_of::<Book>() == 377 && align_of::<Book>() == 1);

impl Book {
    fn load<'a>(
        account: &'a mut AccountView,
        program: &Address,
    ) -> Result<RefMut<'a, Self>, ProgramError> {
        if !account.owned_by(program) || account.data_len() != size_of::<Self>() {
            return Err(Error::Account.into());
        }
        // SAFETY: the length was checked; see Book for the rest.
        Ok(RefMut::map(account.try_borrow_mut()?, |data| unsafe {
            &mut *data.as_mut_ptr().cast::<Self>()
        }))
    }

    fn free(&self, coin: usize) -> u64 {
        u64::from_le_bytes(self.free[coin])
    }

    fn add(&mut self, coin: usize, amount: u64) -> ProgramResult {
        let free = self.free(coin).checked_add(amount).ok_or(Error::Overflow)?;
        self.free[coin] = free.to_le_bytes();
        Ok(())
    }

    fn subtract(&mut self, coin: usize, amount: u64) -> ProgramResult {
        let free = self
            .free(coin)
            .checked_sub(amount)
            .ok_or(Error::NotEnough)?;
        self.free[coin] = free.to_le_bytes();
        Ok(())
    }

    /// Refuses a loan that is already there. So the vault cannot take its own offer.
    fn remember(&mut self, loan: &Address) -> ProgramResult {
        if self.loans.contains(loan) {
            return Err(Error::List.into());
        }
        let place = self.loans.iter_mut().find(|place| **place == NO_LOAN);
        *place.ok_or(Error::List)? = loan.clone();
        Ok(())
    }
}

/// The 30 bytes of terms, the same in call data and in a loan. T is not needed here.
struct Terms {
    lender_offered: bool,
    /// The coin of P and R: 0 SOL, 1 USDC. The collateral is the other one.
    coin: usize,
    principal: u64,
    collateral: u64,
    repayment: u64,
}

impl Terms {
    fn read(bytes: &[u8]) -> Result<Self, ProgramError> {
        if bytes.len() != TERMS_LEN || bytes[0] > 1 || bytes[1] > 1 {
            return Err(Error::CallData.into());
        }
        Ok(Self {
            lender_offered: bytes[0] == 1,
            coin: bytes[1] as usize,
            principal: u64_at(bytes, 2),
            collateral: u64_at(bytes, 10),
            repayment: u64_at(bytes, 18),
        })
    }

    fn collateral_coin(&self) -> usize {
        1 - self.coin
    }

    /// What a lender puts in: P and the fee, 1% rounded up.
    fn lender_side(&self) -> Result<u64, ProgramError> {
        let fee = self.principal / 100 + u64::from(self.principal % 100 != 0);
        Ok(self.principal.checked_add(fee).ok_or(Error::Overflow)?)
    }
}

/// Every caller has checked the length before.
fn u64_at(bytes: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(from_fn(|i| bytes[at + i]))
}

#[inline(never)]
pub fn process_instruction(
    program: &Address,
    accounts: &mut [AccountView],
    data: &[u8],
) -> ProgramResult {
    match data {
        [OPEN] => open(program, accounts),
        [SETTLE] => settle(program, accounts),
        [action, args @ ..] => by_owner(program, accounts, *action, args, data),
        [] => Err(Error::CallData.into()),
    }
}

/// Makes the book. The app also creates the hand's USDC account (CreateIdempotent).
fn open(program: &Address, accounts: &mut [AccountView]) -> ProgramResult {
    let [owner, book, _system] = accounts else {
        return Err(Error::Account.into());
    };
    if !owner.is_signer() {
        return Err(Error::Signature.into());
    }
    let key = owner.address().as_array();
    let (address, bump) = Address::find_program_address(&[b"book", key], program);
    if *book.address() != address {
        return Err(Error::Account.into());
    }
    let (hand, hand_bump) = Address::find_program_address(&[b"hand", key], program);
    let (hand_usdc, _) = Address::find_program_address(
        &[
            hand.as_array(),
            pinocchio_token::ID.as_array(),
            USDC.as_array(),
        ],
        &ATA_PROGRAM,
    );
    // Works also if somebody sent SOL to the address before. A second open fails here.
    let bump = [bump];
    let seeds = [Seed::from(b"book"), Seed::from(key), Seed::from(&bump)];
    CreateAccountAllowPrefund::with_minimum_balance(
        owner,
        book,
        size_of::<Book>() as u64,
        program,
        None,
    )?
    .invoke_signed(&[Signer::from(&seeds)])?;

    let mut book = Book::load(book, program)?;
    book.owner = owner.address().clone();
    book.hand = hand;
    book.hand_usdc = hand_usdc;
    book.hand_bump = hand_bump;
    Ok(())
}

/// Every action that only the owner may do. `rest` starts with the hand.
fn by_owner(
    program: &Address,
    accounts: &mut [AccountView],
    action: u8,
    args: &[u8],
    data: &[u8],
) -> ProgramResult {
    let [owner, book, rest @ ..] = accounts else {
        return Err(Error::Account.into());
    };
    if !owner.is_signer() {
        return Err(Error::Signature.into());
    }
    let mut book = Book::load(book, program)?;
    if book.owner != *owner.address() || rest.first().map(AccountView::address) != Some(&book.hand)
    {
        return Err(Error::Account.into());
    }
    let bump = [book.hand_bump];
    let seeds = [
        Seed::from(b"hand"),
        Seed::from(owner.address().as_array()),
        Seed::from(&bump),
    ];
    let hand_signs = [Signer::from(&seeds)];

    match (action, args.len()) {
        (OFFER, 38) | (TAKE, TERMS_LEN) => {
            let terms = Terms::read(&args[args.len() - TERMS_LEN..])?;
            let [_hand, loan, _u, usdc, ..] = &*rest else {
                return Err(Error::Account.into());
            };
            if *usdc.address() != book.hand_usdc {
                return Err(Error::Account.into());
            }
            book.remember(loan.address())?;
            // The maker of an offer is on the side it offers, the taker on the other one.
            if (action == OFFER) == terms.lender_offered {
                book.subtract(terms.coin, terms.lender_side()?)?;
            } else {
                book.subtract(terms.collateral_coin(), terms.collateral)?;
            }
            if action == OFFER {
                // The owner pays the storage deposit of the loan. Else the loan program takes it
                // from the hand, and the free SOL in the book would be more than what is there.
                let rent = Rent::get()?.try_minimum_balance(LOAN_LEN)?;
                SolTransfer {
                    from: owner,
                    to: loan,
                    lamports: rent.saturating_sub(loan.lamports()),
                }
                .invoke()?;
            }
            call_loan(rest, data, &hand_signs)
        }
        // Moves no money and books nothing: that is for settle.
        (CANCEL | CLAIM, 0) => call_loan(rest, data, &hand_signs),
        (REPAY, TERMS_LEN) => {
            let terms = Terms::read(args)?;
            if rest.get(3).map(AccountView::address) != Some(&book.hand_usdc) {
                return Err(Error::Account.into());
            }
            book.subtract(terms.coin, terms.repayment)?;
            // The borrower is always the hand: this vault never pays for somebody else.
            let mut call = [0; 1 + TERMS_LEN + 32];
            call[..data.len()].copy_from_slice(data);
            call[data.len()..].copy_from_slice(book.hand.as_array());
            call_loan(rest, &call, &hand_signs)
        }
        (DEPOSIT | WITHDRAW, 9) => {
            let [hand, usdc, other, _system, _token] = &*rest else {
                return Err(Error::Account.into());
            };
            let (coin, amount) = (args[0] as usize, u64_at(args, 1));
            if coin > 1 {
                return Err(Error::CallData.into());
            }
            if *usdc.address() != book.hand_usdc {
                return Err(Error::Account.into());
            }
            if action == DEPOSIT {
                book.add(coin, amount)?;
                if coin == SOL {
                    SolTransfer {
                        from: owner,
                        to: hand,
                        lamports: amount,
                    }
                    .invoke()
                } else {
                    UsdcTransfer::new(other, usdc, owner, amount).invoke()
                }
            } else {
                // While a loan is in the list, money that is not in the book may be its payout and
                // must stay. Without loans the rest is stray (gifts, returned deposits) and may go.
                let no_loans = book.loans.iter().all(|loan| *loan == NO_LOAN);
                let booked = if no_loans {
                    amount.min(book.free(coin))
                } else {
                    amount
                };
                book.subtract(coin, booked)?;
                if coin == SOL {
                    SolTransfer {
                        from: hand,
                        to: other,
                        lamports: amount,
                    }
                    .invoke_signed(&hand_signs)
                } else {
                    UsdcTransfer::new(usdc, other, hand, amount).invoke_signed(&hand_signs)
                }
            }
        }
        _ => Err(Error::CallData.into()),
    }
}

/// `accounts` are those of the loan action, then the loan program. The first one, the hand, signs.
/// The loan program checks the number, L, U and the receiving accounts. No other signature is
/// passed on, and only the fixed program is ever called.
fn call_loan(accounts: &[AccountView], data: &[u8], hand_signs: &[Signer]) -> ProgramResult {
    let count = accounts.len() - 1;
    if count == 0 || count > 8 {
        return Err(Error::Account.into());
    }
    let list: [InstructionAccount; 8] = from_fn(|i| {
        let account = &accounts[i.min(count)];
        InstructionAccount::new(account.address(), account.is_writable(), i == 0)
    });
    invoke_signed_with_bounds::<8, _>(
        &InstructionView {
            program_id: &LOAN_PROGRAM,
            accounts: &list[..count],
            data,
        },
        &accounts[..count],
        hand_signs,
    )
}

/// Books one thing that a loan brought us. Anyone may call it, again and again, until the loan has
/// left the list.
/// 1. If we are the borrower: P, as soon as the offer was accepted. It came with the accept.
/// 2. After the end: what the end gives us. This waits only for the payout to the hand, never for
///    the payout to the other side or for the refund. The loan leaves the list.
fn settle(program: &Address, accounts: &mut [AccountView]) -> ProgramResult {
    let [book, loan] = accounts else {
        return Err(Error::Account.into());
    };
    let mut book = Book::load(book, program)?;
    if !loan.owned_by(&LOAN_PROGRAM) || loan.data_len() != LOAN_LEN {
        return Err(Error::Account.into());
    }
    let place = book.loans.iter().position(|place| place == loan.address());
    let place = place.ok_or(Error::NotInList)?;

    let state = loan.try_borrow()?;
    let terms = Terms::read(&state[TERMS..TERMS + TERMS_LEN])?;
    let lent = state[LENDER..LENDER + 32] == *book.hand.as_array();
    let borrowed = state[BORROWER..BORROWER + 32] == *book.hand.as_array();

    let phase = state[PHASE];
    if borrowed && matches!(phase, ACTIVE | REPAID | DEFAULTED) && book.principal_booked[place] == 0
    {
        book.principal_booked[place] = 1;
        return book.add(terms.coin, terms.principal);
    }

    // What each side gets at the end: (is it the hand, coin, amount).
    let collateral = terms.collateral_coin();
    let (lender_gets, borrower_gets) = match phase {
        REPAID => (
            (lent, terms.coin, terms.repayment),
            (borrowed, collateral, terms.collateral),
        ),
        DEFAULTED => (
            (lent, collateral, terms.collateral),
            (borrowed, collateral, 0),
        ),
        // Only one side was ever locked; both fields are the maker.
        CANCELLED if terms.lender_offered => (
            (lent, terms.coin, terms.lender_side()?),
            (borrowed, collateral, 0),
        ),
        CANCELLED => (
            (lent, terms.coin, 0),
            (borrowed, collateral, terms.collateral),
        ),
        _ => return Err(Error::NotYet.into()),
    };
    for (ours, coin, amount) in [lender_gets, borrower_gets] {
        if ours && amount > 0 {
            let paid = if coin == SOL {
                u64_at(&state, SOL_OWED) == 0
            } else {
                state[USDC_PAID] == 1
            };
            if !paid {
                return Err(Error::NotYet.into());
            }
            book.add(coin, amount)?;
        }
    }
    book.loans[place] = NO_LOAN;
    book.principal_booked[place] = 0;
    Ok(())
}
