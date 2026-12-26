# Solo Loan: developer guide

This guide is for engineers of apps, wallets, multisigs and other programs. It shows how to create,
accept, repay, claim and pay out a loan, from an app or from your own program by CPI.

Contents

1. [What the program does](#1-what-the-program-does)
2. [Fixed addresses](#2-fixed-addresses)
3. [The two addresses of a loan](#3-the-two-addresses-of-a-loan)
4. [Actions: accounts and call data](#4-actions-accounts-and-call-data)
5. [The loan record](#5-the-loan-record)
6. [Who is owed what](#6-who-is-owed-what)
7. [Recipes](#7-recipes)
8. [Using it from your own program](#8-using-it-from-your-own-program)
9. [Multisigs and time locks](#9-multisigs-and-time-locks)
10. [Error codes](#10-error-codes)
11. [What can go wrong outside the program](#11-what-can-go-wrong-outside-the-program)
12. [Checklist](#12-checklist)

## 1. What the program does

1. Two parties make one loan. Either USDC is borrowed with SOL as collateral, or SOL with USDC as collateral.
2. A borrower or a lender makes an **offer**. The maker's side is locked at once.
3. The first one to **accept** gets it. You cannot name a counterparty. Offers do not expire.
4. At accept, the borrower gets the principal. The collateral stays in the loan.
5. The lender pays a fee of 1% of the principal, rounded up, on top of it. A treasury receives it.
6. Anyone can **repay**, once and in full. This also works after the deadline, until the lender claims.
7. From the deadline on, the lender can **claim** an unpaid loan.
8. Repay, claim and cancel only decide who gets what. A separate **pay out** sends each coin.
9. There is no oracle, no liquidation, no partial repayment and no extension.
10. The loan account is never closed. It stays as a permanent receipt.

On mainnet the program will be made immutable at launch. After that, nobody can change it. On devnet it
stays upgradable while it is being tested: it can change there at any time.

Check the mainnet program yourself: `solana program show PROGRAM` must print `Authority: none`. (The command
needs a key file, but no SOL: `solana-keygen new` makes one.) Then dump it
with `solana program dump PROGRAM file.so`. The first bytes, as many as the published size, must have the
published SHA-256, and only zeros may follow. Do not cut off all zeros at the end: the program file itself
ends with some.

### Words used in this guide

| Word | Meaning |
|---|---|
| `L`, `U` | the loan account and its USDC account |
| maker, taker | who made the offer, who accepted it |
| `P`, `C`, `R`, `T` | principal, collateral, repayment, duration in seconds |
| side | who made the offer: 0 the borrower, 1 the lender |
| kind | the coin of `P` and `R`: 0 SOL, 1 USDC. The collateral is always the other coin |
| terms | side, kind, `P`, `C`, `R`, `T`, as one block of 30 bytes |
| ATA | the associated token account of a key, for USDC and the classic Token program |

All amounts are in base units: 1 SOL = 1,000,000,000 lamports, 1 USDC = 1,000,000 units.
`R` is the full amount to repay, interest included. It is not added to `P`.

### Example

A lender offers 1,000 USDC for 30 days, against 10 SOL. The borrower must repay 1,050 USDC.

| Moment | What moves |
|---|---|
| create | the lender locks 1,000 + 10 = 1,010 USDC |
| accept | the borrower locks 10 SOL and gets 1,000 USDC. The treasury gets 10 USDC |
| repay | the payer sends 1,050 USDC into the loan |
| pay out | 1,050 USDC to the lender, 10 SOL to the borrower |
| or, if nobody repays: claim, then pay out | 10 SOL to the lender. The borrower keeps the 1,000 USDC |

The lender earns 40 USDC if the loan is repaid: 1,050 - 1,010. Network fees and deposits come on top.

The fee is rounded up to the next base unit. For `P` = 1,000.000001 USDC (1,000,000,001 units),
1% is 10,000,000.01 units, so the fee is 10,000,001 units. If the offer is cancelled, no fee is taken.

### The life of a loan

```text
Open (1) --accept--> Active (2) --repay--> Repaid (3)
   |                     |
   |                     +------claim----> Defaulted (4)
   +------cancel-----> Cancelled (5)
```

Phases 3, 4 and 5 are final.

## 2. Fixed addresses

| What | Mainnet | Devnet |
|---|---|---|
| Loan program | not published yet | `8aDAy3oHo9E6DEqE2iLKgdVH8eFRd1qfnzZYXYTiHo6K` (a test version that can still change) |
| Treasury | not published yet | `7UYjvyr5D4yK1Lsbwbee8mDFymchmQpifoWpDJjSFzE5` |
| USDC mint | `EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v` | `4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU` |

| Program | Address |
|---|---|
| System | `11111111111111111111111111111111` |
| Token (classic) | `TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA` |
| Associated Token | `ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL` |

Take the program and treasury addresses from an official publication at launch. Never copy them from a
loan, a transaction or an error message.

## 3. The two addresses of a loan

**The loan `L`** is a program address of the loan program. Its seeds are:

| Seed | Bytes |
|---|---|
| `"loan"` | 4 |
| the maker's address | 32 |
| the id, `u64` little-endian | 8 |

Use the canonical bump, the one that `find_program_address` returns. The maker chooses the id. Each id
works once per maker, for ever. After a cancel or a repayment it is still used up.

**Its USDC account `U`** is the ATA of `L`. It always exists while a loan runs, also when no USDC is
locked. Your app creates it in the same transaction as the offer.

The code samples in this guide use these helpers. They use the crates `solana-address` (features `copy`,
`curve25519` and `decode`) and `solana-instruction`. The `todo!` constants stop the build until you fill them in.

**All samples were compiled as printed**, with only these constants filled in and a small `Entry` type added
for the last one. They were run in whole loans against the compiled devnet version of the program. This was
done in a simulated network (LiteSVM), not on a real one, with `solana-address` 2.8.0, `solana-instruction`
3.5.1 and `pinocchio` 0.12.0. The CPI sample ran inside a small program, the others in a normal test program.
Test them in your own app too.

```rust
// Sample, compiled and run.
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};

const LOAN_PROGRAM: Address = todo!("the address for your network, see section 2");
const TREASURY: Address = todo!("the one of your network");
const MINT: Address = todo!("the USDC mint of your network");
const SYSTEM: Address = Address::new_from_array([0; 32]);
const TOKEN: Address = Address::from_str_const("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
const ATA_PROGRAM: Address =
    Address::from_str_const("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL");

const SOL: u8 = 0;
const USDC: u8 = 1;

fn loan_address(maker: &Address, id: u64) -> Address {
    let seeds = [b"loan".as_ref(), maker.as_ref(), &id.to_le_bytes()];
    Address::find_program_address(&seeds, &LOAN_PROGRAM).0
}

fn ata(owner: &Address) -> Address {
    let seeds = [owner.as_ref(), TOKEN.as_ref(), MINT.as_ref()];
    Address::find_program_address(&seeds, &ATA_PROGRAM).0
}

fn writable(key: Address) -> AccountMeta {
    AccountMeta::new(key, false)
}

fn readonly(key: Address) -> AccountMeta {
    AccountMeta::new_readonly(key, false)
}

/// CreateIdempotent: makes the USDC account of `owner` if it is missing.
fn create_ata(payer: Address, owner: Address) -> Instruction {
    Instruction {
        program_id: ATA_PROGRAM,
        accounts: vec![
            AccountMeta::new(payer, true),
            writable(ata(&owner)),
            readonly(owner),
            readonly(MINT),
            readonly(SYSTEM),
            readonly(TOKEN),
        ],
        data: vec![1],
    }
}
```

## 4. Actions: accounts and call data

### Rules for every action

* Pass exactly the listed accounts, in the listed order. One more or one less is refused.
* Call data must have exactly the listed length. All numbers are little-endian.
* The signer is always the first account. pay out and refund need no signer. Someone must still pay
  the network fee of the transaction.
* `s` = signer, `w` = writable. You must set these marks yourself.
* An account that a case does not use is not looked at, but its place must be filled. For example, the
  USDC source is not used when the signer brings SOL. The signer's ATA is a good filler, also if it
  does not exist.
* `L`, `U` and the signer are always checked where they are listed, also when `U` is not used.
* The System and Token slots are not compared. Always pass the real programs, because the call needs them.
* A "receiving account" is the wallet itself for SOL, and the ATA of that wallet for USDC. No other
  USDC account can receive.
* A USDC source can be any USDC account that the signer may spend from: as owner, or as an approved
  delegate with a large enough allowance. If an owner has given an allowance to itself, that allowance
  limits its own payments too. Revoke it first.
* SOL is taken from the signer's own account. It must belong to the System program and hold no data.
* The same account may appear more than once. Maker = taker and payer = party both work.
* Zero amounts are allowed. The program does not judge the terms. It accepts `R` smaller than `P`, `R` far
  above `P`, `P` = 0 and `T` = 0. Your app must show and check them. With `P` = 0 the borrower gets nothing,
  but must still pay `R` or lose `C`.
* `T` is in **seconds**. 30 days written in milliseconds also fits, and becomes 82 years. Until then only a
  full repayment ends the loan. Show the end date in words, and ask again above one year.

### The terms block (30 bytes)

| Offset | Size | Field |
|---|---|---|
| 0 | 1 | side: 0 the borrower made the offer, 1 the lender |
| 1 | 1 | kind: 0 SOL is borrowed, 1 USDC is borrowed |
| 2 | 8 | `P`, `u64` |
| 10 | 8 | `C`, `u64` |
| 18 | 8 | `R`, `u64` |
| 26 | 4 | `T` in seconds, `u32` |

The terms of the example in section 1:

```text
01 01 00ca9a3b00000000 00e40b5402000000 80ba953e00000000 008d2700
```

### Overview

| No. | Action | When | Who signs | Call data |
|---|---|---|---|---|
| 0 | create | the address is unused | maker | 39 bytes |
| 1 | cancel | Open | maker | 1 byte |
| 2 | accept | Open | taker | 31 bytes |
| 3 | repay | Active, also after the deadline | anyone, as the payer | 63 bytes |
| 4 | claim | Active, network time >= deadline | lender | 1 byte |
| 5 | pay out | Repaid, Defaulted or Cancelled | nobody | 2 bytes |
| 6 | refund | the same, and both coins are paid out | nobody | 1 byte |

### 0 create

Locks the maker's side. A borrower locks `C`. A lender locks `P` + fee.

| # | Account | Marks |
|---|---|---|
| 0 | maker | s, w |
| 1 | `L` | w |
| 2 | `U` | w |
| 3 | maker's USDC source | w |
| 4 | System program | |
| 5 | Token program | |

| Offset | Size | Data |
|---|---|---|
| 0 | 1 | `0` |
| 1 | 8 | id, `u64` |
| 9 | 30 | terms |

`U` must exist already. `P` + fee must fit in a `u64`, for both sides. So `P` can be at most
18,264,103,043,276,783,777.

Create uses the System instruction `CreateAccountAllowPrefund`. A local test validator that is too old
to know this instruction cannot run it.

### 1 cancel

Withdraws an open offer. Moves no funds.

| # | Account | Marks |
|---|---|---|
| 0 | maker | s |
| 1 | `L` | w |

Data: one byte, `1`.

### 2 accept

The taker locks its side. The borrower gets `P`, the treasury gets the fee, and the deadline is set to
the network's time + `T`.

| # | Account | Marks |
|---|---|---|
| 0 | taker | s, w |
| 1 | `L` | w |
| 2 | `U` | w |
| 3 | taker's USDC source | w |
| 4 | borrower's receiving account, in the coin of `P` | w |
| 5 | treasury's receiving account, in the coin of `P` | w |
| 6 | System program | |
| 7 | Token program | |

| Offset | Size | Data |
|---|---|---|
| 0 | 1 | `2` |
| 1 | 30 | terms, equal to the stored ones |

The borrower is the maker if side = 0, and the taker if side = 1.

### 3 repay

The payer sends exactly `R` into the loan. Moves no other funds.

| # | Account | Marks |
|---|---|---|
| 0 | payer | s, w |
| 1 | `L` | w |
| 2 | `U` | w |
| 3 | payer's USDC source | w |
| 4 | System program | |
| 5 | Token program | |

| Offset | Size | Data |
|---|---|---|
| 0 | 1 | `3` |
| 1 | 30 | terms, equal to the stored ones |
| 31 | 32 | the borrower's address, equal to the stored one |

The collateral goes to the **borrower**, whoever pays.

### 4 claim

Ends an unpaid loan. Moves no funds.

| # | Account | Marks |
|---|---|---|
| 0 | lender | s |
| 1 | `L` | w |

Data: one byte, `4`.

### 5 pay out

Pays one coin to one person. Section 6 says to whom.

For SOL, the data is two bytes, `5 0`:

| # | Account | Marks |
|---|---|---|
| 0 | `L` | w |
| 1 | receiver's wallet | w |

For USDC, the data is two bytes, `5 1`:

| # | Account | Marks |
|---|---|---|
| 0 | `L` | w |
| 1 | receiver's ATA | w |
| 2 | `U` | w |
| 3 | Token program | |

The USDC payout sends the **whole balance** of `U`, then closes `U`. The SOL payout sends exactly the
SOL that is owed. A repeated SOL payout succeeds and does nothing. A USDC payout fails with 109 when `U`
does not exist, so also when it was made before.

### 6 refund

Returns the maker's storage deposit, as far as the receipt does not need it.

| # | Account | Marks |
|---|---|---|
| 0 | `L` | w |
| 1 | maker's wallet | w |

Data: one byte, `6`.

Refund works only after both coins are paid out. The USDC payout is needed **even if no USDC is owed**,
because it closes `U`. A refund may be repeated. With nothing to return it succeeds and does nothing.

## 5. The loan record

`L` holds 129 bytes. The layout never changes. All numbers are little-endian.

| Offset | Size | Field | Meaning |
|---|---|---|---|
| 0 | 1 | phase | 1 Open, 2 Active, 3 Repaid, 4 Defaulted, 5 Cancelled |
| 1 | 1 | side | 0 the borrower made the offer, 1 the lender |
| 2 | 1 | kind | 0 SOL borrowed, 1 USDC borrowed |
| 3 | 8 | `P` | principal, `u64` |
| 11 | 8 | `C` | collateral, `u64` |
| 19 | 8 | `R` | repayment, `u64` |
| 27 | 4 | `T` | seconds, `u32` |
| 31 | 8 | deadline | `i64`, Unix time. 0 until accepted |
| 39 | 8 | ended_at | `i64`, time of the cancel, repay or claim. 0 before. For information only |
| 47 | 32 | borrower | the maker, until a taker is written in |
| 79 | 32 | lender | the maker, until a taker is written in |
| 111 | 8 | id | `u64` |
| 119 | 1 | bump | |
| 120 | 8 | sol_owed | the SOL inside that belongs to a party, `u64` |
| 128 | 1 | usdc_paid | 1 after the USDC payout |

Bytes 1 to 30 are the terms block. The maker is the borrower if side = 0, and the lender if side = 1.

### How to read it safely

1. Check that the loan program **owns** the account.
2. Check that it has exactly 129 bytes.
3. Check that the phase is 1 to 5. Anyone can make an account of zeros that belongs to the program. It
   is not a loan.
4. Only then read the other fields.
5. Ask "am I the borrower or the lender?" only in phases **2, 3 and 4**. In Open and Cancelled there is
   no second party, and both fields hold the maker.
6. Never decide anything from the balance of `L`, or from the balance or existence of `U`. Anyone can
   send coins there. Use the phase, the terms, `sol_owed` and `usdc_paid`.
7. A loan past its deadline is **overdue**, not defaulted. It is in default only when the phase is 4.
8. Read the loan at the moment you use it. Anyone can repay or trigger a payout at any time.
9. Do things outside the chain, such as shipping goods, only after the transaction is finalized.

```rust
// Sample, compiled and run.
struct Loan {
    phase: u8,
    terms: [u8; 30],
    side: u8,
    kind: u8,
    principal: u64,
    collateral: u64,
    repayment: u64,
    duration: u32,
    deadline: i64,
    borrower: Address,
    lender: Address,
    sol_owed: u64,
    usdc_paid: bool,
}

fn bytes<const N: usize>(data: &[u8], at: usize) -> [u8; N] {
    data[at..at + N].try_into().unwrap()
}

/// `owner` is the program that owns the account, `data` its content.
fn read_loan(owner: &Address, data: &[u8]) -> Option<Loan> {
    if owner != &LOAN_PROGRAM || data.len() != 129 || !(1..=5).contains(&data[0]) {
        return None;
    }
    Some(Loan {
        phase: data[0],
        terms: bytes(data, 1),
        side: data[1],
        kind: data[2],
        principal: u64::from_le_bytes(bytes(data, 3)),
        collateral: u64::from_le_bytes(bytes(data, 11)),
        repayment: u64::from_le_bytes(bytes(data, 19)),
        duration: u32::from_le_bytes(bytes(data, 27)),
        deadline: i64::from_le_bytes(bytes(data, 31)),
        borrower: Address::new_from_array(bytes(data, 47)),
        lender: Address::new_from_array(bytes(data, 79)),
        sol_owed: u64::from_le_bytes(bytes(data, 120)),
        usdc_paid: data[128] == 1,
    })
}
```

To find loans, filter the program's accounts by size 129, by the phase at offset 0, and by a party at
offset 47 or 79. Remember rule 5 when you show the result.

Receipts are cheap to make with oneself as both parties. A credit score built on them must not trust
them blindly.

## 6. Who is owed what

| Phase | Kind | SOL inside goes to | USDC inside goes to |
|---|---|---|---|
| 1 Open | any | locked, not payable | locked, not payable |
| 2 Active | any | locked, not payable | locked, not payable |
| 3 Repaid | 0, SOL borrowed | lender: `R` | borrower: `C` |
| 3 Repaid | 1, USDC borrowed | borrower: `C` | lender: `R` |
| 4 Defaulted | 0, SOL borrowed | borrower: nothing owed | lender: `C` |
| 4 Defaulted | 1, USDC borrowed | lender: `C` | borrower: nothing owed |
| 5 Cancelled | any | maker: its own side, if that was SOL | maker: its own side, if that was USDC |

* In an Active loan the borrower's debt is `R`, in the coin of `P`.
* After a cancel, the maker's own side is:

  | Side | Kind | The maker gets back |
  |---|---|---|
  | 0, borrower | 0, SOL borrowed | `C` in USDC |
  | 0, borrower | 1, USDC borrowed | `C` in SOL |
  | 1, lender | 0, SOL borrowed | `P` + fee in SOL |
  | 1, lender | 1, USDC borrowed | `P` + fee in USDC |

* "Nothing owed" still names a receiver. USDC that somebody sent to `U` by mistake goes to that person.

**Is it paid?** Look at this only in phases 3, 4 and 5.

| Coin | Not paid yet | Paid |
|---|---|---|
| SOL | `sol_owed` > 0 | `sol_owed` = 0 |
| USDC | `usdc_paid` = 0 | `usdc_paid` = 1 |

`usdc_paid` = 0 alone does not mean that USDC is owed. Use the first table to see whether there is a
USDC amount at all.

```rust
// Sample, compiled and run.
fn fee(principal: u64) -> u64 {
    principal / 100 + u64::from(principal % 100 != 0)
}

/// Who receives a coin at the end. None while the loan has not ended.
fn receiver(loan: &Loan, coin: u8) -> Option<Address> {
    let is_principal_coin = coin == loan.kind;
    match loan.phase {
        3 if is_principal_coin => Some(loan.lender),
        3 => Some(loan.borrower),
        4 if is_principal_coin => Some(loan.borrower),
        4 => Some(loan.lender),
        5 => Some(loan.borrower), // both fields are the maker
        _ => None,
    }
}

/// How much of a coin the end of the loan gives to that receiver.
fn owed_at_end(loan: &Loan, coin: u8) -> u64 {
    let is_principal_coin = coin == loan.kind;
    match (loan.phase, is_principal_coin) {
        (3, true) => loan.repayment,
        (3, false) | (4, false) => loan.collateral,
        (5, true) if loan.side == 1 => loan.principal + fee(loan.principal),
        (5, false) if loan.side == 0 => loan.collateral,
        _ => 0,
    }
}

/// Meaningful only in phases 3, 4 and 5.
fn is_paid(loan: &Loan, coin: u8) -> bool {
    if coin == SOL { loan.sol_owed == 0 } else { loan.usdc_paid }
}
```

## 7. Recipes

### Rules for every transaction

* **Signed bytes.** The terms in accept, and the terms and borrower in repay, must be what the user saw
  and signed. Your app may read them from `L` and show them first. Never fill them in from `L` in the
  same call that sends them.
* **Refused transactions** change nothing, but they still cost the network fee.
* **Paying fees for others.** A key that signs only to pay the network fee can also be named as maker, taker
  or payer in the same transaction. Then it pays with its own funds. A fee service must check every
  instruction that names its key, and refuse those it does not expect.
* **What is left in the wallet.** A wallet that pays SOL should end with exactly nothing, or with at
  least the network's minimum for an empty wallet. Otherwise the network can refuse the transaction. Do not
  plan to end with exactly nothing: anybody can send 1 lamport to the wallet before, and then the payment is
  refused. Keep that minimum on top, above all for a repayment. Or use an empty address and fill it in the
  same transaction. For the wallet that pays the network fee this is checked before anything else, so SOL
  sent to it in the same transaction comes too late. Send it enough SOL before, or let another wallet pay the
  fee. Warn a borrower early when its wallet is too low.
* **Late landing.** A signed create, accept or repay that was not used can still land as long as its
  transaction is valid, a repay also after the deadline. It works only for that one loan address.
* **Compute.** The cost depends on the addresses and on the Token program. Simulate, and leave room.

### What to put together

| Transaction | May contain | Never contains |
|---|---|---|
| Offer | create `U` (CreateIdempotent), create | |
| Replace an offer | cancel of the old one, create `U`, create with a **new** id | the old id |
| Accept | create the borrower's USDC account if needed, accept | |
| Repay | repay. For comfort: the payout to the **borrower**, with its USDC account created first if needed | the payout to the lender |
| Claim | claim. For comfort: the payout to the **lender**, with its USDC account created first if needed | the payout to the borrower |
| Cancel | cancel alone | any payout. Only when you replace an offer, a payout that the new offer needs |
| End | create the receiver's USDC account if needed, USDC payout, SOL payout, refund | repay, claim or cancel |

**Repay, claim and cancel must never depend on a payout.** If a transaction with a comfort payout fails,
send the action alone at once. Before a repay, first make the checks in step 1 of Repay. Never add the other
side's payout. That side could break its own account, so that every repayment fails until the deadline. Then
it takes the collateral.

### Make an offer

1. Choose an id that this maker never used.
2. Derive `L` and `U`.
3. Check the maker's own ATA. It must be missing, or belong to the maker and not be frozen. If the maker
   locks USDC, the source account must exist and hold enough.
4. Show the maker the terms, the fee and the deposits. Explain that the offer stays open until it is
   cancelled, and that `T` starts when a stranger accepts. Warn when `T` is very short.
   With `T` = 0 the lender can claim at once, even in the same transaction as the accept: the borrower sells
   its collateral for `P` and gets no chance to repay.
5. Send one transaction: create `U` with CreateIdempotent, then create.
6. If you do not know whether it landed, retry with the **same id**. Use another id only when the first
   transaction has landed or can no longer land. Otherwise the maker can lock its side twice.
7. Notify the maker when the offer is accepted. The clock is running then.

The maker needs its side, plus the deposits for `L` (129 bytes) and `U` (165 bytes), plus the network
fee. Ask the network for the present deposits with `getMinimumBalanceForRentExemption`. SOL that is
already at `L` counts towards its deposit, but never towards the maker's side.

```rust
// Sample, compiled and run.
fn terms(side: u8, kind: u8, p: u64, c: u64, r: u64, t: u32) -> [u8; 30] {
    let mut b = [0; 30];
    b[0] = side;
    b[1] = kind;
    b[2..10].copy_from_slice(&p.to_le_bytes());
    b[10..18].copy_from_slice(&c.to_le_bytes());
    b[18..26].copy_from_slice(&r.to_le_bytes());
    b[26..30].copy_from_slice(&t.to_le_bytes());
    b
}

/// Both instructions go into one transaction.
fn make_offer(maker: Address, id: u64, terms: &[u8; 30]) -> [Instruction; 2] {
    let l = loan_address(&maker, id);
    let mut data = vec![0];
    data.extend(id.to_le_bytes());
    data.extend(terms);
    let create = Instruction {
        program_id: LOAN_PROGRAM,
        accounts: vec![
            AccountMeta::new(maker, true),
            writable(l),
            writable(ata(&l)),
            writable(ata(&maker)),
            readonly(SYSTEM),
            readonly(TOKEN),
        ],
        data,
    };
    [create_ata(maker, l), create]
}
```

### Take an offer

1. Read `L` safely. The phase must be 1.
2. Show the taker all terms, the present market price, and what the taker pays: `C` as the borrower,
   `P` + fee as the lender. An old offer can be far from today's price.
3. Check that `U` is not frozen. If it is, warn the taker or do not offer the loan (section 11).
4. Check the taker's own ATA, as for an offer.
5. If USDC is borrowed and the borrower's ATA is missing, create it in the same transaction, before the
   accept. The one who sends the transaction pays that deposit. The treasury's ATA must exist too; it is
   created before launch.
6. Send accept with the terms that the taker saw.
7. If the call fails with 105, read `L` again before you tell the taker anything. If `L` names the taker as
   borrower or lender, its **own** earlier accept has landed: the loan is running and the deadline counts.
   Only otherwise was somebody faster, and the taker keeps its funds.
8. Do not let the taker accept a second offer while the first accept can still land. Otherwise the taker
   may end up in both.

```rust
// Sample, compiled and run.
fn accept(l: Address, taker: Address, borrower: Address, terms: &[u8; 30]) -> Instruction {
    let kind = terms[1];
    let receiving = |key: Address| writable(if kind == SOL { key } else { ata(&key) });
    let mut data = vec![2];
    data.extend(terms);
    Instruction {
        program_id: LOAN_PROGRAM,
        accounts: vec![
            AccountMeta::new(taker, true),
            writable(l),
            writable(ata(&l)),
            writable(ata(&taker)),
            receiving(borrower), // the maker if side = 0, the taker if side = 1
            receiving(TREASURY),
            readonly(SYSTEM),
            readonly(TOKEN),
        ],
        data,
    }
}
```

A taker's transaction is easy to check in a wallet. The 30 bytes after the action byte are the terms.

### Repay

1. Read `L`. The phase must be 2. Show `R`, the coin, the borrower and the deadline. If SOL is borrowed, check
   that `U` and the borrower's USDC account are not frozen, and that the borrower's account was not given away
   (section 11). A missing account is no problem. If something is wrong, warn the payer: `R` is paid, but the
   USDC collateral stays stuck until that is repaired, possibly for ever. Do not block the repayment.
2. Send repay well before the deadline. The network's clock can differ from a normal clock, above all
   after a network stop. Others can also crowd a loan account on purpose, so that transactions land late.
3. Send repay alone, or with the payout to the borrower. If the second form fails, check again as in step 1.
   If nothing is wrong, or the payer still wants to pay, send repay alone at once.
4. Check that the phase is 3. Only then is the loan repaid.
5. Send the payouts and the refund later, in other transactions.

A late repayment works while the phase is still 2. At and after the deadline, the first valid
transaction wins: a repay or a claim.

**A plain transfer is never a repayment.** USDC sent to `U` and SOL sent to `L` do not end the loan. The
sender must still call repay, and so pays twice.

```rust
// Sample, compiled and run.
fn repay(l: Address, payer: Address, borrower: Address, terms: &[u8; 30]) -> Instruction {
    let mut data = vec![3];
    data.extend(terms);
    data.extend(borrower.as_ref());
    Instruction {
        program_id: LOAN_PROGRAM,
        accounts: vec![
            AccountMeta::new(payer, true),
            writable(l),
            writable(ata(&l)),
            writable(ata(&payer)),
            readonly(SYSTEM),
            readonly(TOKEN),
        ],
        data,
    }
}
```

### Claim

1. Read `L`. The phase must be 2, and the network's time must be at or past the deadline. Use the time
   of the Clock sysvar, not the time of your server. A program can still see the time of the block before,
   so the first block after the deadline can answer 107. Then send claim again.
2. Send claim soon after the deadline. Until the claim lands, a late repayment can still end the loan.
3. Send it alone, or with the payout to the lender. If the second form fails, send claim alone at once.
4. If it fails with 105, read the loan again. It may have been repaid. Then the lender gets `R`.

Only the lender can claim. If the lender never claims and nobody repays, the loan stays Active for ever.

### Cancel

1. The maker sends cancel. It works only in phase 1.
2. If it fails with 105, read the loan again. It may have been accepted a moment before.
3. Then send the payouts and the refund in another transaction. All of them go to the maker. Do not add them
   to the cancel: one unit of USDC that a stranger sent to `U`, or a missing USDC account of the maker, can
   make them fail, and then the offer stays open.

**To replace an offer**, put the cancel and the new create into one transaction, with a new id. So the
two offers are never open together. The old side is still inside the old loan at that moment. So the
maker needs enough funds for the new side, or a payout of the old loan between cancel and create. Add only
the payout that the new offer needs. If this transaction fails, send cancel alone at once.

```rust
// Sample, compiled and run.
/// Action 1: `who` is the maker. Action 4: `who` is the lender.
fn cancel_or_claim(action: u8, who: Address, l: Address) -> Instruction {
    Instruction {
        program_id: LOAN_PROGRAM,
        accounts: vec![AccountMeta::new_readonly(who, true), writable(l)],
        data: vec![action],
    }
}
```

### Pay out and refund

Anyone can send these. Nobody can change where the funds go.

1. Read `L`. The phase must be 3, 4 or 5. Find both receivers with section 6.
2. If the USDC receiver's ATA is missing, create it in the same transaction. Do this also when no USDC
   is owed: one unit of USDC sent to `U` by a stranger is enough to need that account.
   The sender pays the deposit of that account. The receiver can close the account later and keep the
   deposit, so a service should not pay it for strangers without a limit.
3. Send USDC payout, SOL payout, refund in one transaction, in this order. The USDC payout first puts
   the deposit of `U` into `L`, which can help after a rent rise.
4. If the transaction fails, read `L` again: somebody may have made a payout in the meantime. Then send each
   part **alone**. One broken account then holds up only its own part. Try the USDC payout also **without**
   creating the account: if `U` is empty, it needs no working account of the receiver.
5. If a payout fails because `L` or a receiver has too little SOL, add the missing SOL in the same
   transaction with a normal transfer. For `L`, the present minimum of 129 bytes plus `sol_owed`, minus what
   `L` holds after the USDC payout, is always enough. Do not add more: the missing part stays in `L`, and the
   rest goes to the maker.

```rust
// Sample, compiled and run.
fn pay_out(l: Address, coin: u8, receiver: Address) -> Instruction {
    let mut accounts = vec![writable(l)];
    if coin == SOL {
        accounts.push(writable(receiver));
    } else {
        accounts.extend([writable(ata(&receiver)), writable(ata(&l)), readonly(TOKEN)]);
    }
    Instruction { program_id: LOAN_PROGRAM, accounts, data: vec![5, coin] }
}

fn refund(l: Address, maker: Address) -> Instruction {
    Instruction {
        program_id: LOAN_PROGRAM,
        accounts: vec![writable(l), writable(maker)],
        data: vec![6],
    }
}

/// The usual end, in one transaction. None while the loan has not ended.
fn end(payer: Address, l: Address, loan: &Loan) -> Option<Vec<Instruction>> {
    let usdc_to = receiver(loan, USDC)?;
    let sol_to = receiver(loan, SOL)?;
    let maker = if loan.side == 0 { loan.borrower } else { loan.lender };
    let mut list = vec![];
    if !loan.usdc_paid {
        list.push(create_ata(payer, usdc_to));
        list.push(pay_out(l, USDC, usdc_to));
    }
    list.push(pay_out(l, SOL, sol_to));
    list.push(refund(l, maker));
    Some(list)
}
```

The refund is all that `L` holds above the present minimum: normally the deposit of `U` and any SOL sent to
`L` by mistake. After a rent rise it can be smaller or 0. It goes to the maker, also when somebody else paid
for `U`.

If USDC is sent to a loan after its payout, `U` exists again. Then the USDC payout works again, and pays
the same person. `usdc_paid` stays 1 all the time. The sample above skips this rare case.

## 8. Using it from your own program

### Who can be a party

Any address that can sign can be maker, taker or payer. A program signs with a PDA.

Use a PDA that **belongs to the System program and holds no data**. Keep your own data in another
account. The reason: the System program does not take SOL from an account with data.

| Your PDA | Can do | Cannot do |
|---|---|---|
| System-owned, no data | everything | |
| holds data | pay USDC, receive borrowed SOL and payouts, cancel, claim | pay SOL as maker, taker or payer, also not the deposit of `L` |

If an account with data has received SOL that must be repaid, first move the SOL to a System-owned
address without data. Do that in a **separate instruction before** the repay. Doing both in one
instruction normally fails. Anyone else can also repay for you.

Never turn a wallet with open loans or unpaid payouts into a program, and never assign it to another
program. The loan still ends and pays normally, but a plain transfer can no longer take the SOL out of
such an address. For the same reason, never use the address of a program as a party.

### Signing with a PDA

In the outer transaction your PDA is writable and not a signer. In the inner call it is the signer. This
sample repays a loan of your program. It uses `pinocchio` 0.12 with the feature `cpi`.

```rust
// Sample, compiled and run. LOAN_PROGRAM is a constant, never an account the caller chose.
use pinocchio::{
    cpi::{invoke_signed, Seed, Signer},
    error::ProgramError,
    instruction::{InstructionAccount, InstructionView},
    AccountView, ProgramResult,
};

/// `own_loan` and `terms` come from your own storage, never from the caller. `own_usdc` is the USDC
/// account of `hand`. Check before this who may start a repayment.
fn repay_by_cpi(
    accounts: &[AccountView],
    own_loan: &pinocchio::Address,
    own_usdc: &pinocchio::Address,
    terms: &[u8; 30],
    owner: &[u8; 32],
    bump: u8,
) -> ProgramResult {
    // The loan program itself must also be in the account list of your instruction.
    let [hand, l, u, source, system, token, _loan_program] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    // Without this, a caller could make `hand` spend from any account that it may use.
    if l.address() != own_loan || source.address() != own_usdc {
        return Err(ProgramError::InvalidArgument);
    }
    let mut data = [0; 63];
    data[0] = 3;
    data[1..31].copy_from_slice(terms);
    data[31..].copy_from_slice(hand.address().as_ref()); // we are the borrower

    let list = [
        InstructionAccount::writable_signer(hand.address()),
        InstructionAccount::writable(l.address()),
        InstructionAccount::writable(u.address()),
        InstructionAccount::writable(source.address()),
        InstructionAccount::readonly(system.address()),
        InstructionAccount::readonly(token.address()),
    ];
    let bump = [bump];
    let seeds = [Seed::from(b"hand"), Seed::from(owner), Seed::from(&bump)];
    invoke_signed(
        &InstructionView { program_id: &LOAN_PROGRAM, accounts: &list, data: &data },
        &[hand, l, u, source, system, token],
        &[Signer::from(&seeds)],
    )
}
```

The other actions work the same way, with the lists of section 4.

* Call only the fixed address of the loan program.
* **Check the USDC source in every action that your PDA signs.** The loan program takes any account that the
  signer may spend from. This includes an account of a user who approved your PDA, for a deposit for example.
  Without the check, a caller could pay your loan with that user's USDC.
* Decide who may start a repayment. `R` is due in full, however early the repayment is.
* If your program repays without a signing user, compare with terms that **your program stored itself**.
  Do not trust terms that a caller or `L` gives you in that call.
* If your program repays only its own loans, pass its own address as the borrower, **and compare the address of
  `L` with the one you stored**. Two of your loans can have the same terms. The terms do not name the lender
  or the deadline, so a caller could send the repayment of one loan into the other.
* A signature that a user gives to a program can be used for **any** loan action in that call. So users
  should sign only for programs they trust. In your own program, do not pass on signatures that the loan
  call does not need.
* If your program makes or accepts offers without a user who signs at that moment, store an end time with the
  approval. Compare it with the Clock sysvar before the call.

### Making an offer from a program

Create takes the deposit for `L` from the maker, on top of its side. A program often wants only its side
to leave the PDA. Then let somebody else send the deposit to `L` first, before create:

1. Ask the Rent sysvar for the minimum of 129 bytes.
2. Subtract the SOL that is already in `L`. Never go below zero.
3. Transfer the rest to `L` from the user who pays.
4. Call create, in the same transaction if you can. If the create never lands, the sent SOL stays at `L`. It
   can then only serve as the deposit of a later offer by the same maker with the same id.

`U` must also exist before create. The app can create it in an instruction before yours.

### When to book which funds

Your code does not run at every moment that matters. A stranger can accept your offer, repay your loan
or trigger your payout. So keep a list of your loans, and book from the **phase and the terms**. Never
book from the change of your balance around a payout. Stray coins can come with it.

Book each part **once per loan address**. An address is never used twice, so this is safe.

| What | When to book | Amount |
|---|---|---|
| Your side goes out as maker | with your create | `C`, or `P` + fee |
| Your side goes out as taker | with your accept | `C`, or `P` + fee |
| You are the borrower: the principal comes in | when you see phase 2, 3 or 4. Never in 5 | `P` |
| You repay | with your repay | `R` |
| What the end gives you | when the phase is 3, 4 or 5 **and** that coin is paid out | section 6 |

**The borrower receives funds at two moments.** `P` arrives at accept. The collateral comes back after
the end. If your program made the offer, `P` arrives inside a stranger's transaction, and your code is
not called. So keep a separate mark for "principal booked".

"Paid out" means `sol_owed` = 0 for SOL and `usdc_paid` = 1 for USDC. Before that, the funds are not in
your account yet. Do not wait for the payout to the other side, or for the refund.

```rust
// Sample, compiled and run. Anyone may call this, as often as they like. `loan` was read with
// read_loan, and its address is in your list. `me` is your PDA. `Entry` is your own record of
// one loan: two marks for the end, one for the principal, and `add` to book free funds.
fn settle(entry: &mut Entry, loan: &Loan, me: &Address) {
    let running_or_ended = matches!(loan.phase, 2 | 3 | 4);
    if running_or_ended && loan.borrower == *me && !entry.principal_booked {
        entry.principal_booked = true;
        entry.add(loan.kind, loan.principal);
    }
    if !matches!(loan.phase, 3 | 4 | 5) {
        return;
    }
    for coin in [SOL, USDC] {
        let amount = owed_at_end(loan, coin);
        if receiver(loan, coin) != Some(*me) || amount == 0 || entry.end_booked[coin as usize] {
            continue;
        }
        if is_paid(loan, coin) {
            entry.end_booked[coin as usize] = true;
            entry.add(coin, amount);
        }
    }
}
```

More rules for the books:

* The amount of the refund is recorded nowhere. Treat it as extra funds. It can include a deposit for `U`
  that somebody else paid.
* Maker and taker may be the same. If your program keeps a list of loans, it must refuse to accept its
  own offer.
* The borrower cannot end an overdue loan without repaying it, and the lender may never claim. So never
  wait for the end of a loan to free other funds.

### What cannot be caught

If a CPI fails, the whole transaction fails. Your program cannot catch the error and go on. So:

* Offer repay, claim and cancel as instructions that make **no payout**.
* Never let your program **depend on making a payout itself**. Payouts need no signature, so anyone can
  send them straight to the loan program. Your program then only reads the result.
* There is one case where a payout by CPI can never work. If the receiver of SOL is an executable
  account, a key where a program is deployed, the network refuses the payment inside a CPI. This is so
  for the SOL payout, the refund, and an accept that pays SOL to such a borrower. Sent directly, all of
  them work. PDAs and multisig vaults are not executable, so they are fine.

### Depth and compute

* At most **three** programs can stand above the loan program in the call chain. The loan program calls
  the System and Token programs below itself. A multisig counts as one of the three.
* The loan program derives addresses in most actions. The cost differs from address to address. It also
  depends on the version of the Token program. Simulate with the real accounts, and leave room.

## 9. Multisigs and time locks

* Use the **vault** address as the party, not the address of the multisig account. The vault is the one
  that signs. It works for SOL if it is System-owned and holds no data, as Squads vaults do.
* Propose repay, claim and cancel **alone**. Propose create and accept with an end time in front (see below).
  Do not put a payout into the same proposal.
* If an accept needs a missing USDC account, the person who executes the proposal creates it with
  CreateIdempotent. It goes into the same transaction, as a separate instruction before the execution.
* Approve a repayment early enough. The votes and the time lock must be over well before the deadline.
* Withdrawing an offer needs the votes and the time lock too. Until then a stranger can take it at the old
  price. The address of the loan is known in advance, so approve the cancel together with the create, as a
  proposal of its own.
* An approved create or accept **does not expire**. It can be executed much later, at an old price, also after
  it was refused once: in Squads it then stays approved.
* **The other side can choose the moment.** The maker of a borrower's USDC offer can give its USDC account away,
  so that every accept fails, and take it back when the price suits it. If an accept is refused, do not just
  try again. Look at the price again, or cancel the proposal. In Squads a cancel needs as many votes as an
  approval.
* **End time.** Put a clock check **inside** the approved transaction, directly before the create or accept. In
  the transaction that only executes the proposal it does not protect you. One ready program is Lighthouse,
  `L2TExMFKdjpN9kozasaurPirfHy9P8sbXoAN1qA3S95`. It is not ours. On mainnet it has no upgrade authority (read
  on 2026-12-25). Give it no accounts. Data, 12 bytes: `15`, `0`, `4`, then the last good Unix time in
  **seconds** as a little-endian `i64`, then `5`. After that time the whole transaction fails with custom
  6001. Leave enough time for the votes and the time lock. Read the finished proposal before you approve it: an
  app may leave the check out.
* Never put an end time before a repay, claim or cancel. If it has passed, a borrower cannot repay in time
  and can lose the collateral.
* If anybody can execute, or an approval cannot be cancelled, never approve a create or accept without an end
  time.
* A create in a proposal needs SOL in the vault for the deposit of `L`, on top of the locked side.
  Somebody can also send that deposit to `L` before. If the create never lands, that SOL stays at `L`
  (section 8). If the proposal also creates `U`, the vault pays that
  deposit too. It is simpler when the person who executes the proposal creates `U` before.
* Payouts and the refund need no signature of the multisig. Anyone can send them.
* A multisig **of the Token program** (its own M-of-N type, not Squads) cannot pay USDC into a loan
  directly: the call fails with `MissingRequiredSignature`. It can approve a normal wallet for the exact
  amount, and that wallet then pays. For a repay this is fine. In a create or accept **that wallet becomes the
  party**: only it can cancel or claim, and the loan pays it, not the multisig. A Squads vault does not have
  this limit.
* A signed durable nonce transaction stays valid until the nonce moves on. Whoever holds it chooses the moment.
  Never give a signed accept to the maker, a signed repay to the lender, or either of them to a service that
  tries again later. To withdraw it, advance the nonce.

## 10. Error codes

The loan program reports these as custom program errors. The numbers never change. If several things are
wrong, do not rely on which error comes first.

| Code | Meaning | Likely cause | What to do |
|---|---|---|---|
| 101 | Call data | wrong length or action. Side, kind or coin is not 0 or 1 | build the data as in section 4 |
| 102 | Wrong account, or wrong number of accounts | wrong order. Wrong `L`, `U` or receiver. The signer of cancel is not the maker. The signer of claim is not the lender. SOL and USDC receiving accounts mixed up | derive all addresses again and compare the list |
| 103 | Missing signature | the first account did not sign | mark it as signer. In a CPI, mark it in the inner list too |
| 104 | Not a loan of this program | wrong address or network, or the offer was never created | check the owner and the length of 129 bytes |
| 105 | Wrong phase, or not yet paid out | somebody accepted, repaid, claimed or cancelled first. A payout before the end. A refund before both payouts | read the loan again and decide again. It can be your own earlier transaction that landed. For a refund, make both payouts first, USDC also if none is owed |
| 106 | Terms or borrower differ | the values are not those of this loan | stop. Show the user the real loan and ask again |
| 107 | Too early | claim before the deadline by the network's clock | wait, then try again |
| 108 | Amount or deadline too large | `P` + fee does not fit in 64 bits | use a smaller `P` |
| 109 | Token account | the receiving USDC account is missing, or it no longer belongs to the receiver. `U` does not exist at create, or was already paid out | create the missing account with CreateIdempotent. If it was given away, only its present owner can give it back. If the USDC payout was already made (`usdc_paid` = 1), nothing is missing: do not create `U` again |

Errors of other programs and of the network pass through unchanged. Read the log to see which program
failed, because their small numbers overlap.

| Error | From | Likely cause | What to do |
|---|---|---|---|
| custom 0 | System | create at an address that was used before | choose a new id. First check whether your own create has landed |
| custom 0 | Associated Token | the USDC account was given to another owner, so it cannot be created | see section 11 |
| custom 1 | System or Token | not enough SOL or USDC, or the delegate's allowance is too small | add funds, or change the allowance |
| custom 3 | Token | the source account holds another token | use a USDC account of the right mint |
| custom 4 | Token | the signer may not spend from the source account | use its own account or get an allowance |
| custom 17 | Token | the source, the receiver or `U` is frozen | see section 11 |
| `InvalidAccountData` | Token | the USDC source does not exist | create it and put USDC in, or use another source |
| `PrivilegeEscalation`, `ReadonlyDataModified` or `ReadonlyLamportChange` | network | a `w` mark is missing. In a CPI also: the seeds are not those of your PDA, or a program is marked `w` | compare with the lists in section 4, and check the seeds |
| `MissingAccount` | network | the System or Token program is not in its place in the list. In a CPI also: the loan program is not in the account list of your own instruction | add it |
| `InvalidArgument` | System | the paying account holds data | pay from a System-owned account without data |
| `InsufficientFundsForRent` | network | `L`, a payer or a receiver would keep too little SOL | add the missing SOL in the same transaction. To the wallet that pays the network fee, send it before (section 7) |
| `ExternalAccountLamportSpend` | network | SOL to an executable account by CPI, or a payer that is not System-owned | send the call directly, or use another payer |
| `UnbalancedInstruction` | network | your program moved SOL directly and then called repay in the same instruction | move the SOL in an instruction before |
| `CallDepth` | network | more than three programs above the loan program | use fewer levels |

If you write a program, choose its own error codes outside 101 to 109 and outside the small numbers of the
System and Token programs. Programs made with Anchor, Squads among them, use 100 to 103 for some errors of their
own. So never tell a loan error by its number alone: the log names the program that failed.

## 11. What can go wrong outside the program

The program cannot prevent these things. Your app should warn about them.

**USDC freeze.** The issuer of USDC can freeze any USDC account.

| Frozen | Effect |
|---|---|
| the receiver's USDC account | that payout waits until it is unfrozen. The other side is not affected |
| the borrower's USDC account, or the treasury's, when USDC is borrowed | the offer cannot be accepted |
| `U`, USDC is the collateral | the loan can be accepted, repaid and claimed, as long as no USDC has to move. The USDC stays stuck |
| `U`, USDC is borrowed | no offer can be accepted. A running loan **cannot be repaid**. At the deadline the lender can still claim the SOL collateral |

USDC inside a frozen `U` cannot be paid out until it is unfrozen, also after a cancel. The refund waits
with it. The SOL side is not affected.

Anyone can send USDC to `U`. So somebody could try to provoke a freeze with tainted funds. Check `U` before
an accept. In a classic token account, the byte at offset 108 is 2 when the account is frozen.

**An outage of the Token program.** While it does not work, no USDC can move. This has the same effect as a
frozen `U`: a USDC loan cannot be repaid, and the lender can claim at the deadline. SOL payouts, cancel and
claim still work. The USDC comes out when the Token program works again.

**A USDC account that was given away.** The owner of a token account can hand it to another owner. Its
address stays the same. The program then refuses to pay USDC to it. The payout waits, possibly for ever,
until the account belongs to the receiver again. The refund of the maker waits too. The other side's
funds do not. If no USDC is inside, nothing waits: send the USDC payout without creating the account, then
the refund. Check this before create and accept.

**Coins sent by mistake.**

| Sent | Where it ends |
|---|---|
| SOL to `L` | the maker, with the refund. After a rent rise a part or all of it stays in `L` |
| USDC to `U` | the receiver of the USDC payout, also if that person is owed none |
| any other token to `L` | stuck for ever |
| USDC to any other account that belongs to `L` or `U` | stuck for ever. Never show `L` or `U` as an address to pay to |

None of these is a repayment.

**Rent rises.** If the network raises the minimum balance of accounts, the accept of a lender's SOL offer and a
SOL payout may need a little extra SOL in `L`. By today's network rules repay, claim and cancel never do. The
same can happen at a receiver: a tiny SOL amount to an empty wallet is refused. Anyone can add the missing SOL,
but it must be in the same transaction. Put the USDC payout before the SOL payout, in one transaction. The SOL
that `L` was missing stays in `L`.

**The deposit of the permanent receipt.** `L` is never closed. The part of the deposit that keeps 129
bytes alive never comes back, also for a cancelled offer. The rest, with the deposit of `U`, comes back
with the refund. After a rent rise the part that stays is larger, and the refund can be 0.

**A maker's refund can wait.** The refund needs both payouts. If a party has a broken USDC account, its own
payout and the maker's refund wait. A stranger can cause the same wait by sending one unit of USDC to `U` when
its receiver has no USDC account. Then somebody must pay for that account first. The refund also waits when an
empty wallet is owed a tiny SOL amount, until somebody sends that wallet the missing SOL in the same transaction
as the payout. What the other side is owed does not wait.

**Old offers after a price move.** Offers do not expire. A stranger will take an old offer when it has
become good for the taker. Remind makers to cancel. The same is true for approved proposals.

**Network stops and crowding.** The deadline follows the network's clock. After a stop, little time may
be left. Others can also crowd a loan account with transactions. Repay well before the deadline.

**A treasury that cannot receive.** If the treasury's USDC account does not work, no offer in which USDC is
borrowed can be accepted. If its wallet is empty, very small SOL loans are refused until somebody sends it the
minimum of an empty wallet. The owner of the treasury could cause both on purpose, and end them again. Running
loans are not affected, and open offers can still be cancelled.

**Terms that do not show everything.** Two parties who work together can write a small `P` and settle the
rest elsewhere. A receipt proves only what happened inside this program.

## 12. Checklist

**Every app**

- [ ] The program, treasury and mint addresses are constants for the right network.
- [ ] The owner, the 129 bytes and the phase 1 to 5 are checked before anything is read.
- [ ] "Am I the borrower or the lender?" is asked only in phases 2, 3 and 4.
- [ ] No decision uses the balance of `L`, or the balance or existence of `U`.
- [ ] Overdue and defaulted are shown as two different things.
- [ ] The user sees all terms, and the call carries the values the user saw.
- [ ] Amounts are shown in the right decimals, with the fee and the deposits.
- [ ] Every transaction is simulated, with room for compute.
- [ ] Actions outside the chain wait until the transaction is finalized.

**Offer and accept**

- [ ] Every offer has a new id. A retry uses the same id until its fate is clear.
- [ ] `U` is created in the same transaction as the offer.
- [ ] The user's own USDC account is missing, or belongs to the user and is not frozen.
- [ ] `U` is not frozen before an accept.
- [ ] The borrower's USDC account exists or is created in the accept transaction.
- [ ] The taker sees the present price, and the maker is told when the offer is accepted.
- [ ] No second accept is sent while the first can still land. After a 105 the app checks whether its own
      landed.

**Repay, claim and cancel**

- [ ] Each one can be sent alone. If a comfort payout fails, the action is sent alone at once, a repay after
      the checks were made again.
- [ ] The other side's payout is never in the same transaction. A cancel has no payout, unless a new offer
      needs it.
- [ ] Repayments are sent well before the deadline, claims soon after it.
- [ ] Before a SOL repayment, `U` and the borrower's USDC account are not frozen and that account was not given
      away, or the payer was warned.
- [ ] Before a claim or a cancel, the loan was read from two independent servers. These two calls carry no terms,
      so the program cannot notice that your screen showed a false loan.
- [ ] No screen tells the user to repay with a plain transfer.

**Payouts**

- [ ] The USDC receiver's account exists or is created first.
- [ ] The order is USDC, SOL, refund. If that fails, each is sent alone, the USDC payout also without creating
      the account.
- [ ] The USDC payout is also made when no USDC is owed, so that the refund can follow.

**Programs**

- [ ] The party is a System-owned PDA without data. When it pays SOL, it keeps the minimum of an empty wallet on
      top, or it was empty and is filled in the same transaction.
- [ ] The deposit for `L` is paid by the right person.
- [ ] For a repay without a signing user, the address of `L` and the terms come from your own storage.
- [ ] The USDC source is checked in every action that the PDA signs. Not everybody can start a repayment.
- [ ] `P` is booked once, in phase 2, 3 or 4. The end is booked once per coin, after its payout.
- [ ] Nothing is booked from a change of balance. The refund counts as extra funds.
- [ ] Your program refuses its own offers if it keeps a list of loans.
- [ ] No function depends on a payout by CPI, or on the end of an overdue loan.
- [ ] At most three programs stand above the loan program.

**Multisigs**

- [ ] The party is the vault, not the multisig account.
- [ ] Repay, claim and cancel are proposed alone. Create and accept have an end time inside.
- [ ] The repayment is approved early enough for the time lock.
- [ ] Unwanted or refused proposals for create or accept are cancelled.
