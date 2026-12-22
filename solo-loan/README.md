# Solo Loan

Fixed-term, collateral-backed loans using SOL and USDC.

A borrower creates an offer specifying the amount to borrow, collateral, total
repayment, funding deadline and repayment period. Offers can be public or reserved
for a particular lender. Terms cannot be changed after creation.

## How a loan works

1. **Create an offer:** the borrower locks collateral.
2. **Fund:** the lender sends the principal to the borrower and pays a 1%
   origination fee on top, rounded up to the smallest asset unit. The repayment
   period starts when funding succeeds.
3. **Repay:** before maturity, the agreed repayment goes to the lender and the
   collateral returns to the borrower.
4. **If unpaid:** at or after maturity, a separate transaction can settle the loan
   by sending the collateral to the lender.

Unfunded offers can be cancelled before the funding deadline or expired after it.
Rent refunds and empty token-account cleanup are separate actions. A permanent
receipt remains. The web app expresses interest for the full loan term, not as an
annual rate, and shows the calculated repayment before signing.

## Supported assets and important limits

SOL and USDC are supported as either principal or collateral, including same-asset
loans. The deployed test program uses devnet USDC. There are no partial repayments,
extensions, price feeds or automatic liquidations. Settlement requires a submitted
transaction; reaching a deadline alone does not move funds.

Extra deposits do not change loan terms. Supported surplus goes to the fixed
recovery treasury, not back to its sender. Arbitrary unsupported token mints may be
unrecoverable. Issuer freezes and unavailable destination accounts can delay
settlement. Review terms and destinations carefully.

## Status and use

Use the Loans pages in the [web app](../web-app/README.md) with devnet test assets.
The deployment retains upgrade authority and is not approved for production use.
The Verify page provides the current source/executable comparison and authority
status. Squads is supported by the program; proposal creation and execution are
not available in the web app.

## Technical documentation

- [Specification and instruction format](SPEC.md)
- [Verification scope and commands](VERIFICATION.md)
- [Model correspondence and limits](CORRESPONDENCE.md)
- [Rust source](program/src/lib.rs)
- [Network configuration](profiles/devnet.json)

The existing model proofs and finite runtime tests do not establish full
Rust-to-Lean, compiler or deployed-binary correctness.
