# Solo Loan

A small Solana program for a loan between two people: USDC with SOL as collateral, or SOL with USDC as collateral.

**Devnet only. Use test assets.** The program is not on mainnet yet. It has had no independent outside audit, and
on devnet it can still be changed. You use it at your own risk.

New here? The [front page](../README.md) explains a loan with an example and shows, step by step, how to check the
program yourself.

## How a loan works

1. **Offer.** A borrower or a lender sets the amounts and the duration. The maker's side is locked at once: the
   collateral of a borrower, or the loan amount and the fee of a lender.
2. **Accept.** The first person to accept gets the offer. The borrower receives the loan amount and the time
   starts. The lender pays a fee of 1% of the loan amount on top, rounded up, to one fixed address,
   the treasury.
3. **Repay.** Anyone can repay, once and in full. This also works after the deadline, until the lender claims.
4. **Claim.** From the deadline on, the lender can claim the collateral of an unpaid loan.
5. **Pay out.** Repay, claim and cancel only decide who gets what. Separate payouts then send each coin. Anyone
   can send them, but only to the fixed receivers. A last step returns about half of the maker's storage deposit.

An offer has no expiry date and cannot be reserved for one person. It stays open until somebody accepts it or the
maker cancels it. The loan account is never closed: it stays on the network as a permanent receipt.

The program has no price oracle, no liquidation, no partial repayment and no extension. The known risks are listed
in the [design](DESIGN-V2.md#accepted-risks). Never send SOL or USDC directly to a loan address: that does not
repay a loan.

Other programs and multisigs can borrow and lend too. See the [developer guide](docs/INTEGRATION.md).

## What is in this folder

| Path | What |
| --- | --- |
| [DESIGN-V2.md](DESIGN-V2.md) | The rules, account lists, state layout, error codes and accepted risks |
| [program](program) | The program: `lib.rs` (link to Solana), `actions.rs` (the actions), `logic.rs` (checks and layout) |
| [docs/INTEGRATION.md](docs/INTEGRATION.md) | The guide for apps and other programs |
| [VERIFICATION.md](VERIFICATION.md) | What was proved and tested, what was not, and how to repeat it |
| [proof](proof) | The Lean proofs about the rules (`spec`) and about the Rust source (`code`) |
| [tests](tests) | The tests of the compiled program |
| [design-model](design-model) | A small model in Python that tries every order of calls |
| [scripts](scripts), [fixtures](fixtures) | Fetch the Token programs that the tests load, and the recorded data of the Squads program |
| [deployments/DEVNET.md](deployments/DEVNET.md) | The program on devnet |

The [web app](../web-app/README.md) uses this program on devnet.

## The previous version

Until December 2026 this folder held another loan program with other rules. Its source is in the
[history of this repository](https://github.com/gatherdotfan/solana-defi-primitives/tree/399b000/solo-loan). The web
app no longer opens its loans.
