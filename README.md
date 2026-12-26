# DeFi Primitives

Small, open source programs for finance on Solana. Each one does one thing, and anyone
can check on GitHub what it does and which code runs on the network.

The first is **Solo Loan**: peer-to-peer loans between two people, secured by collateral.
Borrow or lend USDC with SOL as collateral, or SOL with USDC as collateral. It is minimal
by design, its logic has mathematical proofs, and it can be rebuilt and compared with the
program on devnet. More primitives will be added when they are finished.

**Devnet only. Use test assets. This software is experimental and is not approved
for production use. It has had no independent outside audit: check it yourself
before you use it. The program on devnet can still be changed.**

## What is here

| Folder                           | What it is                                                                |
| -------------------------------- | ------------------------------------------------------------------------- |
| [solo-loan](solo-loan/README.md) | The Solana program in Rust, with its design, proofs, tests and guide      |
| [web-app](web-app/README.md)     | The website for the loans: a TypeScript client and a small Node.js server |

## How a loan works

A borrower or a lender makes an offer with fixed terms and locks its side at once.
The first person to accept gets the offer, and the time to repay starts. A full
repayment returns the collateral to the borrower. From the deadline on, the lender
can claim the collateral of an unpaid loan. There is no price oracle, no liquidation
and no partial repayment.

The [program page](solo-loan/README.md) explains each step. The
[design](solo-loan/DESIGN-V2.md) has the exact rules and the
[accepted risks](solo-loan/DESIGN-V2.md#accepted-risks).

## Before you use it

- Terms cannot change after an offer is made. Check amounts, coins, duration and
  receivers before you sign.
- Repay, claim and cancel only decide who gets what. Withdrawing the funds
  is a separate step.
- Never send SOL or USDC directly to a loan address. That does not repay a loan.
- Network fees, account deposits and frozen USDC accounts can affect a loan.
- The proofs and tests have limits. They do not prove that the whole deployed program
  is correct. See [what was proved and tested](solo-loan/VERIFICATION.md).

The **Verify** page of the web app compares the program on devnet with the recorded
hash. An equal hash shows that the files are the same, not that the code is safe.

## Where to start

| You want to                              | Read                                             |
| ---------------------------------------- | ------------------------------------------------ |
| Run the website on your computer         | [web-app/README.md](web-app/README.md)           |
| Use loans from your own app or program   | [Developer guide](solo-loan/docs/INTEGRATION.md) |
| Repeat the proofs and tests              | [VERIFICATION.md](solo-loan/VERIFICATION.md)     |
| Find the program on devnet               | [DEVNET.md](solo-loan/deployments/DEVNET.md)     |
| Rebuild the program and compare the hash | [LOAN-EVIDENCE.md](web-app/LOAN-EVIDENCE.md)     |

## License

[MIT](LICENSE), with [third-party notices](THIRD_PARTY_NOTICES.md) where applicable.
