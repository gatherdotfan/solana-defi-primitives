# Solana DeFi Primitives

Simple tools for holding assets and arranging collateral-backed loans on Solana.
Each program has fixed rules for who can move funds and where those funds go.

**Devnet only. Use test assets. This software is experimental and is not approved
for production use. Deployed upgrade authorities remain enabled.**

## Programs

| Program                                    | What it does                                                                                                                                                                                         |
| ------------------------------------------ | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| [Solo Vault](solo-vault/README.md)         | Hold SOL in a vault. A primary wallet or an optional backup can withdraw only to the recipient chosen when the vault was created.                                                                    |
| [Solo SPL Vault](solo-spl-vault/README.md) | Hold supported classic SPL tokens with fixed withdrawal authorities and a fixed recipient token account and owner.                                                                                   |
| [Solo Loan](solo-loan/README.md)           | Create or fund a collateral-backed loan using SOL and devnet USDC. The borrower repays the agreed amount to recover collateral; after the deadline, unpaid collateral can be claimed for the lender. |

## Web app

The [web app](web-app/README.md) supports Solo Vault and Solo Loan. Connect a
devnet wallet to manage vaults, browse loan offers and track your loans.

The **Verify** page provides source links, deployed-code hash comparisons,
upgrade-authority information and a copyable request for your own independent
contract review. A matching hash proves code identity, not that code is safe.

## Before using a program

Read its README and specification. Loan terms are fixed when an offer is created;
review amounts, assets, deadlines and destinations before signing. Network fees,
account rent, token freezes and unavailable destination accounts can affect use.
Formal models and tests have documented limits and do not prove the entire deployed
program correct.

## Development

Each program directory contains its specification, Rust implementation, tests and
verification guide. These guides describe supported behavior, test commands and
known limitations.

## License

[MIT](LICENSE), with [third-party notices](THIRD_PARTY_NOTICES.md) where applicable.
