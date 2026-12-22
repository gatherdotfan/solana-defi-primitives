# Solana DeFi Primitives

Small Solana programs with explicit custody and settlement rules, accompanied by
specifications, scoped Lean proofs and runtime tests. Experimental software;
not approved for production use. Model proofs do not establish full Rust or
compiled-program correctness.

## Programs and application

| Directory | Purpose |
| --- | --- |
| [solo-vault](solo-vault/README.md) | SOL custody with fixed withdrawal authorities and recipient |
| [solo-spl-vault](solo-spl-vault/README.md) | SPL-token custody primitive |
| [solo-loan](solo-loan/SPEC.md) | Fixed-term collateralized loans using supported SOL/USDC assets |
| [web-app](web-app/README.md) | Vault and Loan web application, chain index and program verification page |

The web application is devnet-only. Its Verify page compares deployed executable
bytes with pinned release evidence and, in an explicit evidence build, freshly
rebuilt source. A match establishes code identity, not safety. Upgrade authority
status is checked separately.

## Retired research

The earlier `vault-v1` implementation is retired and removed from the active tree.
Its complete source, proofs, tooling and third-party notices remain available at
[the archive revision](https://github.com/gatherdotfan/solana-defi-primitives/tree/59b8eb88f36d5ae8d9fa840820942b54ca97ef48/vault-v1).
This retirement does not modify the active Solo Vault, Solo SPL Vault or Solo Loan
contracts, deployed programs or authorities.

## Development

Start with each program's specification and verification guide. Keep source,
model proofs, runtime tests and deployment evidence distinct. The web development
and release instructions are in [web-app/README.md](web-app/README.md).

See the [roadmap](ROADMAP.md) for known limitations and planned improvements.
Design contracts for eventual permanent immutability; deployment and authority
changes require separate authorization.

## License

Project code and documentation use the [MIT license](LICENSE). Third-party
material retains its own terms; see [third-party notices](THIRD_PARTY_NOTICES.md).
