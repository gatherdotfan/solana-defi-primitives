# Solana DeFi Primitives

An open-source collection of small Solana programs for financial agreements with
explicit rules and narrowly scoped authority. Each primitive has its own
specification, implementation, proofs and tests. The project uses Lean 4 and
lean-svm to connect program behavior with machine-checked proofs, supported by
runtime tests against compiled sBPF programs.

**Under development.** Vault V1 is the first implementation. Complete proof
composition and release review are still in progress; there is no production
Vault deployment. See the [verification record](vault-v1/VERIFICATION.md) for
current evidence and remaining obligations.

## Primitives

| Primitive | Purpose | Status |
| --- | --- | --- |
| [Vault V1](vault-v1/README.md) | SOL custody with three fixed authorization keys and one fixed Squads recipient | Implemented; proof closure and review in progress |
| Loan, Exchange, TimeLock, Distribution, Subscription, Forward and Options | Further financial agreement primitives, including selected V2 variants | Specified in the local whitepaper; not implemented here |

## Vault V1 overview

Vault V1 separates permission to withdraw from permission to spend. All three
original keys approve creation. Afterward, any one of them can withdraw an exact
amount of SOL, but only to the permanently fixed Squads custody address. Squads
then governs spending from that address under its own policy.

Anyone can deposit native SOL. Each deployment permits one canonical Vault per
recipient. The original keys and recipient never rotate; the Vault has no
administrator, fee, close instruction or recovery authority. A full withdrawal
leaves the account's required storage reserve.

```text
Any depositor → Vault → Fixed Squads custody address → Squads-governed spending
                       ↑
           Withdrawal authorized by any one original key
```

Read the **[Vault V1 technical overview and setup guide](vault-v1/README.md)** for
implementation details and commands. The [specification](vault-v1/SPEC.md) defines
its exact behavior, and [verification status](vault-v1/VERIFICATION.md) separates
proved properties from remaining runtime and dependency assumptions.

The rollout order is local validator, then devnet testing and fixes, then final
immutability. Local tests retain upgrade authority.

## Design principles

- Keep code, permissions and dependencies small; avoid discretionary overrides.
- Enforce explicit quantities and objective conditions; participants choose terms.
- Introduce new versions through separate deployments and voluntary adoption.
- Isolate committed capital and settle required state changes atomically.
- Define how each agreement treats unsolicited assets and surplus.
- Permit participation through objective technical eligibility rules.
- Make trust boundaries explicit and combine proofs, tests and independent review.
- Compose functionality without granting unrestricted authority over other capital.
- Preserve agreement guarantees when financial rights are transferable.

The locally maintained `docs/DeFi_Infrastructure_Whitepaper.pdf` is the design
source of truth and is excluded from Git. Any design change must update it.
Published implementation details live in each primitive's specification.

## Repository guide

- [`vault-v1/`](vault-v1/README.md): contract source, proofs, runtime tests, toolchain
  pins, verification commands and review records for the first primitive.
- `docs/`: local whitepaper and supporting design material, excluded from Git.
- `reviews/`: local audit reports and evidence, excluded from Git.

Each future implementation will have its own top-level directory. External SDK
checkouts, downloaded tools and build outputs stay outside version control.

## Contributing

Start with the relevant specification and verification record. Keep behavior,
proof claims, runtime assumptions and deployment facts distinct. Update the
whitepaper for design changes and include focused proofs and runtime regressions
with fixes. Independent reports belong under local `reviews/` and should identify
the reviewed revision, artifact hashes, executed checks and unresolved findings.

## License

Project code and documentation use the [MIT license](LICENSE). Third-party
material retains its own terms; see [third-party notices](THIRD_PARTY_NOTICES.md).
