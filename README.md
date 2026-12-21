# Solana DeFi Primitives

An open-source collection of small Solana programs for financial agreements with
explicit rules and narrowly scoped authority. Each primitive has its own
specification, implementation, proofs and tests. The project uses Lean 4 and
lean-svm to connect program behavior with machine-checked proofs, supported by
runtime tests against compiled sBPF programs.

Experimental software. Not approved for production use.

## Primitives

| Primitive | Purpose |
| --- | --- |
| [Vault V1](vault-v1/README.md) | SOL custody with three fixed authorization keys and one fixed Squads recipient |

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
its exact behavior, and [verification guide](vault-v1/VERIFICATION.md) describes the checks and
their scope.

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

## Roadmap

See the [roadmap](ROADMAP.md) for planned improvements and known limitations.

## Contributing

Start with the relevant specification and verification guide. Keep behavior,
proof claims, runtime assumptions and deployment facts distinct. Update the
specification for behavior changes and include focused proofs and runtime
regressions with fixes.

## License

Project code and documentation use the [MIT license](LICENSE). Third-party
material retains its own terms; see [third-party notices](THIRD_PARTY_NOTICES.md).
