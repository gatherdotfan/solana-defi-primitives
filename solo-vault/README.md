# Solo Vault

Minimal native-SOL custody using Pinocchio Rust, with one fixed withdrawal key,
an optional fixed backup, and one fixed destination. Experimental; not deployed to a public network.

- [Specification and ABI](SPEC.md)
- [Verification scope and reproduction](VERIFICATION.md)
- [Program](program/src/lib.rs)
- [Runtime and fuzz tests](tests/tests/)
- [Lean model and proofs](spec-lean/SoloVault.lean)

Both authorities sign creation when backup is enabled. Either can subsequently
withdraw, only to the same fixed recipient. No rotation, recovery or close.
Each recipient can have multiple vaults identified by a u64 ID.

Build and verify from this directory using `scripts/verify.sh`. See the
verification guide for toolchain setup. No files or dependencies from Vault V1
are used. No deployment, network transactions, or production keys are required.

To run the signed lifecycle against a disposable local Agave validator, use
`scripts/local-validator.sh`. It only connects to loopback, stops its validator
on exit, and keeps ledgers, disposable keys and logs in ignored `artifacts/`.
See [local-validator verification](VERIFICATION.md#real-validator-lifecycle).
