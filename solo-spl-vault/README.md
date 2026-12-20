# Solo SPL Vault

Minimal immutable classic SPL Token custody with a fixed recipient token account,
a fixed recipient token owner, a primary withdrawal authority and optional backup. Pinocchio `no_std`, no allocator,
two instructions. Token-2022 and wrapped SOL are excluded.

- [Specification and client setup](SPEC.md)
- [Verification and proof boundaries](VERIFICATION.md)
- Run `scripts/verify.sh` to build both ELFs, run all tests/Clippy, and audit Lean.

Source is self-contained; no dependency on `solo-vault/` or `vault-v1/`.
Deployment and upgrade-authority revocation are separate operational steps.

State version 2 rejects withdrawals if the recipient token owner changes.
See [version compatibility](SPEC.md#version-compatibility) before any deployment.
