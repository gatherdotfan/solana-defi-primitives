# Solo SPL Vault

A token vault with fixed withdrawal authorities and a fixed recipient.

Choose a primary wallet, an optional backup, a recipient token account and its
owner. Either authorized wallet can withdraw supported tokens only to that
recipient account. State version 2 also checks that the recipient owner has not
changed.

## Supported assets and limits

This program supports classic SPL Token accounts. Token-2022 and wrapped SOL are
not supported. Authorities and recipient settings cannot be rotated through the
program. Token issuer freezes and unusable destination accounts can prevent
transfers.

This is experimental software, not approved for production use. Solo SPL Vault is
not currently exposed as a flow in the web app. Deployment and permanent upgrade
authority revocation are separate operational decisions.

## Technical documentation

- [Specification and version compatibility](SPEC.md)
- [Verification scope and commands](VERIFICATION.md)
- [Rust source](program/src/lib.rs)
- [Tests](tests/)
- [Lean model](spec-lean/)

Review toolchain requirements before running `scripts/verify.sh`. Tests and model
proofs do not establish full deployed-program correctness.
