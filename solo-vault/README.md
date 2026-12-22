# Solo Vault

A simple SOL vault with a fixed destination.

Choose a primary withdrawal wallet, an optional backup wallet and a recipient.
Anyone can deposit SOL. Either authorized wallet can withdraw, but funds can only
go to the recipient selected at creation. These roles cannot be changed.

## Using a vault

1. Open Vaults in the [web app](../web-app/README.md) and connect a devnet wallet.
2. Create a vault with the recipient and optional backup you want to use.
3. Deposit test SOL, or withdraw from an authorized wallet to the fixed recipient.

Both authorities sign creation when a backup is configured. The recipient does
not need to sign. A withdrawal leaves the required account rent reserve. There is
no close, recipient rotation or administrator recovery instruction.

## Status and limits

Deployed for devnet testing with upgrade authority retained. Use test assets only.
This program is experimental and not approved for production. The Verify page
shows the current deployment comparison and authority status.

## Technical documentation

- [Specification and instruction format](SPEC.md)
- [Verification scope and commands](VERIFICATION.md)
- [Rust source](program/src/lib.rs)
- [Runtime tests](tests/tests/)
- [Lean model](spec-lean/SoloVault.lean)

Review toolchain requirements before running `scripts/verify.sh`. Model proofs,
compiled runtime tests and deployed-code identity are separate kinds of evidence.
