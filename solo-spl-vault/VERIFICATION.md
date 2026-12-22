# Verifying Solo SPL Vault

## Build and test

Run `scripts/verify.sh` from `solo-spl-vault/`. It requires Rust/Cargo with Clippy,
cargo-build-sbf/platform-tools, Python 3, shasum and the Lean version pinned in
`spec-lean/lean-toolchain`. `LAKE` may select an absolute Lake executable. Use the
Rustup Cargo proxy when invoking build-sbf. Lockfiles are committed inputs.

The gate builds the program and test-only CPI caller, checks formatting and Clippy,
runs the Rust suite against both hash-pinned classic SPL Token and p-token fixtures,
builds Lean and checks theorem dependencies. It prints the resulting ELF hashes.
Fixture hashes come from `scripts/token-fixtures.py`; a mismatch fails the gate.

Coverage includes layout/amount checks, primary and backup authority, fixed
recipient address and token owner, recipient-owner changes, close/recreate,
Token-2022 rejection, freeze/thaw, deposits, exact balance changes, atomic rollback,
PDA signing and malformed account validation. Sequence tests check balances,
conservation and immutable bytes after every step. `PROPTEST_RNG_SEED` selects a
reproducible generated campaign; finite campaigns are not exhaustive proofs.

For direct Cargo runs, the test fixtures require `SOLO_SPL_TOKEN_SO`,
`SOLO_SPL_ATA_SO` and `AUDIT_CLASSIC_TOKEN_SO`. Prefer the verification script,
which selects and validates these inputs automatically. The last variable is a
historical name for the current classic-token fixture, including p-token.

## Local validator

From the repository root:

```sh
solo-spl-vault/scripts/local-validator.sh
```

Additional prerequisites are `solana-test-validator`, `solana-keygen` and curl.
The default RPC is loopback port 20899; `SOLO_VALIDATOR_PORT` selects another unused
port. No remote cluster URL is accepted. A private CLI configuration, disposable
keys and a fresh ledger prevent use of the developer's default cluster or wallet.
The program is loaded as a loader-v2 genesis account, not deployed by transaction.
The launcher stops its own validator on completion or failure.

The lifecycle creates real mint/token accounts, deposits, withdraws with both
authorities, freezes/thaws custody, changes/restores the recipient owner and
checks rejected transfers and atomic rollback. The current runner requires 21
distinct confirmed/finalized signatures with the expected outcomes. Read the
runner's assertions for the current gate. Generated records stay under ignored
`artifacts/`; failed-run data can require manual cleanup after diagnosis.

## Proof limits

The current state format is 212 bytes, `SOLOSPL2`, version 2. Legacy 180-byte state
is rejected. Read [SPEC.md](SPEC.md) before considering compatibility or deployment.

`spec-lean/SoloSplVault.lean` proves properties of a transition model: authorization,
fixed configuration and destinations, conservation, positive transfers, mint and
recipient-owner confinement, bounded balances, trace properties and model encoding.
The gate checks all 19 currently required theorem reports and rejects placeholders
or custom axioms; only `propext`, `Classical.choice` and `Quot.sound` are allowed.

Runtime predicates assume correct parsing, signatures, PDA derivation, account
validation, rent and privileges. Token transfers are modeled as exact effects and
rollback as identity. External minting, burning, freezing and account lifecycle
changes are not fully modeled. A fixed token owner does not exclude delegates or
compromise of that owner. The model's encoding is not proved equivalent to Rust's
raw public-key arrays.

There is no full Rust-to-Lean, compiler, sBPF, Token or Solana runtime refinement
proof, and no guarantee of availability or token value. Local-validator execution
is additional finite evidence, not proof of public deployment or authority status.
The `cdylib`/`rlib` build warning means effective LTO is not claimed.
