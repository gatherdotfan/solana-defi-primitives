# Verifying Solo Vault

## Build and test

From `solo-vault/`:

```sh
LAKE=/path/to/lean/bin/lake scripts/verify.sh
```

Install Rust/Cargo, Solana cargo-build-sbf/platform-tools and the Lean version in
`spec-lean/lean-toolchain`. Use the Rustup Cargo proxy if another Cargo installation
shadows it. Lockfiles are committed. The program uses Pinocchio; LiteSVM and
proptest are test-only dependencies.

The script builds the program and test-only CPI caller, runs host/compiled-runtime
and sequence tests, builds Lean, checks nine theorem dependency reports, and prints
both ELF hashes. It rejects custom axioms and proof placeholders; only `propext`,
`Classical.choice` and `Quot.sound` are allowed. The tests execute the compiled
program, not a native replacement. For an additional lint check:

```sh
cargo clippy --locked --manifest-path tests/Cargo.toml --all-targets -- -D warnings
```

Tests cover exact creation/withdrawal amounts, primary and backup authority,
recipient confinement, reserve preservation, deposits, immutable state, arithmetic,
invalid accounts/instructions and atomic rollback. Nested CPI tests cover PDA
signers and rejected privilege changes. Sequence tests compare every watched
balance and state after each action. `SOLO_FUZZ_SEED` and `SOLO_FUZZ_CASES` select
a reproducible bounded campaign; this is not exhaustive state exploration.

## Local validator

```sh
scripts/local-validator.sh
```

This separate gate requires `solana-test-validator`, `solana-keygen`, curl and
Python 3. It builds the ELF and lifecycle runner and uses a private loopback ledger
and CLI configuration. Default RPC port is 18899; `SOLO_VALIDATOR_PORT` chooses
another unused port range. The launcher checks ports rather than terminating
other services, and stops only its own validator.

The program is loaded as a loader-v2 genesis account. The runner compares its
RPC-loaded ELF bytes with the local build, then simulates, submits and checks
lifecycle transactions, including expected rejections. It checks exact errors,
fees, watched-account rollback, rent and immutable state. It does not submit to
devnet, testnet or mainnet. Disposable keys and output remain under ignored
`artifacts/`; preserve needed failure diagnostics privately and remove test data
once no longer needed.

This gate tests ordinary authorities; nested PDA coverage is in the LiteSVM suite.
It does not inject every intermediate System CPI failure or establish loader-v3
upgrade behavior. Re-run the gate for each candidate instead of relying on old logs.

## Proof and deployment limits

`refinement/Proof.lean` proves the extracted Rust `balances()` helper for every
combination of four `u64` inputs. It proves exact typed error precedence, exact
successful balances, positivity, reserve preservation and conservation, plus
absence of panic or divergence in the translated semantics. Follow
[the arithmetic proof instructions](refinement/README.md) to regenerate the
translation, check the proofs and run semantic mutation controls. This uses the
pinned Rust/Charon/Aeneas pipeline and does not prove its compiler correctness,
`ProgramError` conversion, callers or account writes.

`spec-lean/SoloVault.lean` proves properties of an explicit transition model.
Parsing, signatures, PDA derivation, account ownership, rent, CPI behavior and
atomic runtime effects are assumptions or abstractions. There is no full proof of
Rust, LLVM, sBPF, Solana runtime behavior or the deployed program. Compiled tests
are finite evidence. Test IDs and generated keys are not deployment identities.

The program crate emits both `cdylib` and `rlib`; build-sbf warns that this disables
LTO. No minimum binary-size or compute-cost claim is made. The test-only forwarding
caller is not a production authority policy and must not protect funds.

Check deployed byte identity and current upgrade authority independently using
[Verify](../web-app/LOAN-EVIDENCE.md). An upgradeable deployment is not immutable.
Recipient correctness and the ability to spend from that recipient remain user
responsibilities. Inspect stored authorities and recipient before funding; loss
of all authorities or recipient access has no contract recovery path. A fresh
recipient may require a rent-sized first credit. See [SPEC.md](SPEC.md).
