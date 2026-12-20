# Verification and trust boundaries

## Scope

The Lean specification proves properties of an explicit transition relation.
It is not a proof of Rust, LLVM, the sBPF binary, the Solana runtime, PDA
cryptography, or deployed behavior. Compiled-binary tests provide empirical
coverage, not exhaustive input coverage. No live deployment was performed.

## Reproduction

Prerequisites: Rust/Cargo (host verification used rustc 1.100.0), Solana
cargo-build-sbf 4.1.0 / platform-tools v1.54 (sBPF rustc 1.89.0), and Lean
4.36.0 with Lake. All three Cargo.lock files (program, host tests, and CPI caller) and
lake-manifest.json are included.
The program's only direct production dependency is Pinocchio 0.12.0, with
allocation disabled. System CPI instructions are encoded locally. Pinocchio
itself depends on small Solana interface crates; this is not a zero-transitive-
dependency claim. LiteSVM and proptest are host-only dependencies.

From `solo-vault/`:

```sh
scripts/verify.sh
```

If Homebrew Cargo shadows rustup's proxy (as on the development machine), use:

```sh
export PATH="/opt/homebrew/opt/rustup/bin:$PATH"
```

`LAKE` may select an absolute Lake executable. For this worktree the isolated
Lean distribution is available under ignored build artifacts:

```sh
LAKE="$PWD/artifacts/toolchain/lean-4.36.0-darwin_aarch64/bin/lake" scripts/verify.sh
```

On other machines install the version in `spec-lean/lean-toolchain`. No shared
Vault V1 toolchain is changed. The script builds both the production and test-caller ELFs, runs all host/runtime
and fuzz tests, builds Lean, prints theorem axioms, and hashes the ELF. Tests
fail if the binary is absent; they never silently replace it with a native
processor. `SOLO_VAULT_SO` can select an explicit binary for separate testing.
The verification script overrides it to ensure the freshly built binary is tested.

Manual commands:

```sh
NO_DNA=1 cargo build-sbf --manifest-path program/Cargo.toml -- --locked
NO_DNA=1 cargo build-sbf --manifest-path tests/cpi-caller/Cargo.toml -- --locked
cargo test --locked --manifest-path tests/Cargo.toml
(cd spec-lean && lake build)
(cd spec-lean && lake env lean SoloVault.lean)
cargo clippy --locked --manifest-path tests/Cargo.toml --all-targets -- -D warnings
```

## Formal guarantees

`spec-lean/SoloVault.lean` uses Lean's standard library only. The six required
proofs are `immutable`, `destination_confinement`, `authorization`,
`reserve_preservation`, `conservation`, and `no_reinitialization`.
Additional proofs cover positive transfers, unchanged non-recipient credits,
and configuration immutability over arbitrary finite traces.

There are no `sorry`s or custom axioms. The printed dependency sets contain only
Lean's standard foundational axioms `propext`, `Classical.choice`, and
`Quot.sound` (some theorems use none). The kernel and these foundations remain
trusted. Axioms are printed for every exported theorem for review.

The model explicitly requires primary signature and optional matching backup
signature at creation, distinct configured keys, creation-only recipient
properties, canonical PDA predicate, positive sufficient prefunding, enabled
withdrawal signer, exact recipient, positive amount, reserve, and u64 bounds.
There is no recipient-signature precondition. Recipient properties are absent
from `WithdrawAllowed`, deliberately.

Abstraction boundaries:

- Keys and IDs are bounded numbers; balances use natural numbers with explicit
  successful-operation u64 guards. PDA derivation, account decoding, ownership,
  distinctness, runtime signatures and CPI outcomes are predicates supplied by
  the execution context, not proved algorithms.
- The state models the vault and recipient balances. `withdrawalLedger` embeds
  the modeled debit and credit in an external ledger; `destination_confinement`
  proves no other key can increase. `credit` also proves other keys unchanged. This is
  not a full Solana global-account or transaction-fee model.
- Successful create/withdraw steps model final atomic effects; `reject` is an
  unchanged-state step. Exact decoder bytes, error codes, error precedence,
  rollback internals and the two System CPIs are validated by tests rather than
  proved in Lean. There is no Rust-to-Lean refinement theorem.
- External deposits increase vault balance; they are not claimed to conserve
  the two-account sum. Runtime fuzzing includes the depositor in conservation.
- The reserve theorem holds for each successful withdrawal's current reserve.
  It does not assert that external future rent changes preserve exemption.

## Empirical coverage

The standard gate runs 33 named tests: 14 runtime groups, five audit regression
tests, six nested-CPI tests, six unit/property tests, and two stateful fuzz tests. Groups include multiple negative cases.

Unit/property coverage: exact lengths and opcodes, arbitrary byte decoder
robustness, state offsets and canonical encodings, u64 arithmetic boundaries,
PDA seeds and LE IDs, and conservation for successful random arithmetic.

LiteSVM 0.18.4 loads the compiled sBPF `.so`. Coverage includes:

- Single and dual authority creation, primary/backup withdrawal, disabled backup
  rejection, multiple IDs, exact reserve and excess prefunding, third-party
  deposits, partial/full withdrawals and immutable serialized state.
- Wrong/missing signers, duplicates including self-transfer, wrong destination,
  writable privileges, wrong program, malformed inputs/trailing bytes, wrong
  PDA/stored bump, reinitialization, insufficient funds, reserve and overflow.
- Invalid recipient ownership/data/executable status at creation; successful
  withdrawal after recipient owner and data changes.
- System Allocate+Assign against a prefunded address, atomic prefund+create,
  failed creation rolling back funding, and a later instruction failure rolling
  back successful Allocate+Assign and initialization. Preallocated and foreign-
  owned addresses are rejected before CPI.

Artificial corrupted-state/overflow fixtures use LiteSVM `set_account`; they
exercise defensive checks but do not establish that such states are reachable
through valid transactions. Host fixtures use generated disposable test keys.
Transaction signature verification remains enabled; missing signer cases clear
instruction signer privileges rather than bypassing runtime signatures.

Stateful fuzzing executes deposits, valid/invalid creation, reinitialization,
primary/backup/stranger withdrawals, wrong destinations and malformed payloads.
Every step checks expected success, exact successful deposit/withdrawal balance
deltas and unchanged creation balances, conservation including the depositor,
unchanged authority accounts, failure rollback, reserve, and immutable bytes.
The separate payer absorbs fees. Default deterministic coverage is 32 cases ×
100 operations, plus 16 proptest-generated sequence seeds × 100 operations.
Proptest shrinks seeds, not individual operations. It records failing seeds;
the deterministic campaign prints case/step to support replay.

```sh
SOLO_FUZZ_SEED=20261220 SOLO_FUZZ_CASES=32 \
  cargo test --locked --manifest-path tests/Cargo.toml --test sequences randomized_sequences
```

This is bounded sequence fuzzing; it is not coverage-guided fuzzing or exhaustive
state exploration. Instruction arithmetic uses extreme values as well as small
values; fuzzing is complemented by deterministic reserve and overflow cases.

## Recorded verification

The complete local gate passed on 2026-12-20. Default sequence campaigns exercised
4,800 operations across 48 cases. All 33 named tests passed; the Lean build and
all nine printed theorem axiom checks passed.

ELF SHA-256:
`b886c7194c18356a5c44306acb768251c96686edcd60d288d5089edb3cb5a0e1`.

Local logs are in ignored `artifacts/verification.log` and `artifacts/axioms.txt`.
The hash identifies this build, not a reproducible-build or deployed identity
certificate. Re-run the gate after changes.

## Runtime, deployment and client assumptions

Trust Rust/LLVM and sBPF compilation, Pinocchio account views, Solana signature
and PDA/CPI semantics, validated account metadata, Rent sysvar, atomic rollback,
and runtime enforcement that programs cannot debit foreign-owned accounts.
No claim is made of mainnet equivalence from LiteSVM alone.

Deploy under a chosen program ID, independently verify the deployed binary and
its hash/configuration, then permanently revoke upgrade authority before calling
the deployment immutable. Test ID `[77;32]` is a fixture, not a deployment ID.
Do not treat generated local build key material as a production identity.

Recipient address correctness and ability to spend from it are off-chain
responsibilities. The intended client confirms the address and guides a small
end-to-end test before material funding. There is no UI in this primitive and no
on-chain enforcement of that workflow. Inspect stored configuration before
funding an existing PDA. Loss of all authorities or recipient access has no
contract recovery path. Optional backup protects only against authority loss;
it cannot repair a mistaken recipient.

## Audit round 1 remediation

Both low-severity findings are addressed. The client requirements in SPEC.md
now explain first-credit rent requirements for an unfunded recipient, querying
live rent/account state, funding both reserves, and simulating the transaction.
The existing `fresh_recipient_requires_rent_sized_first_credit` regression covers
both the rejected tiny withdrawal and successful sufficiently funded withdrawal.
No UI or new contract restriction was introduced.

Sequence fuzzing now checks exact vault/recipient/depositor balances for every
successful action, alongside conservation and rollback. The audit-only half-
transfer mutant is expected to **fail** the strengthened sequence tests.
See [audit remediation evidence](audit/REMEDIATION-1.md) for the recorded rerun.

## Nested-CPI verification and LTO limitation

`tests/cpi-caller/` is a minimal, **test-only permissionless forwarding program**.
It is not a production authority policy and must not be used to protect funds.
The verification script builds it from source and loads both caller and callee
ELFs into LiteSVM with signature verification enabled. `SOLO_VAULT_CPI_SO` may
select a caller artifact for manual testing; the full gate overrides it to the
freshly built caller, just as it does for the vault binary.

Six tests in `tests/tests/nested_cpi.rs` verify primary-PDA creation/withdrawal,
backup-PDA creation with a regular primary, two PDA authorities with both
required at creation and either at withdrawal, unsigned rejection, runtime
signer/writable privilege-escalation rejection, and rejection of a different
program's correctly signed PDA and a disabled backup. They check exact amounts,
immutable bytes and rollback. Log assertions establish vault invocation at depth
2 and both System CPIs at depth 3. Unsigned mode uses an empty signer-seed list,
equivalent to ordinary `invoke`; signer flags are not forged in host fixtures.

Production `program/Cargo.toml` deliberately emits both `cdylib` (deployment)
and `rlib` (host test imports). `cargo-build-sbf` warns that this combination
precludes LTO despite `lto = true`. The current artifact therefore makes **no
claim of effective LTO**, optimized binary size, or minimum compute cost. The
warning is accepted to retain the single program crate and shared host helpers;
no security/correctness guarantee depends on LTO. The caller fixture emits only
`cdylib`. Changing production crate structure or optimization settings would
require rebuilding and re-verifying the artifact.

This closes external finding SV-E01 and documents SV-E04. SV-E02 (failure
specifically between Allocate and Assign) remains a documented runtime-atomicity
boundary; nested happy-path execution does not constitute that injection test.
SV-E03 remains the documented Lean model abstraction, with no refinement claim.
See [external audit follow-up](audit/EXTERNAL-FOLLOWUP-1.md).
