# Verifying Solo Loan

## Run the full gate

From `solo-loan/`, with Rustup on PATH:

```sh
LOAN_PROFILE=local LAKE=/path/to/lean-4.36.0/bin/lake scripts/verify.sh
LOAN_PROFILE=devnet LAKE=/path/to/lean-4.36.0/bin/lake scripts/verify.sh
```

The gate pins Rust 1.100.0, cargo-build-sbf 4.1.0, platform-tools 1.54,
sBPF rustc 1.89.0, solana-test-validator 4.1.2 and Lean 4.36.0. It also requires
Python 3, Node/npm, curl and shasum. Cargo and npm lockfiles are checked inputs.
`profiles/devnet.json` selects the devnet mint and treasuries; default local
constants are test fixtures. Mainnet is not configured.

The script checks formatting and Clippy, builds the Loan and test-only CPI caller,
runs Rust tests against two pinned classic Token binaries, builds Lean, checks
theorem dependencies, compares compiled transitions with the Lean evaluator, and
runs isolated loopback Loan and real-Squads validator journeys. These gates do not
submit transactions to public clusters. The Squads fixture downloader performs
read-only devnet queries and rejects changed executable/configuration pins.

A full run needs a clean, committed scoped source tree. For a `git archive` export,
set `SOURCE_REVISION` to the exact full archived commit. The caller supplies that
archive attribution; source fingerprints are checked independently by the gate.

Success requires exit zero, the final `PASS <profile> verification` line, and
matching `artifacts/verified.json` and `artifacts/verified.sha256`. The record
includes revision, source digest, profile, run identity, timestamps and artifact
hashes. Prior success markers are cleared before validation. Preserve each run's
records privately before switching profiles; logs are not tracked in Git.

## What the tests cover

- Exact instruction lengths, wire offsets, fee rounding and overflow.
- Compiled sBPF execution for all SOL/USDC pairs, funding, cancellation, expiry,
  repayment, default, rent, donations, fallback delivery and rollback.
- PDA signing through a test-only nested caller and rejected privilege changes.
- Reproducible state/action sequences with exact balances and immutable fields.
- Differential comparisons between projected Rust executions and the Lean
  evaluator. These are finite checks, not a proof of Rust/model correspondence.
- A 46-transaction local lifecycle with exact expected outcomes and snapshots.
- A 103-row real-Squads local-validator transcript, including approvals, timelocks,
  custody, fees and permanent receipts. The runner checks ordered labels, unique
  signatures, expected errors, CPI presence, transaction bounds and rollback.

The verifier tests its own rejection behavior for missing theorems, malformed or
incomplete transcripts, incorrect profile/source inputs and wrong ELF architecture.
Inspect `scripts/test-verification.py` and the checked transcript manifests for the
current assertions. Do not treat a historical test count as evidence for a new build.

To rerun only the Squads journey:

```sh
LOAN_PROFILE=devnet scripts/squads-validator.sh
```

This focused command does not replace the full gate. The launchers create local
keys and ledgers, stop only their own validators, and remove disposable run data.
They do not read shared wallet files. Test fixtures and outputs are not deployed
program identities.

## Proof and runtime boundaries

The Lean files define a transition model and executable reference evaluator.
They establish properties including fixed destinations, exact modeled accounting,
fee rounding, lender stability, disjoint time windows, terminal-state behavior,
rejection and one-time claims. The gate requires the original theorem manifest
and audits all additional declaration reports. Only Lean's standard `propext`,
`Classical.choice` and `Quot.sound` axioms are allowed.

The model assumes environment feasibility and atomic accepted effects. It abstracts
account decoding, runtime ownership, rent, Token/System behavior, CPI privileges,
Squads policy, issuer freezes and transaction fees. There is **no full proof from
Rust to Lean or from source to the deployed ELF**. Tests use finite inputs; test
state injection does not establish that a state is reachable on-chain. Actual
Squads tests do not cover every policy combination or future upgrade.

The Loan build uses sBPF v3; the CPI fixture remains a separately pinned local
execution artifact. The program's `cdylib` plus `rlib` configuration produces a
build-tool warning that LTO is disabled. Executable identity, deployment eligibility
and current upgrade authority must be checked separately. See the
[devnet deployment record](deployments/DEVNET.md) and [program specification](SPEC.md).
