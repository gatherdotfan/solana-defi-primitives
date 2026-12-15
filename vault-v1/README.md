# Vault V1

Work in progress. This is not a deployable or fully verified program yet.

See [the exact ABI](SPEC.md), [verification status and commands](VERIFICATION.md),
and [the independent review](audits/independent-review-2026-12-14.md).
The [fuzz-testing guide](FUZZING.md) documents the reproducible compiled-contract campaigns.
The [local-validator guide](local-validator/README.md) runs actual signed lifecycle
and inbound-CPI transactions on a disposable Agave validator. The
[external assumption ledger](EXTERNAL_ASSUMPTIONS.md) separates verified local
facts, the Squads deployment snapshot, and remaining proof/runtime boundaries.
The release command treats every compiler/proof gap as a failing gate.

The source of truth is the locally maintained whitepaper at
`../docs/DeFi_Infrastructure_Whitepaper.pdf`, excluded from Git. The repository's
[specification](SPEC.md) documents the implemented behavior.
Each primitive has its own directory. All Vault code, proofs, tests, build
instructions and audit records belong here. The lean-svm source stays outside
the project. Its revision and local proof extension are pinned in
[the toolchain manifest](toolchain/lean-svm.json). Follow the
[toolchain instructions](toolchain/README.md) to configure your checkout.

## Technical overview

Vault V1 exposes two instructions: creation and exact-amount withdrawal. Creation
requires all three original keys and validates a Squads V4 multisig with the same
members, threshold two, and the required permissions. Later Vault withdrawals
require any one original key and can pay only the fixed Squads custody PDA.
Squads governs subsequent spending independently of the Vault.

The Vault stores 144 bytes containing its discriminator, three original keys and
fixed recipient. The canonical PDA is unique per recipient and program deployment.
Creation uses native System Allocate and Assign calls; withdrawals transfer
lamports directly and retain `max(rent minimum, 1)` lamports. There is no close,
key rotation or recipient-change instruction. See [SPEC.md](SPEC.md) for the
instruction bytes, account order, validation rules and exact error behavior.

[Program.lean](VaultV1/Program.lean) contains the extracted program; the surrounding
Lean modules define the handlers, state and proof models. [Proofs.lean](VaultV1/Proofs.lean)
imports the integrated proof audit. Rust harnesses exercise the compiled sBPF ELF
in fixture runtimes and on a real local Agave validator.

The proof chain has distinct layers: handler properties, extracted-source
correspondence, reached machine-state obligations, compiler certification, and
transaction/runtime composition. [VERIFICATION.md](VERIFICATION.md) records which
links are established and which remain conditional; test success alone does not
complete that chain.

## Accepted behavior

- Native SOL; one canonical vault per fixed Squads custody address per deployment.
- All three distinct regular keys authorize creation; any one original key
  authorizes withdrawals. This does not become owner-wallet authorization.
- Each withdrawal specifies an exact lamport amount and pays only the fixed owner.
- Full withdrawal preserves account storage reserves. No closure or reinitialization.
- No key rotation, recipient change, external spending delegation, fees or administrator.
- Existing Squads multisigs are supported. No fresh-account or atomic-setup requirement.
- Current Squads account eligibility is checked. Historical spending limits and
  approvals are outside the Vault's guarantees; recipient-wallet policy is external.
- Production upgrade authority must be permanently revoked.

The rollout order is local validator, devnet testing and fixes, then final
immutability. Local tests retain upgrade authority and verify the loaded bytes;
no external deployment or authority revocation has been performed.

## Completion gates

Every gate remains open until its concrete evidence is recorded. In particular,
compiling a model does not establish a theorem about the emitted program.

1. Reviewed, complete instruction and account specification reflected in the whitepaper.
2. Real creation and withdrawal handlers, with malformed-input rejection.
3. Kernel proofs for validation, authorization, exact destination/balance effects,
   reserve handling, immutable state, unique identity and repeated transaction traces.
4. Constructive successful execution and rejection witnesses; no circular assumptions.
5. Axiom census and proof hygiene: no admitted goals or custom axioms.
6. Certified exact ELF, source correspondence and named remaining runtime boundaries.
7. Local runtime tests against that ELF, including actual Squads account integration.
8. Repeated read-only reviews, fixes, and regression evidence for every finding.
9. Reproducible build and release checks. No production deployment is authorized here.


## Build and verification

Prerequisites: Lean **4.36.0** with Lake, Rust/Cargo, Python 3 and Git. Rust test
dependencies are pinned in `vault-v1/tests/Cargo.lock`. The Vault program itself is
written in Lean; Rust is used for runtime tests.

The current compiler extension is local, reviewed and hash-pinned; it is not an
upstream release. Follow [the toolchain instructions](toolchain/README.md)
to obtain the exact external checkout. From this repository's root:

```sh
export LEAN_SVM_DIR="${TMPDIR:-/tmp}/lean-svm-vault"
git clone https://github.com/aeyakovenko/lean-svm.git "$LEAN_SVM_DIR"
git -C "$LEAN_SVM_DIR" checkout 45d738cfaafb16bf3f74604a7d660484d5b3a554
git -C "$LEAN_SVM_DIR" apply "$PWD/vault-v1/toolchain/lean-svm-cursor.patch"
python3 vault-v1/scripts/configure-toolchain.py "$LEAN_SVM_DIR"
cd vault-v1
cargo fetch --manifest-path tests/Cargo.toml --locked
./scripts/verify.sh source
```

Configuration updates local dependency paths while preserving the recorded revision
and hashes. Source checks use `lake build --wfail` and `RUSTFLAGS=-Dwarnings`.
The axiom audit rejects admitted goals and nonstandard axioms.

Build the exact strict-certified contract before running its tests:

```sh
mkdir -p build
lake env "$LEAN_SVM_DIR/.lake/build/bin/lean-svm" build \
  VaultV1.Program VaultV1.entrypoint -o build/vault-v1.so \
  --certify --certify-strict --certify-artifact build/vault-v1.certificate.artifact
```

The full runtime suite requires a production-feature Squads ELF built from the
pinned source revision. Its provenance and build command are recorded in the
[implementation review](audits/independent-review-2026-12-14.md).

```sh
SQUADS_V4_ELF=/absolute/path/to/squads_multisig_program.so ./scripts/verify.sh runtime
python3 scripts/fuzz.py
SQUADS_V4_ELF=/absolute/path/to/squads_multisig_program.so ./scripts/verify.sh local
```

The default fuzz campaign generates **1,360,128 transactions across 64 seeds** and
retains hash-bound results and replay data. It combines randomized sequences with
systematic boundary and permission-mask cases. Consult [FUZZING.md](FUZZING.md)
for the exact checks and limitations; the configured case count is not a claim
that every possible input is covered.

The first full campaign passed all 1,360,128 generated transactions, including
1,307,667 transactions that invoked Vault, with no invariant failures. Its
[recorded evidence](audits/fuzz-2026-12-14/report.json) identifies the exact
tested artifact, inputs and seeds. Full formal-proof closure is still in progress.

`scripts/verify.sh release` runs source checks, a strict artifact build, fixture
runtime tests and the local-validator scenario, then currently fails while the
documented proof obligations remain open. Run the full fuzz campaign separately
as shown above. No command here deploys a program to an external cluster.
