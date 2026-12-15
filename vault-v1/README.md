# Vault V1

Native SOL custody with three fixed authorization keys and a permanently fixed
Squads recipient. Experimental software; not approved for production use.

- [Specification](SPEC.md): instructions, accounts and exact behavior.
- [Verification](VERIFICATION.md): proof, build and test commands.
- [Fuzz testing](FUZZING.md): campaigns, checks and replay.
- [Local validator](local-validator/README.md): signed lifecycle and nested CPI tests.
- [Runtime assumptions](EXTERNAL_ASSUMPTIONS.md): trust boundaries and deployment requirements.
- [Toolchain](toolchain/README.md): pinned compiler and dependencies.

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
transaction/runtime composition. The [verification guide](VERIFICATION.md)
explains how to run the checks and interpret their scope.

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
pinned source revision. Use the dependency version and build configuration in the
[toolchain guide](toolchain/README.md#squads-runtime-dependency).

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

The release command runs source checks, a strict artifact build, fixture runtime
tests and the local-validator scenario. It exits nonzero and does not authorize
publication. Run the full fuzz campaign separately. These commands use local
execution environments; they do not deploy to an external cluster.
