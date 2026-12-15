# Verification guide

Vault verification combines Lean kernel checks, strict compiler certification,
compiled-program tests and signed transactions on a local validator. These checks
have different scopes: successful compilation or finite testing alone is not an
end-to-end correctness theorem or a production release approval.

## Setup

Follow the [toolchain guide](toolchain/README.md) to configure Lean 4.36.0 and the
pinned external lean-svm checkout. Rust/Cargo and Python 3 are required for tests.
Fetch locked dependencies before using offline verification:

```sh
cargo fetch --manifest-path tests/Cargo.toml --locked
cargo fetch --manifest-path local-validator/Cargo.toml --locked
```

Run the following commands from `vault-v1/`.

## Source and proofs

```sh
./scripts/verify.sh source
```

This checks the compiler extension and its regressions, every shipped Lean
module, Rust formatting and test compilation. Warnings are errors. The integrated
axiom audit permits only `propext`, `Classical.choice` and `Quot.sound` and rejects
admitted goals, custom axioms and unconstrained existential claims.

Theorems should be read with their hypotheses. Layout validity, authenticated
runtime metadata, host semantics and memory correspondence are distinct inputs;
a theorem conditional on one does not establish that input for a deployed binary.

## Strict artifact

With `LEAN_SVM_DIR` pointing to the configured external checkout:

```sh
mkdir -p build
lake env "$LEAN_SVM_DIR/.lake/build/bin/lean-svm" build \
  VaultV1.Program VaultV1.entrypoint -o build/vault-v1.so \
  --certify --certify-strict --certify-artifact build/vault-v1.certificate.artifact
```

Keep the exact ELF and certificate together. Certification binds the artifact
under the compiler theorem's semantic premises; it does not replace protocol
proofs, runtime assumptions or deployed-byte verification.

## Runtime

Set `SQUADS_V4_ELF` to the [pinned dependency](toolchain/README.md#squads-runtime-dependency):

```sh
SQUADS_V4_ELF=/absolute/path/to/squads_multisig_program.so ./scripts/verify.sh runtime
SQUADS_V4_ELF=/absolute/path/to/squads_multisig_program.so ./scripts/verify.sh local
```

The first command runs compiled-contract fixture/property tests and real-Squads
integration. The second runs signed lifecycle, inbound CPI and rollback scenarios
on a disposable Agave validator. `VAULT_V1_ELF` selects another Vault artifact;
otherwise the default is `build/vault-v1.so`. Tests record artifact identity.
See the [local-validator guide](local-validator/README.md) for scenario details.

## Fuzz testing

```sh
python3 scripts/fuzz.py
```

The default five campaigns use 64 reproducible seeds. Hash-bound logs and reports
record the exact artifact, harness, seeds and outcomes. See [FUZZING.md](FUZZING.md)
for the oracles, fixture distinctions and replay commands.

## Release command

```sh
SQUADS_V4_ELF=/absolute/path/to/squads_multisig_program.so ./scripts/verify.sh release
```

This runs source checks, builds a fresh strict-certified artifact, and runs fixture
and local-validator tests against that exact artifact. It exits nonzero and does
not authorize publication. Fuzz testing runs separately. None of these commands
revokes upgrade authority or deploys to an external cluster.

Runtime signatures, cryptography, account processing, dependency identity and
release authority are explicit [external boundaries](EXTERNAL_ASSUMPTIONS.md).
