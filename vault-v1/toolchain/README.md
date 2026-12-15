# Pinned lean-svm toolchain

Base: `45d738cfaafb16bf3f74604a7d660484d5b3a554`.
The SDK remains outside this repository. The exact local extension is
`lean-svm-cursor.patch`; its hash and patched-source hashes are in `lean-svm.json`.

The extension proves allocation-cursor independence for Rent, PDA and CPI calls
with identical memory. A new exact-memory syscall rule is guarded by the existing
whole-program `checkNoScratch` requirement. It does not broaden the generic
arbitrary-private-memory syscall gate. Four kernel regressions preserve unsupported
call rejection, private-CPI rejection, required-private-scratch rejection and the
SDK's arbitrary-handler counterexample. No new axioms or relaxed Lean proof limits
are used. Certificate replay traversal fuel rises from 512 to 4096; every candidate
still passes independent validation.

The original Vault calling convention required private result/argument slots and
still rejects under the patched strict checker. The adopted program instead uses
one 448-byte explicit workspace, disjoint Rent/Squads/initialization regions, and
only infallible outlined helpers. This is needed for the exact-memory route.

Reproduce in an external scratch directory:

1. Clone the specified SDK and check out the base revision.
2. Apply this patch with `git apply` (including the new regression module).
3. Run `python3 scripts/configure-toolchain.py /absolute/path/to/lean-svm` from
   the primitive directory. It verifies all source hashes before setting the
   external dependency paths and running `lake update`.
4. Run `scripts/verify.sh source` from the primitive directory.
5. Run strict compilation and the exact-artifact runtime checks described in
   `VERIFICATION.md`.

The manifest check rejects unexpected tracked or untracked SDK source changes.
This extension is local and is not represented as an accepted upstream release.
A compiler certificate has semantic premises that must be discharged separately.
Its scope is distinct from protocol properties and deployed program identity.

## Squads runtime dependency

The runtime harness expects Squads V4 source revision
`3a39735d0c56249bf2ce4b16b3229d7be87ad55f`, built with the production defaults
(`custom-heap`, `default`) and without the `testing` feature.

Build configuration: cargo-build-sbf 4.1.0, platform-tools 1.54 and Solana Rust
1.89.0. Keep the upstream lockfile unchanged. From the Squads checkout, with that
Rust toolchain on `PATH`:

```sh
cargo-build-sbf --no-rustup-override \
  --manifest-path programs/squads_multisig_program/Cargo.toml \
  --sbf-out-dir /absolute/path/to/artifacts -- --locked
```

The harness requires ELF SHA-256
`26e2ba150db168da272b350b01aac45f20d2f3443fa4cebb9a0eb406c49b4769`.
Set `SQUADS_V4_ELF` to that file. A matching source revision alone does not
establish binary identity; toolchain and feature selection also matter.
This dependency pin describes the test artifact, not a deployed-cluster guarantee.
