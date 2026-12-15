# Solana DeFi Primitives

## About

An open-source collection of small Solana DeFi programs built around explicit
agreements, immutable rules, and narrowly scoped authority. Each primitive has
its own directory and specification. The implementation uses **Lean 4** and
**lean-svm** to connect program behavior with machine-checked proofs, supported
by tests against the compiled sBPF contract.

The technical whitepaper is the design source of truth, maintained locally at
`docs/DeFi_Infrastructure_Whitepaper.pdf` and excluded from Git. **Any change to a
primitive's design must update the whitepaper.** Published implementation details
are in each primitive's specification.

## Project status

**Under development. No production deployment has been made.** Vault V1 is the
first implementation. Strict artifact certification, protocol proofs and runtime
tests are present, but the complete source-to-artifact proof chain and exhaustive
nested transaction coverage still have open obligations. A passing build is not a claim
that the project is fully proved, independently audited, or ready for real capital.

See [Vault V1 verification status](vault-v1/VERIFICATION.md) for precise evidence and
remaining work. This README and the primitive index will grow with each new primitive.

## Vault V1 handoff snapshot (15 December 2026)

**Completed so far**

- Implemented the one-vault, fixed-Squads-recipient SOL program, its instruction
  specification, and source-level proofs for creation, authorization, exact-amount
  withdrawal, destination binding, reserve preservation, and rejection paths.
- Built a strict-certified sBPF artifact from the pinned, locally patched
  `lean-svm` toolchain. The Vault ELF is SHA-256
  `49fe8f6977bfbb1fae6d865c9ad295cfdfb3faa347a46d8d9550b634ba37c2a8`.
  The latest source gate passed 1,177 build jobs and audited 5,992 Lean
  declarations with zero warnings or errors. These are checked local results,
  not an end-to-end artifact correctness theorem.
- Passed 19 compiled-contract fixture/property tests and one integration test
  using the real pinned Squads V4 program. A 64-seed fuzz campaign passed
  1,360,128 generated transactions with no reported invariant failure.
- Recorded the test inputs, hashes, proof boundaries, toolchain patch, and
  independent local reviews under [`vault-v1/`](vault-v1/README.md).

**Still required before a fully proved release**

1. Prove the live native CPI privilege, write-window and input relations at
   both reached creation calls, including the source-to-machine memory link,
   and compose runtime admissibility with the exact ELF refinement theorem.
2. Close the authentic creation-host trap branch and compose inbound CPI
   traces with creation, deposits, repeated withdrawals and unrelated calls.
3. State and verify external signer, crypto, Agave and production Squads
   assumptions against pinned artifacts and on-chain deployment state.
4. Repeat independent review of the completed chain and verify immutable
   release/deployment authority. No production deployment has occurred.

The detailed, current checklist is [VERIFICATION.md](vault-v1/VERIFICATION.md).
The release gate remains closed; the repository snapshot is for continued proof
work and independent review.

## Primitive index

| Primitive | Purpose | Status | Details |
| --- | --- | --- | --- |
| Vault V1 | Native SOL custody with one permanently fixed Squads recipient | Implemented; proof closure and review in progress | [Overview](vault-v1/README.md) · [Specification](vault-v1/SPEC.md) · [Verification](vault-v1/VERIFICATION.md) · [Fuzzing](vault-v1/FUZZING.md) |

The whitepaper also specifies Loan, Exchange, TimeLock, Distribution, Subscription,
Forward and Options primitives, including selected V2 variants. These are design
specifications, not implemented programs in this repository. Each implementation
will have its own top-level directory, specification, proofs, tests and review evidence.

## Design principles

The whitepaper defines nine principles:

1. **Security by construction.** Minimize code, permissions and dependencies;
   avoid administrators, master keys and discretionary overrides.
2. **Economic neutrality.** Enforce explicit quantities and objective conditions;
   participants choose their own financial terms.
3. **Replace, never modify.** New versions use independent deployments and
   voluntary adoption. Existing agreements keep their original rules.
4. **Isolated capital and atomic settlement.** Agreements control only committed
   assets. Required state changes and transfers succeed together or revert.
5. **Unsolicited assets are not contractual capital.** Treat entitlements and
   surplus according to each primitive's explicit rules.
6. **Permissionless participation and technical eligibility.** Programs enforce
   objective compatibility rules without requiring a particular frontend.
7. **Explicit trust boundaries and verification.** State external assumptions;
   require proofs, fuzz testing, independent audits and reproducible builds.
8. **Compose functionality, never authority.** Combining primitives must not
   grant unrestricted access to another agreement's capital.
9. **Financial rights may change ownership without changing their guarantees.**
   Transferability and underlying agreement terms remain fixed as specified.

Each principle applies through the rules of the individual primitive. For example,
Vault V1 deposits confer no new rights, and Vault V1 has no surplus-recovery authority.

## Vault V1 flow

```text
Any depositor
     │ native SOL transfer
     ▼
Canonical Vault PDA
     │ exact-amount withdrawal authorized by any one original key
     ▼
Permanently fixed Squads custody PDA
     │ spending governed by that wallet's policy
     ▼
External transactions
```

1. **Create:** All three distinct regular keys sign creation. The program validates
   an eligible existing or new Squads V4 multisig and its custody PDA. At creation,
   the wallet has those same three members, threshold two, no external configuration
   authority, and permissions allowing every two-member pair to operate it.
2. **Fund:** Anyone can transfer native SOL to the Vault. The canonical address is
   prefunded before creation; later deposits require no custom Vault instruction.
3. **Withdraw:** Any one original key authorizes an exact lamport amount. Partial
   and full spendable-balance withdrawals are supported. SOL can only reach the
   fixed Squads custody address; the storage reserve remains in the Vault.
4. **Spend:** Once SOL reaches Squads, that wallet governs subsequent spending.
   Its historical approvals, spending limits and later policy changes are outside
   the Vault's guarantees.

There is **one canonical Vault per owner custody address per deployment**. The
three Vault authorization keys and recipient never rotate. There is no close,
reinitialize, administrative recovery, protocol fee or arbitrary outbound CPI
instruction. The fixed recipient is distinct from the original keys that authorize
Vault withdrawals. Full instruction/account details are in [SPEC.md](vault-v1/SPEC.md).

## Repository layout

```text
docs/                               Local only; excluded from Git
  DeFi_Infrastructure_Whitepaper.pdf  Current design source of truth
  whitepaper/                       Original PDF, clarifications and update script
vault-v1/
  VaultV1/                          Contract source and Lean proofs
  tests/                            Compiled-contract and real-Squads runtime tests
  scripts/                          Verification, fuzzing and toolchain checks
  toolchain/                        Pinned external SDK revision and reviewed patch
  audits/                           Implementation and compiler review records
  SPEC.md                           Instruction ABI and exact behavior
  VERIFICATION.md                    Checked evidence and unresolved obligations
  FUZZING.md                         Generated-test scope, evidence and replay
reviews/                            Local only; independent reports and review request
```

The root `docs/` and `reviews/` directories are maintained locally and excluded
from Git, along with build outputs, downloaded tools, SDK checkouts and caches.
The `lean-svm` checkout stays **outside this repository**.

## Build and verification

Prerequisites: Lean **4.36.0** with Lake, Rust/Cargo, Python 3 and Git. Rust test
dependencies are pinned in `vault-v1/tests/Cargo.lock`. The Vault program itself is
written in Lean; Rust is used for runtime tests.

The current compiler extension is local, reviewed and hash-pinned; it is not an
upstream release. Follow [the toolchain instructions](vault-v1/toolchain/README.md)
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
[implementation review](vault-v1/audits/independent-review-2026-12-14.md).

```sh
SQUADS_V4_ELF=/absolute/path/to/squads_multisig_program.so ./scripts/verify.sh runtime
python3 scripts/fuzz.py
```

The default fuzz campaign generates **1,360,128 transactions across 64 seeds** and
retains hash-bound results and replay data. It combines randomized sequences with
systematic boundary and permission-mask cases. Consult [FUZZING.md](vault-v1/FUZZING.md)
for the exact checks and limitations; the configured case count is not a claim
that every possible input is covered.

The first full campaign passed all 1,360,128 generated transactions, including
1,307,667 transactions that invoked Vault, with no invariant failures. Its
[recorded evidence](vault-v1/audits/fuzz-2026-12-14/report.json) identifies the exact
tested artifact, inputs and seeds. Full formal-proof closure is still in progress.

`scripts/verify.sh release` runs the combined gates and currently fails while the
documented proof obligations remain open. No command here deploys a program.

## Contributing and independent review

- Start with the whitepaper, the primitive's specification and its verification status.
- Keep each primitive in its own directory and update this index when adding one.
- Update the actual whitepaper whenever behavior or design changes.
- Accompany fixes with focused proof obligations and compiled-contract regressions.
- Keep runtime assumptions, proved source properties, compiler certification and
  deployment facts distinct. Do not equate test counts with proof completeness.
- Save independent audits under `reviews/`, identifying the reviewed commit,
  artifact hashes, executed checks, findings and any unverified claims.

The locally maintained `reviews/REVIEW_REQUEST.md` provides the review scope
and expected report format; it is not included in a clone. Findings should include concrete source references,
impact, evidence and a proposed correction; reviews do not silently change the design.

## License

Project code and documentation are available under the [MIT license](LICENSE).
Third-party material retains its own terms. In particular, the lean-svm compiler
patch retains upstream Apache-2.0 licensing; see [third-party notices](THIRD_PARTY_NOTICES.md).
