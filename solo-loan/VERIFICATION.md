# Solo Loan verification

Run `LAKE=/absolute/path/to/lean-4.36.0/bin/lake scripts/verify.sh` from this directory or pass `LAKE` in the environment. The script is fail closed. It pins Rust 1.100.0, Solana cargo-build-sbf 4.1.0 with platform-tools 1.54 and sBPF rustc 1.89.0, solana-test-validator 4.1.2, Lean 4.36.0, Cargo lockfiles, LiteSVM 0.18.4, Pinocchio 0.12.0, and SHA-256 checked Token and ATA ELF fixtures. It checks formatting, Clippy with warnings denied, builds both sBPF programs, runs the full Rust suite against two classic Token binaries, builds Lean, audits all theorem dependencies, and runs an isolated loopback validator. The validator uses in-memory transaction keys and a disposable ledger. It removes its run directory when complete.

The script writes candidate hashes at the start and verified hashes only after every required gate passes. It clears earlier `verified.sha256`, `verified.json` and input identity records before profile parsing or any other gate. An invalid profile therefore cannot leave a previous success marker. Check the final `PASS local verification` or `PASS devnet verification` line for the selected profile and `artifacts/verified.sha256`. The Rust `cdylib` and `rlib` dual crate type causes a Solana build warning that LTO is disabled for this candidate. This is disclosed in the audit and must be considered when freezing a production artifact.

Historical local-only evidence: the checked candidate source revision was `d740cafd80cd4b62d6f8af869cc7a0bbd69bfdbb`; the later documentation commit changes no compiled source. That historical verification evidence was captured in `artifacts/verified.sha256` with program ELF `647488c9fabd720c8896ecd2495bde08a98fc8671d3acce82a128822b52b94c9` and CPI fixture ELF `17ca2fbe67fbdc618d852d39a9a37289d160aa63d0fd6833615b4265dfeb47ad`. The verification script reran after the documentation commit and matched both ELF hashes. Earlier test output from prior candidate binaries is historical and cannot certify this hash.

## Layers

- Unit tests cover exact tag lengths and fields, rounding, overflow and wire offsets.
- Compiled sBPF LiteSVM tests cover all four asset pairs and four exits, malformed instructions and accounts, unauthorized actors, state injection, rent, donations, fallback, frozen accounts, and transaction rollback. The seeded sequence test runs 64 traces of 24 calls against all assets and checks expected balance deltas, phase and immutable state. It requires coverage of all noncreation lifecycle transitions. LiteSVM injects an initialized mint; token-account setup uses real Token and ATA instructions. The local validator starts with an uninitialized genesis mint account and executes real Token mint initialization.
- Nested CPI tests sign from a test caller PDA for SOL and USDC payments and a mock Squads program ID. Missing signer and writable privilege escalation fail. Mock Squads account bytes are injected solely to exercise custody derivation and CPI wiring. They do not prove compatibility with the actual Squads binary or policy.
- The local validator loads the compiled Loan, classic Token and ATA ELFs and executes creation, funding, cancellation, expiry, repayment, default, rent refund, token closure and the wrong-owner fallback. Its rejected cases use real submitted transactions.
- The Lean model proves individual and sequence properties, including irreversible terminal status, lender stability, exact fee rounding, mutually exclusive time windows, rejection as an identity transition, destination and accounting equations for the modeled move list, and one-time claims. The 31 theorem dependency reports allow only `propext`, `Classical.choice` and `Quot.sound` from Lean core. There are no `sorry`s or custom axioms.

## Trust boundaries

The Lean model assumes atomic effects once a Step is accepted and treats environment feasibility as the `ok` flag. It abstracts bytes, account runtime ownership, rent sysvar values, Token and System program behavior, CPI privilege propagation, Squads member policy, issuer freezes and transaction fees. No refinement proof connects Lean to Rust or the ELF. The compiled tests are finite, and the 64 seeded traces are reproducible sampling. State byte mutation tests are defensive injections. A normal transaction cannot write the program-owned state. A normal transaction can change token ownership, freeze token accounts, create ATAs and donate balances as shown in the tests.

The default profile remains local-only. The opt-in devnet candidate fixes Circle devnet USDC and the two public treasury addresses in `profiles/devnet.json`; `profiles/release-hashes.json` pins both candidate binaries and relevant source files. Mainnet identities are not configured. Independent focused release audit and final deployment review are still required. No deployment or authority revocation occurred.

## External audit follow-up gates

All 31 theorem names are required by `scripts/required-theorems.txt`. The dependency
checker audits every declaration, including any additions. The verification script
runs permanent negative controls for removing each required theorem and corrupting
validator transcripts before building the programs.

The local lifecycle must produce exactly 46 distinct confirmed/finalized transaction
signatures with 34 successes and 12 exact failures at the reviewed positions. Both
the Rust runner and transcript checker require the expected custom error and
instruction index. Immediately after each rejection, every writable instruction
account except the fee payer is compared against its full pre-transaction RPC
snapshot (including absent accounts). Fee payer lamports are excluded because fees
are charged on failure. Loan, Token and ATA executable bytes are read through RPC
and compared to the local binaries, following loader-v3 ProgramData where needed.

See `AUDIT-FOLLOWUP.md` for historical follow-up results, and `DEVNET-RELEASE.md` for the current network configuration and real Squads integration. Model-to-Rust refinement remains a documented assurance limitation, not a newly added deployment requirement.

## Differential gate after 9d5810d

[CORRESPONDENCE.md](CORRESPONDENCE.md) records the current projection, seed, reproduction and results. The gate builds the unchanged Lean model before running the differential test for both pinned Token fixtures. It requires the complete outcome histogram, audits all original declarations plus four evaluator proofs, and pins source and ELF hashes to the selected release profile. The original 31-proof manifest remains mandatory. The proof boundary ends at the Lean evaluator. The transport, fixture assumptions, host projection and compiled execution are checked empirically.

## Devnet candidate and real Squads gate

Run from `solo-loan/`:

```sh
LOAN_PROFILE=devnet LAKE=/absolute/path/to/lean-4.36.0/bin/lake scripts/verify.sh
LOAN_PROFILE=local LAKE=/absolute/path/to/lean-4.36.0/bin/lake scripts/verify.sh
# Focused rerun (does not replace full verification):
LOAN_PROFILE=devnet scripts/squads-validator.sh
```

The full gate requires Node/npm in addition to the toolchains above. The Squads package pins `@sqds/multisig@2.1.4`, its legacy web3.js adapter and the lockfile. `npm ci --ignore-scripts` installs test-only dependencies. No web application dependencies change.

`scripts/squads-validator.sh` downloads the deployed devnet Squads V4 ELF and global configuration read-only, verifies the checked-in SHA-256/address/deployment-slot pin, and loads those bytes into an isolated local validator. A changed upstream deployment/configuration fails rather than silently updating the pin. Only genesis rentEpoch metadata is normalized to zero for lossless JSON compatibility. On-chain executable bytes for Loan, Squads, Token and ATA are independently read back through local RPC and compared with fixtures.

The SDK creates real multisig accounts, stores vault transactions, creates proposals, obtains two approvals and executes with a separate execute-only member. No multisig state is injected. The matrix covers borrower and lender custody over all four SOL/USDC pairs, vault indices 0 and 7, and both rent-collector encodings. It asserts exact principal, rounded-up fee, repayment and collateral balance deltas, lifecycle state, permanent receipts and actual nested Loan invocation. Rejections compare all writable instruction accounts against pre-transaction snapshots except fee-payer lamports, which pay runtime fees. A separate multisig exercises on-chain timelock waiting and retry.

The output is `artifacts/squads-results.json`. Keys are generated only in memory (the launcher's local faucet key is confined to its disposable directory). The validator and ledger are removed by traps on success or failure. Shared devnet wallet files are never read by either verification script. These local runs do not establish live devnet landing, wallet UI behavior, every Squads policy combination, future Squads upgrades, or Rust-to-Lean refinement.

Network constants now live in a separate module. Although the default constants and lifecycle logic are unchanged, this source organization changes the default ELF hash too. Both new hashes require independent reproduction; historical binary approval must not be reused for this candidate.

## Release-audit follow-up at 391437a

The full gate requires committed, clean scoped source in a Git worktree. For a
clean `git archive` export, set `SOURCE_REVISION` to the full archived commit:

```sh
export SOURCE_REVISION=<full-40-character-archived-commit>
LOAN_PROFILE=devnet LAKE=/path/to/lean-4.36.0/bin/lake scripts/verify.sh
LOAN_PROFILE=local LAKE=/path/to/lean-4.36.0/bin/lake scripts/verify.sh
```

In a Git checkout the revision is obtained from HEAD and any supplied revision
must match. Archive revision attribution is supplied by the exporting caller;
the runner also fingerprints every source input, including executable bits,
excluding only build/cache/artifact directories. `artifacts/verified.json` binds
success to profile, revision, source-tree digest, a unique run ID, timestamps,
binary hashes and evidence hashes. Inputs are compared again before success.
Consumers must require exit zero, the matching final `PASS <profile> verification`
line, and matching `verified.json`/`verified.sha256`; an old copied marker is not a
fresh verification. Copy both records before switching profiles.

`scripts/squads-results.py` checks a separate ordered 103-row manifest. The
standalone Squads launcher and full verifier both require this gate. Every row
must match its label, exact error/index, Loan CPI presence, RPC-observed
confirmed/finalized status and slot, rollback check, packet bound and compute
budget. Counts are fixed at 97 successes and six rejections. Signatures must be
unique. All eight scenario and custody/receipt assertion completions are required.
Missing, substituted, reordered and duplicate evidence, altered errors/statuses,
missing CPI, incomplete custody coverage and the original 102/97/5 reproduction
are covered by permanent controls. There are now 11 verification-gate tests.

The real-Squads matrix additionally checks create-side borrower SOL/token debits,
loan rent and collateral custody, token custody fields, unchanged custody through
funding, the full active-state transition, and all 144 terminal receipt bytes.
Receipt timestamps must fall inside the funded term; rent payer, ID, bump, asset
tags, reserved bytes, pending refund, zero pending USDC and retained rent are
checked. Native/token collateral custody is empty after ordinary repayment.

These are verification-only changes. Rust program sources, Lean sources, build
configuration and all release-manifest entries remain unchanged from 391437a.
Compute usage varies with generated keys and PDA derivations: historical observed
peaks (including the auditor's 83,826 CU) are not caps. Current per-transaction
measurements remain in the evidence and must fit the explicit transaction budget.

## Final transcript-completeness follow-up

Every ordered Squads row must explicitly contain its manifest fields, including
`error: null` on success. A fixed sequence ordinal and scenario identify every
row; observed slots must be nondecreasing (same-slot transactions are valid).
Approval rows additionally bind the expected proposal index and vault index,
distinct all-permissions/vote-only voter roles, stable proposal/multisig public
identities, and observed transaction signers. Signatures must decode to 64 bytes
and be distinct. The transcript remains trusted-runner evidence, not an
independently authenticated ledger.

Sixteen gate tests include deleting each row field, the auditor's swapped
approval rows 21/22, a same-slot swap with rewritten ordinals, backwards slots,
misattributed voters/proposals and invalid signature encodings. These are
verification-only changes: production Rust, Lean sources, build configuration,
network constants and all pinned executable hashes remain unchanged.

## sBPF v3 candidate

Current Loan builds explicitly use `--arch v3`; release checking rejects v0/v1/v2
ELFs. The prior live devnet deployment was rejected under SIMD-0500, despite
passing execution tests. See DEVNET-RELEASE.md for the changed candidate hashes
and historical audit boundary. A seventeenth verification-gate test checks ELF
architecture. The test-only CPI caller stays on its pinned v0 binary because it
is loaded as a local execution fixture, never deployed to devnet. Core Rust and
Lean source hashes remain unchanged. Live deployment eligibility, deployed bytes
and final loader authority must still be checked separately.
