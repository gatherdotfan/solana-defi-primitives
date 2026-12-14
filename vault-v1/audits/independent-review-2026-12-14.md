# Vault V1 independent implementation and proof review

Date: 14 December 2026. Scope: current local Vault V1 Lean handlers, proof statements,
whitepaper alignment, and the coverage actually claimed by local runtime fixtures.
This review does not certify a production deployment or constitute completed independent
external audit of Solana, Squads, or the compiler.

## Findings and disposition

### F1 — Initial permission checks did not ensure every two-key quorum can spend

**Severity: medium; eligibility and liveness mismatch.**

The whitepaper describes initial Squads custody as 2-of-3. The original implementation
required all three members to have Vote, threshold two, and only one Initiate and one
Execute permission somewhere across all members. A permitted mask set such as `(7,2,2)`
passes those checks, but the two Vote-only members cannot initiate or execute a spending
transaction without the third member. `(3,6,2)` likewise requires specific role holders.
These are valid Squads permission configurations, so authentic account ownership alone
does not rule them out.

The requested fix is to require every pair's permission union to equal `7`, after checking
all members vote and have no unknown permission bits. This is equivalent to at least two
Initiate members and at least two Execute members. It permits sufficient split-role
configurations such as `(3,6,7)` and `(7,7,2)` without unnecessarily requiring all three
members to have every permission. This changes initialization eligibility, not withdrawal
authority: any original registered key still authorizes a withdrawal to the fixed recipient.

Status: the core now checks all three pair unions. Independent enumeration of all 512
known-bit mask combinations confirmed equivalence to all three voting plus at least two
Initiate and two Execute holders; exactly 16 combinations are eligible. The accepted and
rejected examples above agree. The parent observed the new runtime regression fail against
the preceding ELF because `(7,2,2)` was accepted. Green runtime verification against the
rebuilt fixed ELF then passed. This reviewer independently reran all 13 unit tests plus
the real-Squads integration test, including
`every_two_member_pair_must_have_initiate_and_execute_permissions`, for ELF SHA-256
`019a13ad0768be299fbfcf6026437fc8608fd8d1aa59646ba44826e7ebf40a95`. All 14 tests passed.
The actual PDF now specifies every
member pair must be able to operate the wallet. The revised Squads proof file independently
passed warnings-as-errors and its 62-declaration hygiene/axiom audit.

### F2 — Zero-rent policy exposed an incomplete full-withdrawal specification

**Severity: medium; specification/proof completeness, not a balance-draining defect.**

The original supported rent policy allowed rate zero, producing a raw minimum of zero.
Withdrawal correctly also required a strictly positive remaining balance. Consequently,
“withdraw all spendable balance” could not mean `balance - raw minimum` for that supported
policy: it would request closure and be rejected. The original conditional theorem that
full withdrawal leaves the raw reserve was vacuous in the zero-rate case.

The fix defines the retained reserve as `max(current raw rent minimum, 1 lamport)`.
The real `vaultReserve` adapter now returns that value. Whole-withdrawal proofs use
`effectiveReserve`, and constructive success derives positivity from reserve coverage
instead of accepting an additional positive-balance premise. The named theorem
`Withdrawal.full_withdrawal_zero_rent` proves the one-lamport remainder.

Status: updated Rent and withdrawal proofs independently checked with warnings treated
as errors. This reviewer independently reran all 14 runtime tests on the fixed ELF
identified in F1, including `zero_rent_full_withdrawal_retains_one_lamport`; all passed.
The actual whitepaper implementation profile now defines the one-lamport floor.

### F3 — A new deployment cannot repair an unsupported policy in an immutable old Vault

**Severity: low; inaccurate recovery implication.**

The prior rent adapter comment suggested an unsupported future rent policy could wait
for a separately deployed version. A separate program cannot withdraw from the old
program-owned Vault, and the old immutable program continues to reject that policy.
Therefore the actual boundary is potential permanent withdrawal unavailability for the
old Vault if its rent parameters become unsupported. The implementation must disclose
this limitation rather than imply an upgrade or migration path exists.

Status: independently inspected the corrected source comment and whitepaper disclosure.
This remains an explicit external-policy liveness boundary, not a completed guarantee about
arbitrary future network behavior.

## Other alignment and review results

- Creation retains the original three distinct regular keys and three signatures. It does
  not adopt the rejected single-owner authorization redesign.
- Creation permits prefunding and existing multisigs. Historical approvals and spending
  limits are explicitly outside Vault certification in the revised actual PDF.
- Canonical Vault seeds are the eight bytes `vault-v1` and the fixed custody public key;
  the bump is found internally. No caller nonce or replacement/reset instruction exists.
- Scratch layouts for the two fixed System CPIs and the Squads PDA derivations were
  inspected for overlap. No local layout defect was found in that inspection.
- The Instructions-sysvar parser's data accesses are length-dominated; widened u16
  arithmetic bounds avoid wrap. The Squads optional collector offsets match the pinned
  Borsh schema, with complete member spans of 199 or 231 bytes.
- Top-level-only creation is an additional compatibility restriction used to establish
  ordinary transaction signers. It is now recorded in the whitepaper implementation
  profile; CPI creation through another program is not supported.
- The old `docs/vault-v1/README.md` has been marked historical to avoid conflicting
  preimplementation status and the obsolete root-level PDF path.
- The stale `transferWithReserve` source comment about unwired rent/dispatch has been fixed.
- The parent reports a complete 155-job Lake build passing with warnings treated as
  errors. Its 235 audited declarations include generated/helper facts and must not be
  described as 235 distinct protocol guarantees.

## Proof coverage and remaining obligations

The checked withdrawal proofs establish, for the actual handler under valid serialized
input and explicit stack geometry: signer/member checks, fixed recipient equality, exact
pre-execution instruction amount, nonwrapping natural-number debit and credit,
conservation, retained reserve and nonclosure, partial/full behavior, constructive
success, and preservation of all account bytes on errors before runtime rollback.
The geometry of the two balance words is derived from parsed serialization.

`Proofs/Dispatch.lean` adds exact `parse0` behavior, exhaustive dispatch to only creation
or withdrawal, empty/unknown instruction rejection without changes, and equality of
public-entrypoint execution with the selected handler. Its seven public theorems pass
strict Lean checking and an axiom census limited to `propext`, `Classical.choice`, and
`Quot.sound`.

The following are distinct remaining obligations; helper compilation or a successful
operational decomposition is not evidence that they are complete:

1. Creation's full initialized-key/recipient/bump projections and account frame, connected
   to the actual canonical PDA and System Allocate/Assign syscall semantics. At review
   time the creation proof exposed actual syscall equations and exact sequential writes,
   but had not yet discharged all those semantic postconditions.
2. Full Squads address-validation and custody derivation proofs, beyond the current
   configuration-only `configuration_ok_iff` and constructive configuration checks.
3. A reachable-chain invariant linking the immutable stored keys and destination back
   to a successful creation, and preservation across arbitrary deposits and repeated
   instructions/transactions. Withdrawal does not recompute the canonical Vault address;
   its canonical provenance depends on that creation and lifecycle argument.
4. Runtime authentication of signer flags, reserved Instructions-sysvar contents,
   account ownership, and serialized input. The byte-level signer theorems do not prove
   Ed25519 verification or authenticate an arbitrary `SvmState` by themselves.
5. Source-to-ELF refinement for the exact release artifact, including the compiler's
   source correspondence, machine/lowering preconditions, loader/runtime agreement,
   and the explicit trusted syscall and cryptographic boundaries.
6. Production Squads dependency verification. Local actual-program integration is now
   covered by the separate test described below. It does not establish that the mainnet
   deployment matches this source build, has a particular historical state, or has
   immutable upgrade authority.
7. Complete release evidence: fuzzing, independent external audit, reproducible build,
   deployed dependency verification, and permanent production upgrade-authority revocation.

## Evidence

- lean-svm source was independently confirmed clean at
  `45d738cfaafb16bf3f74604a7d660484d5b3a554` outside the project.
- Squads schema source is pinned to
  `3a39735d0c56249bf2ce4b16b3229d7be87ad55f` outside the project.
- The actual revised `docs/DeFi_Infrastructure_Whitepaper.pdf` pages 2–3 were extracted
  and inspected, rather than relying on the older cached text extraction. The added
  implementation profile on page 30 was also inspected after the audit fixes.
- Direct checks use Lean 4.36.0:
  `lake env lean -DwarningAsError=true VaultV1/Proofs/Withdrawal.lean` and the same command
  for `Transfer.lean`, `WithdrawalValidation.lean`, and `Dispatch.lean`.
- A source scan found no `sorry`, `admit`, custom axioms, `native_decide`, `bv_decide`, or
  heartbeat overrides in current `VaultV1` sources. Public-theorem axiom checks recorded
  only the three standard Lean axioms above.
- After the parent's clean build, the combined census of all 36 public theorems in
  Transfer, WithdrawalValidation, Withdrawal, and Dispatch independently passed with
  only the three standard Lean axioms. No unexpected dependency was reported.


## Actual Squads local integration — passed

The separate `tests/squads_integration.rs` test ran both actual ELF programs in LiteSVM
with signature verification enabled. No network transaction, deployment, or wallet action
was performed. It has no skip path when the Squads artifact is missing.

The only Squads state installed as a local genesis fixture is global `ProgramConfig`:
production initialization requires the team's fixed initializer key. That fixture contains
valid fee/treasury configuration and is not the multisig being tested. Every multisig,
configuration transaction, proposal, and vault transaction account is created or changed
by the real Squads program.

Observed sequence:

1. Actual `multisig_create_v2` creates three sorted members, threshold two, no external
   configuration authority, and permissions `(3,6,7)`.
2. Before Vault creation, actual configuration-transaction creation, proposal creation,
   two signed approvals, and execution set time lock to zero. One vote leaves the proposal
   Active; two make it Approved. Transaction and stale indices both become one. The
   multisig is therefore demonstrably existing, not a fresh-only fixture.
3. Native System transfers fund custody and the Vault PDA before Vault creation in the
   same transaction. Vault creation is the third top-level instruction, exercising the
   Instructions-sysvar current-index parser with nonzero index. Three original keys sign.
4. Exact initialized fields are checked. The original key without Squads Execute
   permission authorizes partial and full Vault withdrawals to custody. The Vault data
   remains unchanged and its final balance equals the retained reserve.
5. A new actual Squads vault transaction, proposal, two approvals, and execution perform
   a signed System transfer from that custody PDA to a distinct destination. This checks
   operational custody control through the real Squads program, not just matching PDA
   calculations in the fixture. The Vault's own state and reserve remain unchanged.

Artifact provenance:

- Squads source: clean checkout at `3a39735d0c56249bf2ce4b16b3229d7be87ad55f`.
  `git status --porcelain=v1` produced no output after the build; Cargo.lock and
  tracked source were unchanged from that commit.
- Upstream locked Cargo.lock SHA-256:
  `fb5fe702abdc7860e08edba57e31f3a21b87dac356ad76b86a43f787d1658233`.
- Build: cargo-build-sbf 4.1.0, platform-tools 1.54, Solana Rust 1.89.0; default
  production features, with no `testing` feature and no upstream source edits.
- Cargo's compiled-crate fingerprint recorded exactly features `["custom-heap", "default"]`;
  the `testing` feature was not enabled.
- Squads ELF path: `/tmp/vault-squads-review.IZOEC1/artifacts/squads_multisig_program.so`.
- Squads ELF: 806,344 bytes, SHA-256
  `26e2ba150db168da272b350b01aac45f20d2f3443fa4cebb9a0eb406c49b4769`.
- Vault ELF: 13,736 bytes, SHA-256
  `019a13ad0768be299fbfcf6026437fc8608fd8d1aa59646ba44826e7ebf40a95`.
- Full runtime result: 13 unit tests + 1 integration test passed; zero failed/ignored.
- `cargo fmt --manifest-path tests/Cargo.toml -- --check` passed.

Build command run from the scratch Squads checkout:

```sh
PATH=/Users/haythem/.rustup/toolchains/1.89.0-sbpf-solana-v1.54/bin:$PATH \
CARGO_TARGET_DIR=/tmp/vault-squads-review.IZOEC1/build-target \
cargo-build-sbf --no-rustup-override \
  --manifest-path programs/squads_multisig_program/Cargo.toml \
  --sbf-out-dir /tmp/vault-squads-review.IZOEC1/artifacts -- --locked
```

The first offline attempt named the missing `solana-security-txt` dependency; the authorized
online build fetched required dependencies. The source emitted upstream Anchor cfg and
deprecation warnings; the build completed successfully without source changes.

Full test command run from `vault-v1`:

```sh
SQUADS_V4_ELF=/tmp/vault-squads-review.IZOEC1/artifacts/squads_multisig_program.so \
CARGO_TARGET_DIR=/tmp/defi-primitives-review.dIuJle/runtime-target \
cargo test --manifest-path tests/Cargo.toml --locked --offline
```

`VAULT_V1_ELF` may select another exact candidate artifact. Omitting it tests the project
`build/vault-v1.so`; the hashes above identify the artifact used for this result.

The same 14 tests subsequently passed through `scripts/verify.sh runtime`, which enables
`RUSTFLAGS=-Dwarnings`. The script's missing-artifact gate was separately checked with
`env -u SQUADS_V4_ELF ./scripts/verify.sh runtime`: it exited 1 with the explicit artifact
requirement, before running Cargo. `bash -n scripts/verify.sh` also passed.

## Additional parent verification

A subsequent parent-run suite added a deterministic stateful randomized test:
768 native deposits, authorized partial/full withdrawals, excess withdrawals,
wrong destinations and unregistered signers. It checks immutable Vault bytes,
program ownership, reserve preservation, exact authorized debit/credit and total
Vault-plus-recipient accounting after every operation. Every generated branch
was exercised. All 15 tests (14 fixture tests and one actual-Squads integration)
then passed through `scripts/verify.sh runtime` with `RUSTFLAGS=-Dwarnings`.
The Vault ELF hash remains the one recorded above. This is a bounded randomized
campaign, not exhaustive fuzz coverage or an independent external audit.
