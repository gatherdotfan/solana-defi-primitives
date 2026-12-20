# Independent execution audit — Solo SPL Vault

> Historical version-1 record. Version 2 changes recipient-owner policy and state
> layout; see [recipient-owner-v2.md](audit-notes/recipient-owner-v2.md) and SPEC.md.


> Historical audit of c606994. Subsequent local follow-up changes and current
> closure status are recorded in [REMEDIATION.md](REMEDIATION.md). The statements
> below describe the original audit, before those changes.

## Findings and conclusion

**No actionable production-code defect was found in the reviewed and executed scope.**
This is not a claim that the program is proven secure. All 31 tests passed, including
13 newly added audit tests; the full formatting, Clippy, Lean and axiom gate passed.
No production code or existing tracked file was modified. Nothing was committed,
pushed or deployed.

### I-01 — Informational: identify the actual Token ELF in verification evidence

The existing harness (`tests/src/lib.rs`, `Harness::new`) uses `LiteSVM::new()`.
LiteSVM 0.18.4 enables its mainnet feature snapshot, including
`replace_spl_token_with_p_token` at slot 419472000. Its default program loader
therefore loads `pinocchio_token_program.so` at the classic Tokenkeg address,
not its bundled original `spl_token-3.5.0.so`. Tokenkeg identity and classic token
semantics are still the intended interface; this is **not Token-2022 acceptance**
and no vault invariant violation was reproduced.

Impact: the existing phrase “classic Token” in VERIFICATION.md does not identify
which executable supplied those semantics. A reader must not infer that the old
SPL implementation was the original test target. Source evidence is retained in
[audit-evidence/token-selection.txt](audit-evidence/token-selection.txt).

Executed reproduction: new `audit_runtime.rs` and `audit_classic_sequences.rs`
explicitly replace the Tokenkeg executable with the bundled original SPL Token
3.5.0 ELF. All six tests pass, including real ATA creation, deposits, full withdrawal,
recipient lifecycle changes, rollback and sequence accounting. Other tests execute
the default p-token ELF. Both are actual sBPF executables, not transfer mocks.

Suggested improvement: pin and print the Token ELF identity alongside vault/caller
hashes, and retain explicit compatibility tests for each intended implementation.
No production fix is indicated. New audit tests provide the regression coverage.

### Observed design risks, not new vulnerabilities

- A different creator can occupy the same recipient/mint/ID. The intended user's
  authority cannot replace or withdraw from that configuration; the occupying
  authority still cannot redirect tokens. `audit_occupied_id_cannot_be_replaced`
  reproduced this using real transactions. SPEC.md explicitly requires verifying
  configuration before funding.
- Recipient ownership can change to the operational authority after creation.
  Withdrawal still credits the fixed address. Actual SPL SetAuthority, transfer
  and CloseAccount instructions reproduced ownership change and closure; later
  withdrawal to the closed address fails without changing custody or state.
  This matches the creation-only owner separation in `program/src/lib.rs:260`
  and withdrawal checks at `program/src/lib.rs:371`.
- Freeze authority can block withdrawals. Existing executed freeze/thaw tests
  confirm rejection, rollback and restored withdrawal after thawing.
- Atomic prefund plus failed creation restores the prefunder and vault balances;
  earlier separately committed prefunding is not protected by a later rollback.
- Recipient delegates/close authorities, unsolicited assets, unavailable signers,
  mint economics, runtime changes and loader upgrade authority remain external
  risks documented in SPEC.md. No recovery path exists in this ABI.

## Revision, isolation and review method

- Exact revision: `c6069945839eb333025a2e394f7b2c5ea9b139da`.
- Detached worktree: `/Users/haythem/Documents/projects/solo-spl-vault-audit-c606994`.
- Three independent agents reviewed account/state validation, runtime token
  lifecycle, and Lean/specification/CPI semantics. The coordinating auditor built
  fresh ELFs, executed all tests, reviewed findings and wrote this report.
- Scope: `solo-spl-vault/`. `solo-vault/` and `vault-v1/` were not changed.
- Added files only: this report, audit evidence/notes and four adversarial test
  files. `git diff --exit-code c606994 --` verifies all tracked files are unchanged.
- Existing logs were not accepted as execution evidence. Fresh builds and runs
  produced [final-verification.log](audit-evidence/final-verification.log).

## Execution results

| Gate / suite | Result |
|---|---|
| Vault and nested caller sBPF builds | Passed |
| Formatting and Clippy `-D warnings`, all three crates | Passed |
| Existing unit tests | 2 passed |
| Existing LiteSVM runtime tests | 8 passed |
| Existing nested-CPI tests | 6 passed |
| Existing sequence tests | 2 passed |
| New account-validation tests | 6 passed |
| New runtime/lifecycle tests, explicit original SPL ELF | 4 passed |
| New nested-CPI destination substitution test | 1 passed |
| New sequence tests, explicit original SPL ELF | 2 passed |
| **Total** | **31 passed; 0 failed** |
| Lean build and eight theorem axiom audits | Passed |

Each sequence suite runs five fixed seeds × 200 actions plus 16 proptest-derived
seeds × 50 actions: 1,800 actions per token implementation, 3,600 total. The default
proptest seed is 20261220. These are bounded campaigns, not exhaustive exploration.
Signature verification remains enabled. Vault and nested caller execute sBPF;
System and token CPIs execute under LiteSVM's runtime. Network transaction fees
are excluded from token conservation and rollback assertions.

Tool versions: Rust 1.100.0, Cargo 1.100.0, cargo-build-sbf 4.1.0, platform-tools
v1.54 / sBPF Rust 1.89.0, Lean 4.36.0. Exact outputs are in
[tool-versions.txt](audit-evidence/tool-versions.txt). Build-sbf emits its documented
cdylib+rlib LTO warning; Clippy warnings were not suppressed.

Fresh ELF SHA-256 values match the original committed vault/caller evidence:

```text
28561bb483f2dbb539efca3e9f7939cc14642f93afc369efbaf4d7dd17c309c2  solo_spl_vault.so
41c11c31b820720d430ec84f338795eb9e5c283e97310704be60a58ed53f8af1  solo_spl_vault_cpi_caller.so
```

[hashes.txt](audit-evidence/hashes.txt) additionally identifies original SPL Token,
p-token and the ATA executable. Matching these two local builds does not establish
reproducibility on every platform or correspondence to a deployed program.

## Reproduction

Run in the audit worktree. The exact local command for the final successful gate:

```bash
export PATH="/opt/homebrew/opt/rustup/bin:$PATH"
export AUDIT_CLASSIC_TOKEN_SO="/Users/haythem/.cargo/registry/src/index.crates.io-1949cf8c6b5b557f/litesvm-0.18.4/src/programs/elf/spl_token-3.5.0.so"
export LAKE="/Users/haythem/Documents/projects/defi_primitives/solo-spl-vault/artifacts/toolchain/lean-4.36.0-darwin_aarch64/bin/lake"
solo-spl-vault/scripts/verify.sh
```

For another machine, point LAKE at Lean 4.36.0's Lake and AUDIT_CLASSIC_TOKEN_SO at
the same bundled ELF after `cargo fetch --locked --manifest-path
solo-spl-vault/tests/Cargo.toml`. Compare hashes. The added runtime/sequence files
require this explicit ELF environment variable; the production script is unchanged.
To execute only the newly added tests after building the ELFs:

```bash
PROPTEST_RNG_SEED=20261220 cargo test --locked \
  --manifest-path solo-spl-vault/tests/Cargo.toml \
  --test audit_validation --test audit_runtime \
  --test audit_cpi --test audit_classic_sequences
```

## Adversarial coverage and observed behavior

- `audit_validation.rs`: malformed COption tags/high bytes, every delegated-amount
  byte, close-authority checks, acceptance of stale bytes behind None tags followed
  by successful transfer, recipient overflow, insufficient funds precedence,
  prefunding/rent and System-empty candidate checks, malformed state length and
  disabled backup, decode/count/duplicate/signature precedence. Artificial account
  edits are explicitly defensive tests, not claims of publicly reachable states.
- `audit_runtime.rs`: actual ATA program creation with off-curve vault owner,
  dual-authority creation and full balance withdrawal; actual recipient owner
  change and closure; prefund/create transaction rollback; first-creator occupancy.
  Each loads the original SPL ELF explicitly.
- `audit_cpi.rs`: an authenticated primary PDA attempts to redirect into an
  otherwise valid same-mint donor account. Rejected before Token CPI, tracked
  accounts unchanged; subsequent valid withdrawal succeeds at depth 3.
- `audit_classic_sequences.rs`: reuses the committed accounting oracle against an
  explicitly selected original SPL ELF. Tracks exact vault/recipient/donor amounts,
  conservation, configuration bytes and rejected-operation rollback.
- Original tests additionally execute regular System+InitializeAccount3 setup,
  Token-2022/native rejection, decimals/bump mismatch, multiple IDs, missing and
  disabled signers, both PDA authorities, privilege escalation and unrelated-program
  PDAs, malformed payloads, and successful-then-failing withdrawal rollback.

Independent source review confirmed exact 180-byte layout, canonical seed order,
fixed address bindings, authority checks, recipient/source distinctness, checked
u64 arithmetic and custody permission rechecks before TransferChecked. Withdrawal
contains no state mutation. SPL transfer borrows are released before CPI. No
instruction enables custody SetAuthority, delegation or closure.

## Formal assessment

All eight named theorems build, with no custom axioms or proof placeholders.
Only `propext`, `Classical.choice` and `Quot.sound` appear in dependencies;
`mint_confinement` needs no axioms. Fresh output is preserved in
[audit-evidence/axioms.txt](audit-evidence/axioms.txt).

The proofs establish properties of the transition model, not of Rust or sBPF:

- `runtimeValid` and `creationValid` (Lean lines 27–32) are opaque premises for
  ownership, rent, canonical derivation, account layouts and creation signatures.
- Authorization and mint confinement extract successful-step premises. They do
  not prove signer authentication or SPL account parsing.
- Immutable configuration is not serialized-byte immutability. Runtime tests
  separately check bytes; no encoding/refinement theorem connects the layers.
- Conservation includes donor-funded deposits and valid subtraction. Nat balances
  lack a global u64 well-formedness invariant; this overapproximation does not
  invalidate the proved properties but admits impossible initial states.
- Destination confinement proves a separately defined ledger update cannot credit
  another destination. That arbitrary ledger is not related by a correspondence
  theorem to the transition's state balances.
- Compiler correctness, runtime privilege enforcement/rollback, Token behavior,
  recipient spending and external mint/account changes remain outside the proof.

These limitations agree with the documented abstraction boundary. Optional proof
strengthening would add explicit validation predicates, state/ledger correspondence,
encoding invariants and bounded well-formedness; no proof of implementation security
should be inferred from the current theorem names alone.

## Remaining gaps

No live-validator/network/deployment verification, upgrade-authority revocation,
compiler refinement, exhaustive fuzzing, or historical Token-version matrix was
performed. Most mint fixtures are injected initialized snapshots; the original
suite executes real regular token-account initialization, and the added suite
executes real ATA initialization. Recipient closure was executed, but recreation
at exactly the same address with a different owner remains untested. No production
change is recommended solely from this audit's results; retain these tests and
clarify executable identity in future verification records.
