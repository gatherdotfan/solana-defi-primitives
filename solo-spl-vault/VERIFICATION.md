# Verification

## Current version-2 scope

Recipient account address and token owner are now fixed at creation. State is
212 bytes with `SOLOSPL2` / version 2; 180-byte version-1 state is rejected.
See [the owner-check verification report](audit-notes/recipient-owner-followup.md) for
current results and ELF hashes. Earlier logs and audit reports describe version 1
and do not certify this version-2 binary. See SPEC.md for deployment compatibility.

## Reproduction

Run `scripts/verify.sh` from any directory. Requires Rust/Cargo with Clippy,
Solana cargo-build-sbf/platform-tools, Python 3, shasum and the Lean version in
`spec-lean/lean-toolchain`. Use the Rustup Cargo proxy for build-sbf (on this Mac,
`export PATH="/opt/homebrew/opt/rustup/bin:$PATH"`). `LAKE` may select an absolute
Lake executable. Lockfiles are committed inputs; verification uses `--locked`.

The script builds both sBPF ELFs, checks formatting and Clippy with `-D warnings`
for all three crates, runs the test suite, builds Lean, audits every declared theorem
axiom report, and prints SHA-256 for both ELFs. The program uses cdylib and rlib
for deployment and host tests; build-sbf warns that this disables LTO. This is a
build-tool warning, not a suppressed Clippy warning.

`PROPTEST_RNG_SEED` defaults to 20261220. Override it for another reproducible
campaign. Deterministic campaigns additionally use 0, 1, 42, 0xdeadbeef and u64::MAX,
200 actions each; proptest runs 16 generated seeds with 50 actions each. Every
step checks vault/recipient/donor token deltas, conservation, initialized state
bytes and rejected-withdrawal rollback. Reinitialization is exercised as a
sequence action. The main sequence campaign also executes real recipient-owner
changes and restoration and requires owner equality for successful withdrawals.
Failed transactions' payer fees are outside these invariants.

## Evidence and scope

Tests run the compiled vault and nested caller ELFs in LiteSVM with signature
verification enabled. The verification gate explicitly loads hash-pinned original SPL Token 3.5.0 and
p-token ELFs from locked LiteSVM 0.18.4 and runs the entire suite against each.
The ATA ELF is also selected explicitly and hash-pinned. No mocked transfer
function is used. See scripts/token-fixtures.py for the expected hashes. Most tests inject valid initial mint/token
snapshots for isolation; a separate test runs actual System allocation and SPL
InitializeAccount3 followed by vault creation in one signed transaction.
Freeze/thaw and third-party deposits execute real classic Token instructions.
The rollback test performs a successful withdrawal followed by a failing one
in the same transaction and checks that all four tracked accounts revert.

| Suite | Coverage |
|---|---|
| unit | Exact wire lengths, layout roundtrip and malformed state, arithmetic, PDA seeds |
| runtime | Single/dual authorities, partial/full withdrawals, deposits, multiple IDs, signer/address/state/PDA/decimals failures, delegate/close rechecks, Token-2022 rejection, native flag rejection, freeze/rollback/thaw, real initialization, atomic rollback |
| nested_cpi | Primary PDA, backup PDA, both PDAs, unsigned calls, signer/writable privilege escalation, other-program PDA rejection |
| sequences | Deterministic and proptest action sequences with exact balance, recipient-owner equality, restoration and immutable-state checks |
| audit_runtime | Actual owner changes, close/recreate with different and original owners, both-authority mismatch rejection, legacy-state rejection, real ATA initialization and rollback |

Adversarial state edits in tests (wrong stored decimals/bump, custody delegates,
Token-2022 owner) are defensive validation tests, not claims that those states
are reachable through this program. No live-cluster deployment or upgrade
revocation has been performed. ATA compatibility and recipient closure/recreation are additionally executed
by audit_runtime.rs against both pinned Token implementations.

## Lean abstraction boundary

`SoloSplVault.lean` defines fixed configuration, balances, authenticated context,
creation/withdrawal/deposit/rejection steps and traces. It proves `immutable`,
`no_reinitialization`, `authorization`, `conservation`, `destination_confinement`,
`positive_transfer`, `mint_confinement`, and `trace_immutable`, plus eight
strengthening theorems listed below and three version-2 owner-policy theorems.

Conservation includes donor funds for external deposits. Destination confinement
uses a complete single-mint ledger effect: only the configured destination can
increase. Mint confinement ties a successful withdrawal's context to stored mint
and custody addresses. Trace immutability holds after initialization, including
external deposits and rejected operations.

Runtime predicates abstract ABI parsing, account validation, canonical derivation,
rent, privileges, and creation signatures. These predicates are explicit premises,
not proofs of the Rust checks. Successful classic SPL Token transfers are modeled
as exact debit/credit; runtime rollback is modeled as identity. The model excludes
external recipient spending, minting/burning, freezing and account lifecycle
changes as explicit steps; these can alter the environment between modeled operations.
The current token owner is an explicit Context field, which may vary between steps.
Creation records it, and every withdrawal requires equality with immutable Config.
`creation_records_recipient_owner`, `recipient_owner_confinement` and
`changed_recipient_owner_rejected` prove these model properties. These do not prove
exclusive control of received tokens: delegates and compromised owners remain outside
the guarantee. This is
not a Rust-to-Lean, compiler, sBPF, SPL Token or Solana runtime refinement proof.
It does not prove availability or token economic value. Byte immutability follows
from fixed configuration in the model and is separately checked in runtime tests.

The audit rejects custom axioms and proof placeholders and allows only the standard
foundational axioms `propext`, `Classical.choice`, and `Quot.sound` in dependencies.

## Historical version-1 verification result — 2026-12-20

The complete script passed: 18 tests (8 runtime, 6 nested CPI, 2 sequence,
2 unit), all three Clippy checks with `-D warnings`, Lean build and eight axiom
audits. No proof placeholders or custom axioms. The nested withdrawal tests
assert that classic Token executes at CPI depth 3. Full logs and axiom output
are retained in `evidence/`; reruns write fresh results to ignored `artifacts/`.

ELF SHA-256:

```text
28561bb483f2dbb539efca3e9f7939cc14642f93afc369efbaf4d7dd17c309c2  solo_spl_vault.so
41c11c31b820720d430ec84f338795eb9e5c283e97310704be60a58ed53f8af1  solo_spl_vault_cpi_caller.so
```

Branch `codex/solo-spl-vault` was created from `codex/solo-vault` at `d1de5de`.
Neither `solo-vault/` nor `vault-v1/` was edited. Other worktrees may subsequently
advance the source branch independently; this primitive has no dependency on
those subsequent changes.

## Audit follow-up verification

The current script resolves fixtures through locked Cargo metadata, checks their
SHA-256 against fixed expected values, prints the identities, and runs all tests
against both SPL Token 3.5.0 and p-token. A hash mismatch fails the gate before
tests run. Direct cargo test runs require SOLO_SPL_TOKEN_SO, SOLO_SPL_ATA_SO and
AUDIT_CLASSIC_TOKEN_SO; prefer scripts/verify.sh, which sets them automatically.
The latter variable is a historical audit name and selects the current matrix
ELF, including p-token on the second pass.

The original audit and its evidence remain historical records for c606994.
See REMEDIATION.md for follow-up changes, results and explicit exclusions.

## Strengthened formal model

Version 1 audited 16 theorems; version 2 audits 19. New results establish u64 balance-bound
preservation for steps and traces, conservation across traces, and a ledger/state
correspondence theorem: given initial agreement at custody and recipient, the
modeled ledger update agrees with resulting state balances and leaves all other
keys unchanged. Creation explicitly requires both enabled signer identities and
signature flags, rather than hiding them entirely in a runtime predicate.

An explicit 212-byte version-2 model encoding has proved length and step/trace immutability.
Keys are modeled as 256-bit integers encoded little-endian. No proof connects this
representation to Rust's raw public-key arrays, no encoder/decoder roundtrip is
proved, and no Rust/compiler refinement is claimed. Runtime authentication and
actual token semantics remain external premises. See
[audit-notes/proof-strengthening.md](audit-notes/proof-strengthening.md).

The verification script requires exactly one axiom report for every declared
theorem and requires all 19 currently claimed theorem names. New results
cannot silently escape the axiom audit.

## Local validator

A separate `scripts/local-validator.sh` gate now exercises real mint/account
initialization, deposits, both authorities, exact confirmed failures, rollback,
freeze/thaw, full withdrawal and immutable state on a disposable loopback Agave
validator. The vault is loaded at genesis; no deployment transaction is used.
RPC-loaded vault and Token ELF bytes are verified. See
[LOCAL_VALIDATOR.md](LOCAL_VALIDATOR.md) for reproduction, execution evidence and
remaining boundaries. The full in-process gate runs 35 tests against each
of two pinned Token implementations and audits 19 Lean theorems.
