# Verification

## Reproduction

Run `scripts/verify.sh` from any directory. Requires Rust/Cargo with Clippy,
Solana cargo-build-sbf/platform-tools, Python 3, shasum and the Lean version in
`spec-lean/lean-toolchain`. Use the Rustup Cargo proxy for build-sbf (on this Mac,
`export PATH="/opt/homebrew/opt/rustup/bin:$PATH"`). `LAKE` may select an absolute
Lake executable. Lockfiles are committed inputs; verification uses `--locked`.

The script builds both sBPF ELFs, checks formatting and Clippy with `-D warnings`
for all three crates, runs the test suite, builds Lean, audits all eight theorem
axiom reports, and prints SHA-256 for both ELFs. The program uses cdylib and rlib
for deployment and host tests; build-sbf warns that this disables LTO. This is a
build-tool warning, not a suppressed Clippy warning.

`PROPTEST_RNG_SEED` defaults to 20261220. Override it for another reproducible
campaign. Deterministic campaigns additionally use 0, 1, 42, 0xdeadbeef and u64::MAX,
200 actions each; proptest runs 16 generated seeds with 50 actions each. Every
step checks vault/recipient/donor token deltas, conservation, initialized state
bytes and rejected-withdrawal rollback. Reinitialization is exercised as a
sequence action. Failed transactions' payer fees are outside these invariants.

## Evidence and scope

Tests run the compiled vault and nested caller ELFs in LiteSVM with signature
verification enabled. Classic Token is LiteSVM's bundled executable program,
not a mocked transfer function. Most tests inject valid initial mint/token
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
| sequences | Deterministic and proptest action sequences with exact balance and immutable-state checks |

Adversarial state edits in tests (wrong stored decimals/bump, custody delegates,
Token-2022 owner) are defensive validation tests, not claims that those states
are reachable through this program. No live-cluster deployment or upgrade
revocation has been performed. ATA compatibility follows the ordinary classic
Token account interface; the real initialization test uses a regular account.

## Lean abstraction boundary

`SoloSplVault.lean` defines fixed configuration, balances, authenticated context,
creation/withdrawal/deposit/rejection steps and traces. It proves `immutable`,
`no_reinitialization`, `authorization`, `conservation`, `destination_confinement`,
`positive_transfer`, `mint_confinement`, and `trace_immutable`.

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
changes; these can alter the environment between modeled operations. This is
not a Rust-to-Lean, compiler, sBPF, SPL Token or Solana runtime refinement proof.
It does not prove availability or token economic value. Byte immutability follows
from fixed configuration in the model and is separately checked in runtime tests.

The audit rejects custom axioms and proof placeholders and allows only the standard
foundational axioms `propext`, `Classical.choice`, and `Quot.sound` in dependencies.

## Local verification result — 2026-12-20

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
