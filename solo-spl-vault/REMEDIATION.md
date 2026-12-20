# Audit follow-up and disposition

> Historical version-1 record. Version 2 changes recipient-owner policy and state
> layout; see [recipient-owner-v2.md](audit-notes/recipient-owner-v2.md) and SPEC.md.


Local follow-up to the independent audit of c606994. Changes are in the detached
`solo-spl-vault-audit-c606994` worktree only, uncommitted and unpushed. No production
program or protected primitive was modified. The original audit/evidence is retained.

## Closed actionable items

| Item | Change | Evidence |
|---|---|---|
| I-01: actual Token executable identity ambiguous | New scripts/token-fixtures.py resolves locked LiteSVM 0.18.4 via Cargo metadata, checks fixed expected hashes and prints all Token/ATA identities. Harness loads explicit Token and ATA ELFs. verify.sh runs the complete suite once per implementation. Unexpected hashes fail closed. | audit-evidence/remediation-verification.log |
| Recipient recreation at same address untested | Added audit_recipient_recreation_same_address_new_owner: real System allocation and InitializeAccount3, real CloseAccount, failed withdrawal while closed, real reallocation/reinitialization at the identical key with a different owner, successful full withdrawal, unchanged vault state. | Same log; both implementations pass |
| Retain adversarial audit coverage | All four added audit test files are included by the normal verification gate. Every test now executes against both selected Token implementations. | 32 tests per implementation, 64 passing executions |
| Documentation clarity | VERIFICATION.md explains pinned matrix, explicit ELF environment and audit follow-up; AUDIT.md is marked as a historical report. | Local documentation diff |

## Verification

Command from the worktree root:

```bash
PATH="/opt/homebrew/opt/rustup/bin:$PATH" \
LAKE="/Users/haythem/Documents/projects/defi_primitives/solo-spl-vault/artifacts/toolchain/lean-4.36.0-darwin_aarch64/bin/lake" \
solo-spl-vault/scripts/verify.sh
```

Passed: both sBPF builds, all three formatting/Clippy gates with `-D warnings`,
32 tests against original SPL Token 3.5.0, the same 32 against p-token, Lean build,
and all eight axiom audits. No custom axioms or proof placeholders. Vault/caller
ELF hashes remain identical to c606994. This is a two-implementation compatibility
matrix, not a claim about every historical or future Token implementation.

The new lifecycle test uses a retained ordinary account keypair for recreation.
Its mint and initial custody state use the existing controlled fixtures; account
closure, reallocation, initialization and withdrawals execute real programs.
Observed behavior confirms the intended fixed-address contract: a recreated
recipient with a different owner receives funds at the same address.

## Explicit dispositions, not silently closed claims

- **Lean strengthening completed:** step/trace u64 bounds, trace conservation,
  ledger/state correspondence, explicit creation signer premises and an explicit
  180-byte model serialization with immutability are now proved (16 theorems).
  Rust/encoding refinement, executable decoding/check ordering, authenticated
  runtime inputs and actual SPL semantics remain unproved boundaries.
- **External design risks:** freezing, authority loss, recipient ownership/delegation,
  first-creator occupancy and unrecoverable unsolicited assets remain deliberate
  constraints. The relevant executed tests and SPEC.md explain the behavior.
  Removing these risks would change the approved immutable two-instruction design.
- **Deployment/network gates:** an isolated loopback local-validator lifecycle is
  now exercised, with the vault loaded in genesis. Public-cluster deployment and
  upgrade-authority revocation are still unperformed and unauthorized. Local genesis
  loading is not evidence of a deployed public program or its loader authority.
- **Exhaustiveness:** bounded sequence campaigns and the selected two Token ELFs
  do not establish exhaustive state-space exploration or universal compatibility.

All actionable findings from this audit and its concrete recipient-recreation
coverage gap are addressed locally. The exclusions above remain explicit; this
record does not claim that every possible security or verification limitation
has been eliminated.

## Additional requested follow-up

See [LOCAL_VALIDATOR.md](LOCAL_VALIDATOR.md) for local-runtime commands and evidence,
and [audit-notes/proof-strengthening.md](audit-notes/proof-strengthening.md) for the
new theorem statements and remaining formal boundaries. Earlier verification
counts above describe the prior remediation run; current evidence is recorded
separately so historical results are not overwritten.
