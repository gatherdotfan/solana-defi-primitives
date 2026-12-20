# Recipient-owner confinement — state version 2

Verified on 2026-12-20 in the working tree based on
`9ecd8f978eed61a9513856049f1e69e69b580bd6` (`codex/solo-spl-vault`).
These changes are not a deployment. Only `solo-spl-vault/` was modified.

## Policy and compatibility

Creation records the recipient token account's owner. Withdrawal requires both
its fixed account address and the same token owner, returning custom error 21
(`RecipientOwnerMismatch`) before CPI on mismatch. Primary and optional backup
are subject to the same guard. Creation still needs no recipient-owner signature.

State is now 212 bytes, magic `SOLOSPL2`, version 2, with the original recipient
owner appended at offset 180. Existing instruction bytes, account lists, seeds,
and error codes 1–20 are unchanged. Version-1 state is rejected; no migration is
implemented. Do not upgrade a program containing funded version-1 vaults to this
binary. A separate version-2 deployment is necessary in that case.

This binds the token-owner field, not exclusive spending power. Recipient delegates,
close authorities, compromised owners and issuer freeze authority retain their
ordinary SPL capabilities. Changing ownership or closing the destination can
block withdrawals permanently if restoring the original owner/account is impossible.
Native `solo-vault` remains unchanged: its creation-only System-owner check is a
separate policy, with no SPL token-owner field to bind.

## Verification executed

From the repository root, with the Rustup Cargo proxy on PATH and `LAKE` selecting
the installed Lean 4.36.0 Lake binary:

```sh
solo-spl-vault/scripts/verify.sh
solo-spl-vault/scripts/local-validator.sh
```

Both commands exited 0. The final in-process gate was rerun after adding version-2
state-length boundary cases. Toolchains: host Rust 1.100.0; cargo-build-sbf 4.1.0,
platform-tools 1.54 / Rust 1.89.0; Lean 4.36.0; Agave test-validator 4.1.2.
The existing cdylib + rlib LTO limitation remains and was not suppressed.

- Both sBPF binaries rebuilt; formatting and Clippy `-D warnings` passed for all
  three crates and all targets.
- 33 tests passed against original SPL Token 3.5.0 and 33 against p-token, with
  neither failures nor ignored tests. Both Token binaries and the ATA fixture were
  hash checked by the existing verification script.
- Real SetAuthority followed by withdrawal is rejected after owner change and
  succeeds after restoration. Real close/recreate at the same address with a
  different owner is rejected; recreation with the original owner succeeds.
- Both primary and backup mismatch rejections check full tracked-account rollback.
  Legacy state, malformed owner separation and short/long version-2 layouts are
  rejected. Snapshot-injected cases are explicitly distinguished from real token
  instructions in test comments.
- Reproducible sequence campaigns now interleave owner changes/restoration with
  deposits, creation and withdrawals, preserving balance and immutable-byte checks.
- Lean builds and audits all 19 declared theorems with zero proof placeholders or
  custom axioms. The three new theorems prove recording the initial owner,
  confinement to that owner, and rejection of changed owners; they use no axioms.
  Existing step/trace configuration and byte immutability now include the owner.
- Local validator: 21 landed transactions, 13 successes and eight expected failed
  transactions. Owner mismatch rejects both authorities; SetAuthority + withdrawal
  fails at instruction 1 and rolls back both operations. Restoring the owner allows
  the primary's 40-token and backup's 60-token withdrawals. Final custody 0,
  recipient 100, donor 0; state bytes unchanged. The RPC executable bytes match
  the compiled vault ELF and pinned original Token ELF.

[Full verification output](../audit-evidence/recipient-owner-v2-verification.log)
and [local transaction results](../audit-evidence/recipient-owner-v2-local-validator.json)
are retained without keys or build artifacts. The disposable validator was stopped
and its ledger, CLI config and keys removed. Existing build/toolchain caches remain
ignored. No devnet/mainnet transactions or authority changes were made.

The Solana static checker reported three critical arbitrary-CPI alerts with one
shared fingerprint. All were verified false positives: InstructionView targets
are hardcoded SYSTEM or TOKEN constants; supplied program accounts are explicitly
matched against those constants and checked executable before CPI. The checker
accepted the documented dismissal and returned no remaining gating issues.

## Artifact identity

SHA-256:

```text
6e8c97b769008638818f745c572108afd585e3d3d08e37d08e4e61d3bedfe123  program/target/deploy/solo_spl_vault.so
41c11c31b820720d430ec84f338795eb9e5c283e97310704be60a58ed53f8af1  tests/cpi-caller/target/deploy/solo_spl_vault_cpi_caller.so
c7a4a893f550ab757aabe3384ae4734d15020d71aa6468410e2850b023f24d42  program/src/lib.rs
3e66f25593bba0fb51553ad3c09eac0a539c1b411f49b8376ec9c18890090d8c  spec-lean/SoloSplVault.lean
```

These are model proofs and empirical runtime tests, not Rust-to-Lean refinement,
compiler correctness, exhaustive state-space exploration, or public deployment
verification. Historical version-1 audit evidence does not certify this new binary.
