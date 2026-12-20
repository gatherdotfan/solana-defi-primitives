# Recipient-owner v2 independent-audit follow-up

All three verification follow-ups are addressed. Production Rust and Lean source
are byte-for-byte identical to the externally reviewed recipient-owner v2 inputs.
No contract behavior or state layout changed in this follow-up.

## Findings resolved

- **L-01:** `scripts/verify.sh` now requires all 19 claimed theorem names, including
  all three owner-policy proofs, as well as a unique axiom report per declaration.
  A temporary control removed all three owner proofs and their reports: Lean
  successfully compiled the remaining 16 proofs, but the updated verification
  checker rejected the source with all three missing theorem names. The control
  directory was removed.
- **L-02:** Two permanent compiled-sBPF nested-CPI tests reject recipient ownership
  by primary PDA, backup PDA or vault PDA at creation; capture the original owner;
  execute a real SetAuthority change; require exact error 21 for either authenticated
  PDA; check all four tracked account snapshots and absence of Token invocation;
  restore the owner and withdraw through both roles, with Token executing at depth 3.
- **I-01:** Every rejected local-validator transaction immediately compares full
  vault, custody, recipient and donor account snapshots. Frozen custody explicitly
  requires instruction index 0 / custom error 10. The launcher rejects duplicate
  transaction signatures and requires confirmed/finalized status for all results.

## Executed verification

Both `scripts/verify.sh` and `scripts/local-validator.sh` exited 0 with the Rustup
Cargo proxy and installed Lean 4.36.0 Lake binary. Host Rust 1.100.0;
cargo-build-sbf 4.1.0, platform-tools 1.54 / Rust 1.89.0; Agave validator 4.1.2.

- Both sBPF builds, all three formatting/Clippy checks: passed.
- Original SPL Token 3.5.0: 35 tests passed; p-token: 35 passed. No failures or
  ignored tests. The nested-CPI suite now has eight tests per implementation.
- Lean: 19 theorem audits passed, no proof placeholders or custom axioms.
- Local validator: 21 distinct confirmed transactions, 13 successes and eight
  expected failures. Both restoration withdrawals and every stronger rollback
  assertion passed. Final raw-token balances: custody 0, recipient 100, donor 0.
- Negative theorem-removal control: correctly rejected by the updated gate.

[Verification log](../audit-evidence/recipient-owner-followup-verification.log)
and [validator results](../audit-evidence/recipient-owner-followup-validator.json)
contain the execution evidence. Disposable validator keys, ledger, configuration,
control directory and temporary logs were removed after stopping the validator.
Only public evidence is retained; ignored existing toolchains/build caches remain.

## Unchanged identities and boundaries

```text
6e8c97b769008638818f745c572108afd585e3d3d08e37d08e4e61d3bedfe123  solo_spl_vault.so
41c11c31b820720d430ec84f338795eb9e5c283e97310704be60a58ed53f8af1  solo_spl_vault_cpi_caller.so
c7a4a893f550ab757aabe3384ae4734d15020d71aa6468410e2850b023f24d42  program/src/lib.rs
3e66f25593bba0fb51553ad3c09eac0a539c1b411f49b8376ec9c18890090d8c  spec-lean/SoloSplVault.lean
```

The [initial v2 report](recipient-owner-v2.md) describes the implementation and
its original 66 test executions. This follow-up expands that to 70 executions;
it does not add formal refinement or exhaustive runtime guarantees. The LTO
limitation, external recipient permissions and issuer risks remain unchanged.

Version 2 still rejects version-1 state. Do not upgrade a deployment containing
funded version-1 vaults to this binary. No public deployment or upgrade-authority
change was performed. All changes are scoped to `solo-spl-vault/`.
