# External audit follow-up 1

Follow-up to the external report on commit
`af346a1dead9f871eb2e99e6fc929f9e74e50102`. Scope remains exclusively Solo Vault.

## Findings addressed

**SV-E01:** Added `tests/cpi-caller/`, a compiled, test-only Pinocchio caller, and
six tests in `tests/tests/nested_cpi.rs`:

| Test | Verified behavior |
|---|---|
| pda_primary_creates_and_withdraws_via_nested_cpi | PDA primary creates and withdraws to exact reserve |
| pda_backup_creates_with_primary_signature_and_withdraws_independently | Regular primary signature propagates; PDA backup can withdraw without primary |
| two_pda_authorities_require_both_at_creation_either_at_withdrawal | Both creation signatures required; either authority can withdraw |
| unsigned_cpi_cannot_create_or_withdraw_with_pda_authority | No signer seeds means MissingSignature, with unchanged state/balances |
| runtime_rejects_signer_and_writable_privilege_escalation | Runtime rejects escalation before Solo Vault dispatch; rollback verified |
| other_programs_signed_pda_is_not_an_authority | A different program's valid PDA signer, and disabled backup, are rejected |

Both caller and callee use freshly compiled sBPF. Signature verification remains
enabled. Logs assert Solo Vault depth 2 and System Allocate/Assign depth 3. Exact
balance changes, configuration and failure rollback are checked. The fixture
has no production authorization policy and must not be used to protect funds.
Its target ID and PDA roles are fixed test conventions, not deployment identities.

**SV-E04:** VERIFICATION.md now explicitly documents the production dual
`cdylib`/`rlib` setting, ineffective LTO despite `lto = true`, and the accepted
build warning. No binary-size or compute optimization claim is made. The
production crate structure and optimization settings were not changed.

**SV-E02 and SV-E03:** Retained as documented runtime-atomicity and formal-model
boundaries. This change does not claim failure injection between Allocate and
Assign, a full global-ledger state machine, or Rust/compiler refinement.

## Verification results

- Full `scripts/verify.sh`: passed, **33 named tests**.
- Six nested-CPI tests: passed.
- Default sequence campaigns: **4,800 operations across 48 cases**.
- Lean build and nine theorem axiom audits: passed.
- Host Clippy, all targets with warnings denied: passed.
- Static Solana linter on the caller fixture: no findings.
- Production source and Lean hashes match the audited commit.
- Vault V1 diff against the prior commit: empty.

The full verification script now builds and hashes both ELFs and selects their
freshly built paths explicitly. All three Cargo lockfiles are included.

SHA-256:

- Production ELF (unchanged):
  `b886c7194c18356a5c44306acb768251c96686edcd60d288d5089edb3cb5a0e1`
- Test caller ELF:
  `f629c9a71855bc08ca23047c10e8dad8d03899c8593b8bc2329eddec3ba4bd0b`

Evidence: [full verification](evidence/external-followup-verification.log),
[Clippy](evidence/external-followup-clippy.log).

These are implementer-run checks. The external auditor still needs to reproduce
them independently with working Rust/sBPF and Lean toolchains; inspecting these
logs is not equivalent to rerunning the checks. No deployment was performed.
