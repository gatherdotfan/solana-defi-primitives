# Audit round 1 remediation

Both findings are resolved in the local candidate. Production Rust, the Lean
model, and Vault V1 were not modified. No deployment or commit was performed.

## SV-A01 — resolved in client requirements

SPEC.md now requires the future client to fetch current recipient state and live
rent requirements, choose a sufficient first credit for an unfunded recipient
(or fund it separately), fund the vault's own reserve plus the withdrawal, and
simulate the transaction. Minimum balances must not be hardcoded. Transaction
fees are accounted for separately. This fixes the documentation/UX requirement;
it does not introduce a UI or change the contract's agreed recipient checks.

The existing audit regression was rerun: one-lamport first credit fails safely,
a rent-sized credit succeeds, and the rejected transaction preserves vault state
and balance. Runtime conditions remain explicit assumptions.

## SV-A02 — resolved in sequence fuzz oracle

For every successful action, the harness now checks:

- Deposit: exact donor debit and vault credit; recipient account and vault data
  unchanged.
- Creation: all three balances unchanged; recipient and donor accounts unchanged.
- Withdrawal: exact requested vault debit and recipient credit; donor unchanged.

Conservation, authorization outcomes, reserve, rollback and immutable-state
assertions remain in place. Expected balance arithmetic is independent of the
program's `balances` helper.

Both sequence tests now fail against the audit-only half-transfer binary at the
new exact-balance assertion. Deterministic reproduction: seed 20261220, case 0,
step 24, requested amount 43; the mutant credits 22 and is rejected. This is the
same class of mutant that passed the original sequence tests. It remains an
ignored artifact and is never selected by the normal verification script.

## Verification

- Full `scripts/verify.sh`: **passed**, 27 tests (14 runtime, five audit,
  six unit/property, two sequence tests).
- Default sequences: 4,800 operations across 48 cases.
- Lean build and nine printed theorem axiom audits: **passed**.
- Clippy `--all-targets -- -D warnings`: **passed**.
- Mutation check: **two expected failures**, both at the exact-balance oracle.
- `git diff --exit-code HEAD -- vault-v1`: **passed**.

Evidence: [full verification](evidence/remediation-verification.log),
[mutant rejection](evidence/remediation-mutant.log).

Production ELF SHA-256 remains
`b886c7194c18356a5c44306acb768251c96686edcd60d288d5089edb3cb5a0e1`.
The original audit's production-source and Lean hashes also remain unchanged.
The original report's broader review limitations still apply; this remediation
is not an independent external audit.

## Reproduction

Run `scripts/verify.sh` with the toolchain setup described in VERIFICATION.md.
For the negative control, from `solo-vault/`:

```sh
python3 audit/reproduce-mutation.py
NO_DNA=1 cargo build-sbf --manifest-path artifacts/audit-mutant/Cargo.toml -- --locked
PROPTEST_DISABLE_FAILURE_PERSISTENCE=1 PROPTEST_MAX_SHRINK_ITERS=0 \
SOLO_VAULT_SO="$PWD/artifacts/audit-mutant/target/deploy/solo_vault.so" \
  cargo test --locked --manifest-path tests/Cargo.toml --test sequences
```

The negative-control command must exit unsuccessfully with exact-balance
assertion failures. Failure persistence is disabled to avoid recording
intentionally broken-binary inputs as production regressions.
