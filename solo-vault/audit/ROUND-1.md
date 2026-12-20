# Solo Vault — internal audit round 1

**Current status: both findings resolved.** See [remediation and verification](REMEDIATION-1.md).
The findings and reproduction results below describe the original audit snapshot.

Date: 2026-12-20. Reviewer: the implementing assistant, not an independent auditor.
Scope: one review of the Pinocchio program, ABI/spec, test harness, Lean model,
and verification gate. No production program fixes were made during this audit.
No deployment or real funds were used. Vault V1 was not modified.

## Result

No exploitable fund-redirection, authorization-bypass, reserve-drain,
reinitialization or arithmetic bug was identified in the reviewed program.
This is a bounded review result, not a guarantee of absence of bugs.

The original audit identified two low-severity findings, both outside the production instruction
implementation. Five additional compiled-binary audit regression tests passed.
The full gate passes 27 tests, with the original 4,800 default sequence operations,
and the Lean build/axiom checks. The production ELF is unchanged.

| ID | Severity | Finding | Status |
|---|---|---|---|
| SV-A01 | Low, client guidance | Tiny first withdrawal to an unfunded recipient fails rent checks | Resolved; see REMEDIATION-1.md |
| SV-A02 | Low, verification | Sequence fuzzing does not assert exact withdrawal amounts | Resolved; see REMEDIATION-1.md |

## Reviewed snapshot

Git base `a83169b`, branch `codex/solo-vault`. Implementation files remain
uncommitted, so the base revision does not identify their contents. SHA-256:

| Artifact | Hash |
|---|---|
| program/src/lib.rs | `a39303730473acfdf9bfc048688e2bd45aa2a14052a9b86e657a7090f5b6ccbd` |
| spec-lean/SoloVault.lean | `1c7261314c046cdd90b8537e6dfdb137297d425f19ef376ed2bbb58c1dcab3e7` |
| production solo_vault.so | `b886c7194c18356a5c44306acb768251c96686edcd60d288d5089edb3cb5a0e1` |

## SV-A01 — first-credit rent requirement missing from client guidance

Location: `SPEC.md`, Client requirements; `VERIFICATION.md`, client assumptions.

Creation checks the recipient's owner/data/executable attributes but intentionally
does not require an existing balance. A previously unfunded recipient therefore
passes creation. A positive withdrawal can satisfy every vault check yet leave
that recipient below its required initial rent balance, causing runtime rejection
of the transaction. Existing fixtures always funded the recipient with 1,000,000
lamports, hiding this onboarding edge case.

Reproduction: `fresh_recipient_requires_rent_sized_first_credit` in
`tests/tests/audit_round1.rs` creates a dual-authority vault pointing to an
unfunded recipient, then has the backup request one lamport. The transaction
fails with `InsufficientFundsForRent`; vault balance/state remain unchanged.
A withdrawal of 329,600 lamports, the empty-account reserve reported by the tested
runtime, succeeds and leaves the vault at its own reserve. **329,600 is an
observed test value, not a constant clients should hardcode.**

Impact: a user following the small-test recommendation can encounter an
unexplained failure and pay transaction fees. No loss or permanent lockup was
observed. The fix belongs in client guidance/UX: query the live recipient and
rent requirements, choose a sufficient first credit (or fund the recipient
separately), and leave enough in the vault for both reserves. A nonzero amount
alone does not guarantee a transaction can succeed. Preserve the agreed
creation-only recipient checks; no new recipient signature is needed.

Evidence: [five audit checks](evidence/round1-tests.log). Runtime enforcement was
also inspected in the installed LiteSVM 0.18.4 `src/utils/rent.rs`,
`transition_allowed`; the upstream [LiteSVM source](https://github.com/LiteSVM/litesvm/blob/HEAD/crates/litesvm/src/utils/rent.rs)
provides context, while the pinned local test is the evidence for this finding.

## SV-A02 — fuzz conservation permits incorrect transfer magnitude

Location: `tests/tests/sequences.rs`, post-operation checks (around lines 94–115).

The sequence harness checks outcome, conservation, reserve, unchanged authorities,
rollback, and configuration immutability. It does not assert that a successful
withdrawal debits and credits exactly the requested amount.

Reproduction: a separate audit-only binary retained the original admission
checks but changed the final balance result from `(v-amount, r+amount)` to
`(v-amount+floor(amount/2), r+amount-floor(amount/2))`. This transfers
`ceil(amount/2)`. Both sequence tests passed against that binary. The existing
`lifecycle_and_backup` runtime test failed, demonstrating that this is a gap in
the fuzz oracle, not a total absence of exact-amount testing or a production bug.

Impact: randomized sequences cannot independently detect this class of semantic
regression. Conservation alone is weaker than exact withdrawal semantics.
Recommended fix: for each successful withdrawal, assert both exact deltas and
unchanged donor; for deposits assert exact donor/vault deltas and unchanged
recipient; for creation assert unchanged balances. Keep the existing conservation
checks as complementary properties.

Evidence: [mutant fuzz passes](evidence/mutant-sequences.log),
[mutant lifecycle fails](evidence/mutant-lifecycle.log).

Reproduce from `solo-vault/`:

```sh
python3 audit/reproduce-mutation.py
NO_DNA=1 cargo build-sbf --manifest-path artifacts/audit-mutant/Cargo.toml -- --locked
SOLO_VAULT_SO="$PWD/artifacts/audit-mutant/target/deploy/solo_vault.so" \
  cargo test --locked --manifest-path tests/Cargo.toml --test sequences
SOLO_VAULT_SO="$PWD/artifacts/audit-mutant/target/deploy/solo_vault.so" \
  cargo test --locked --manifest-path tests/Cargo.toml --test runtime lifecycle_and_backup
```

At the original audit snapshot: fuzz succeeds; lifecycle fails. After remediation,
both fail as expected; see REMEDIATION-1.md. Do not deploy the intentionally broken
binary. `scripts/verify.sh` explicitly selects the real production artifact.

## Confirmed design risks, not newly discovered bugs

- **First creator wins.** Anyone can create an unused (recipient, ID) with their
  own authority because recipient consent is intentionally absent. The audit
  test reproduced creation by a stranger, rejection of the intended primary,
  and withdrawal by the stranger only to the fixed recipient. Redirection was
  rejected. This matches the warning already in SPEC.md. Clients must inspect
  existing configuration before funding and prefer atomic prefund+create.
  A separate earlier prefund can be claimed before the intended creation.
- Optional backup signs creation and can independently withdraw; it cannot
  redirect funds. Losing both operational keys or recipient control still has
  no recovery path.
- Recipient ownership/data checks only at creation and runtime-dependent
  withdrawal liveness are deliberate. No on-curve test or recipient signature
  is promised. Addresses must be verified off-chain.
- Deployed immutability depends on revoking loader upgrade authority and
  verifying the deployed binary, not merely having two instructions.

## Review coverage and limitations

Reviewed exact decoding, state offsets, enabled/disabled backup encoding,
account count/alias/privilege checks, System target validation, canonical PDA
checks (without cryptographic analysis), pre-CPI validation, Allocate+Assign
ordering, rollback, checked arithmetic and immutable state writes.

New runtime tests cover unfunded recipient onboarding, first-creator behavior,
primary/backup doubling as the fee payer, all three withdrawal account-alias
pairs, and wrong-recipient rejection with a valid backup signature.

Lean review confirms the six properties are model theorems with explicitly
abstract runtime/PDA/metadata predicates. There is no compiler or Rust-to-model
refinement proof. `withdrawalLedger` is a defined modeled effect, not a verified
Solana account interpreter. Context consistency and runtime validity remain
assumptions. The proof checker passes; no custom axiom or `sorry` was found.

Limits to emphasize to the external auditor: this round did not add a nested-CPI
caller fixture for PDA authorities, inject a failure specifically between the
two System CPIs, test a real validator, or verify a deployment. Existing tests
cover both CPIs and transaction rollback after successful initialization, which
is a narrower claim. No independent review, formal Rust refinement, or exhaustive
state exploration is implied.

## Changes made by this round

Added `tests/tests/audit_round1.rs`, this report, evidence logs, and the isolated
mutation-reproduction script. Production source, its ELF, the existing fuzz
oracle, SPEC.md, and Lean proofs were left unchanged so findings can be reviewed
against the exact snapshot. No commits or publication were performed.
