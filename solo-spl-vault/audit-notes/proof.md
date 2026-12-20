# Independent Lean / workflow / nested-CPI review

Pinned c606994. No production changes. Root executes the full gate and new test.

## Findings

No actionable production defect identified in this lane. Formal results are
conditional model results, not a proof of the compiled program. This limitation
is explicitly acknowledged in VERIFICATION.md and is not classified as a bug.

## Formal assessment

- Config (Lean 5–14) represents all mutable-relevant configuration but not magic,
  version or encoded bytes. `immutable`/`trace_immutable` (61–67,124–128) preserve
  Config; runtime tests, not these proofs, check byte equality.
- `runtimeValid` and `creationValid` (27–32) are opaque context propositions.
  Canonical seeds, ownership, rent, clean custody, exact ABI and creation signatures
  are assumptions, not formally established checks. In particular creation's
  backup signature policy cannot be derived independently from the model.
- Authorization (75–81) is meaningful within the transition relation: only its
  withdrawal constructor can decrease vault tokens, and that constructor requires
  an authenticated enabled signer. Authentication itself remains external.
- Conservation (83–89) includes donor-funded deposits and explicit subtraction
  availability. Positive transfer uses both positivity and availability.
- Mint confinement (116–119) extracts equality premises. This does not establish
  that actual SPL accounts hold the claimed mint or that TransferChecked is called
  with those accounts.
- Destination confinement (91–105) defines a separate ledger update and proves no
  non-recipient credit. The ledger parameter is arbitrary and is not related to
  `s`/`t` balances. It proves the declared update's shape, not an implementation
  refinement or even a separate ledger/state correspondence theorem. This is a
  useful optional strengthening opportunity, not contrary to the documented scope.
- State balances are Nat without a global u64 well-formedness invariant. The relation
  bounds deposit destination and withdrawal destination, but can include impossible
  initial balances. Proven properties still hold on this overapproximation.
- No custom axioms or proof placeholders occur in the reviewed source. Root must
  confirm the actual Lean build and printed dependency audit.

## Workflow and runtime observations

verify.sh uses locked dependencies, builds fresh vault/caller ELFs, fails on
Clippy/format/test/Lean failures, and accepts only standard foundational axiom
names (lines 6–33). It prints hashes, not a comparison against prior hashes;
build reproducibility is not itself proven. The bundled Token program comes from
LiteSVM rather than a separately built/pinned deployed Token ELF. Runtime, Token,
and loader correctness remain external boundaries.

Existing nested CPI tests execute System and Token depth-3 calls, require each
enabled PDA signature at creation, test either authority independently, and reject
unsigned/escalated/unrelated-program signers. The test-only caller intentionally
lets anyone invoke its signing policy; it is not a production authority example.

Added `tests/tests/audit_cpi.rs`: an authenticated nested primary PDA attempts to
redirect the full balance to the donor's otherwise valid same-mint token account.
It must fail InvalidRecipient before invoking Token, preserving state/custody/
recipient/donor; a subsequent valid withdrawal must execute Token at depth 3 and
transfer all funds. Execute with the root-built ELFs and:

```
cargo test --locked --manifest-path tests/Cargo.toml --test audit_cpi
```
