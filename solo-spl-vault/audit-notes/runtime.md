# Independent runtime lane

Four additional tests in `tests/tests/audit_runtime.rs`, requiring
`AUDIT_CLASSIC_TOKEN_SO` set to an explicit classic SPL Token ELF. Root executes
these after building the pinned vault ELF; this lane does not claim execution
before those results arrive.

1. Actual PDA-owned ATA creation through executable ATA program, then dual-authority
vault creation, donor deposit, and backup full withdrawal.
2. Actual SPL SetAuthority changes recipient owner to primary after creation;
withdrawal still credits the fixed account. Actual owner transfer drains it and
CloseAccount removes it, after which withdrawal fails without custody/state changes.
The initial recipient owner is injected as a known test signer; transitions are real.
3. System prefund and malformed creation in one transaction roll back both state
prefunding and donor lamports (payer fees intentionally excluded).
4. Third-party authority occupies the canonical ID, original authority cannot replace
or withdraw, and occupying authority can only send to the original fixed recipient.

No source-level actionable custody bug identified in this lane. Recipient ownership
change acceptance (program/src/lib.rs:371 versus creation-only separation at 260–264)
and first-creator occupancy are explicitly documented risks (SPEC.md:141–150),
not authorization bypasses. Fixed destination address remains binding at 350–352.

Additional limits: recipient recreation at the same address is not included in this
lane; closure is exercised. Existing baseline tests cover regular InitializeAccount3,
freeze/thaw, multiple IDs and earlier-withdrawal rollback. Root must distinguish
baseline LiteSVM token implementation from explicitly loaded classic token ELF.
