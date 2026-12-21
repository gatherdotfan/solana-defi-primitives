# Roadmap

Planned improvements and known limitations. Entries are not implemented features
or release commitments; scope and delivery dates remain subject to design and
verification.

## 1. Solo Loan — recovery of unsupported token mints

**Status:** Backlog — design required.

**Current limitation:** Solo Loan does not provide recovery for arbitrary
unsupported token mints. Its token recovery paths support only the configured
USDC mint. Other tokens sent to program-controlled custody can become stranded.

**Goal:** Explore a permissionless way to recover accidentally deposited,
unsupported tokens to the fixed recovery treasury.

**Requirements to resolve before implementation:**

- Define eligible token programs, account types and mint extensions; do not
  promise universal recovery where issuer controls or token behavior prevent it.
- Preserve pledged collateral, pending repayments and every participant's
  entitlement. Recovery must not redirect funds owed under a loan.
- Keep the destination fixed, with no administrator, discretionary recipient
  override or configurable recovery authority.
- Specify account validation, destination-account creation and rent handling.
- Update the specification, proofs, runtime tests and independent review before
  release. Cover third-party deposits, protected balances and rejected recovery
  attempts.

**Release boundary:** This entry does not authorize changes to deployed V1.
Determine versioning and compatibility explicitly; permanently immutable
programs cannot gain this feature through an upgrade.

**Existing behavior:** Supported USDC surplus recovery was verified on devnet.
See [Solo Loan deployment evidence](solo-loan/deployments/DEVNET.md).
