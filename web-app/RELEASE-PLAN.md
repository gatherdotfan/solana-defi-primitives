# Solo Loan web release plan

Owner: coordinating engineering session. Updated 2026-12-21.

## Latest integration status

The candidate now includes UX commit `15548af` and all prior review fixes.
See [the current integration review](reviews/TRANSACTION-CONTINUITY.md) for
verification, completed real-wallet journeys and remaining release work.
The baseline status and matrix below are historical. The four repayment pairs,
restricted funding, cancellation, expiry, default and cleanup have now been tested
through real wallets. Acceptance of the newly changed UX remains distinct.
Local Helius configuration is now in use; AWS deployment remains deferred.

## Original release candidate

Use `codex/loan-web-review`, including reviewed implementation `68fd72e`.
It contains the UX integration `6a80c70` and the transaction-review fixes.
Do not merge `6a80c70` separately or omit the review fixes. Current main is
`0c15d57` and is already an ancestor of the candidate.

This plan targets a devnet web release. Mainnet and permanent authority
revocation are separate decisions. A Git merge does not authorize deployment.

## Current status

| Work                                                   | Status                      | Evidence / next action                                                       |
| ------------------------------------------------------ | --------------------------- | ---------------------------------------------------------------------------- |
| Loan contract devnet deployment and SOL/USDC lifecycle | Complete                    | `../solo-loan/deployments/DEVNET.md`                                         |
| Third-party supported USDC recovery                    | Complete on devnet          | Active collateral and terminal receipt checks in deployment evidence         |
| Loan web implementation and review fixes               | Complete on candidate       | `reviews/LOAN-INTEGRATION.md`                                                |
| Automated client, server, build and browser checks     | Passed at 68fd72e           | 57 client, 10 server, production build and simulated-wallet browser journey  |
| Live client read-only checks                           | Passed at 68fd72e           | Four unsigned create simulations, discovery and finalized receipt history    |
| Real extension signing and UI transaction submission   | Pending user availability   | Coordinator prepares/runs journey; user handles wallet unlocks and approvals |
| Merge and push to main                                 | Pending acceptance          | Coordinator merges the full reviewed candidate after gate passes             |
| AWS deployment and extensive hosting hardening         | Deferred until user returns | Prepare and review infrastructure before provisioning; custom RPC pending    |

## Next execution sequence

1. Recreate an isolated checkout of this candidate and run `npm ci`,
   `npm run check` and `npm run test:browser` if the candidate changes.
2. Serve the production build on a separate local port. Run the existing
   `test:loan:devnet-readonly` check and prepare small, isolated test balances.
3. Lead real-wallet acceptance using the matrix below. Persist transaction
   signatures before retries; reconcile uncertain submissions first.
4. Fix observed issues, rerun affected checks and record exact revisions and
   evidence. Do not equate scripted signing or wallet doubles with extension
   acceptance.
5. Verify the integration diff against current main is confined to the web
   app, excludes keys/artifacts and preserves unrelated work. Merge and push
   without another routine permission request once acceptance passes.
6. In the separately authorized AWS phase, configure HTTPS, private RPC access,
   least-privilege deployment credentials, security headers, request limits,
   observability, alerts and a tested rollback path. Run deployed acceptance
   before opening access. No AWS resources are provisioned by this plan.
7. Clean only this session's temporary files and processes. Sweep test balances
   and verify empty accounts before deleting any test keys.

## Real-wallet acceptance matrix

| Scenario               | Required evidence                                                                               | Status                      |
| ---------------------- | ----------------------------------------------------------------------------------------------- | --------------------------- |
| Phantom and Solflare   | Connect, sign/reject, account switch during review, reconnect after refresh                     | Pending                     |
| Backpack               | Detect and test installed extension; otherwise keep provider acceptance explicitly incomplete   | Pending                     |
| Four asset pairs       | Create, fund, repay; exact deltas, fees, rent, details navigation and receipts                  | Pending through UI          |
| Restricted offer       | Permitted lender succeeds; other wallet cannot fund                                             | Pending through UI          |
| Time-dependent exits   | Cancellation, expiry and default claim                                                          | Pending through UI          |
| USDC fallback          | Wrong-owner fallback, restored canonical account delivery, frozen-account failure handling      | Pending through UI          |
| Maintenance            | Surplus to fixed treasury, pledged/pending balances protected, refunds and closure              | Pending through UI          |
| Transaction resilience | Rejection, expired review, RPC interruption, duplicate click, reload and uncertain confirmation | Pending with real extension |

Use controlled test identities for ownership changes. Never alter an existing
user's token-account authority to manufacture a fallback case. Record wallet
versions, public addresses, signatures, expected/observed balances and cleanup.

## User participation and boundaries

The coordinator owns preparation, code fixes, test execution, evidence, Git
integration and cleanup. User participation is limited to wallet unlocks and
approvals, provider setup if needed, and later AWS/RPC configuration choices.
Do not repeatedly ask the user to dispatch routine engineering work.

Known limitations remain explicit: Squads UI is unavailable; receipt terms
depend on accessible finalized history; unsupported-token recovery is a
roadmap item; model-level Lean proofs are not Rust-to-Lean refinement. These
are not silently converted into newly agreed deployment requirements.

No contract changes, redeployments or authority changes are part of this web
release. Upgrade authority remains retained until separately authorized.
