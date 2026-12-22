# Production readiness plan

Status: **devnet test app, not production-approved**. The public devnet RPC stays
in use. The three round-1 findings have implementation fixes and automated
regression coverage; that is one release gate, not a production certification.
Upgrade authority remains enabled until the owner explicitly requests otherwise.

## 1. Complete transaction and wallet acceptance testing

Implemented and locally verified: cross-tab Web Locks (including a two-tab
Chrome check), pending recovery, duplicate provider rejection, pre-signature
expiry checks, bounded RPC failures, production server headers and proxy,
self-hosted fonts, and local build/test gates. Chrome detects Phantom and
Solflare; Backpack was not detected. Actual extension signing remains pending
user wallet approvals. Discovery is not wallet acceptance testing.

The interface now uses DeFi Primitives platform branding with only Vault visible.
The updated dashboard and provider-styled wallet dialog were checked in Chrome.
The following checklist records the full release criteria, including work still
requiring a deployment host, real wallets, or external review.

- Exercise actual current Phantom, Solflare and Backpack extensions, recording
  browser/wallet versions and transaction signatures. Cover single-authority
  creation, two-wallet backup creation, either authority withdrawing, and wallet
  account switching. Existing mock tests do not satisfy this gate.
- Test rejected connection/signature prompts, disconnected backups, stale
  blockhashes during review/multiple signatures, partial signing failures, RPC
  timeouts/rate limits after broadcast, reloads, and recovery without duplicate
  transactions. Add browser integration tests for these flows.
- Test concurrent tabs explicitly and serialize financial operations across tabs;
  localStorage pending records alone are not an atomic multi-tab lock.
- Verify mobile/responsive flows and keyboard/screen-reader usability. Define
  which browsers and mobile wallet flows are supported instead of implying all.

Exit: a documented wallet/browser matrix passes, with no unexplained outcome or
automatic loss of recipient/backup configuration.

## 2. Harden application and deployment

- Keep exact address/amount confirmation and unmodified-message signing checks.
  Handle duplicate provider names without treating branding as authentication.
  Wallet Standard identity metadata cannot certify a genuine extension.
- Configure CSP, framing restrictions, referrer policy and other applicable
  security headers on the real host. Self-host fonts and audit external assets.
- Establish a deployment build with locked dependencies, CI checks, dependency
  updates and rollback procedures. Do not expose the Vite development server.
- Persist transaction outcomes with clear pending/confirmed/failed/expired
  states; define retention/privacy and handling of corrupt/unavailable storage.
  Current pending tracking stores public transaction metadata locally, not keys.
- Add appropriate error telemetry without private keys, signed transaction bytes,
  or unnecessary wallet/address collection. Define support and incident response.

## 3. Add the custom RPC when supplied

- Validate devnet genesis on the configured service; keep endpoint/network
  configuration explicit. Keep secret credentials server-side and untracked.
- Test timeout, rate-limit and confirmation consistency behavior. Bound retries;
  never rebuild and resend a financial operation merely because confirmation
  failed. Define RPC failover/consistency rules before implementing fallback.
- Treat RPC responses as trusted service data, not independent ledger proofs.
  A custom endpoint does not itself fix UI or transaction-state bugs.

## 4. Independent release review

- Have an independent reviewer audit the final web app and reproduce the new
  SBPF v3 artifact/deployment comparison. Track findings through regression
  tests and re-review, rather than treating passing tests as proof of safety.
- Pin the reviewed source, dependency lockfile, app build and contract artifact.
  Verify the deployed program ID and upgrade authority at release time.
- Keep devnet/mainnet configuration and wallet funding operationally separate.
  Mainnet deployment and revocation require separate explicit authorization.

Suggested order: finish gates 1–2 on devnet, integrate the custom RPC, then seek
independent review of the final candidate. Do not revoke authority merely to
declare the development app production-ready.
