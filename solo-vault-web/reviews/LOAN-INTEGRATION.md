# Solo Loan web integration review

Baseline: `6a80c70b1b2114311aba5993ff42a245f2fb14a5`. Scope: Loan web-client
modules, shared transaction entry points, server RPC restrictions and regression
coverage. No contract, deployment configuration or authority changes.

## Result

Automated integration checks passed. Real extension signing and live browser
transaction acceptance remain pending the user's return. Do not treat this
review as production or mainnet approval. Do not merge until the requested
real-wallet acceptance gate is completed or the user explicitly changes it.

## Fixed review finding

The pre-sign Loan refresh checked stored loan state and lifecycle eligibility
but skipped a fresh maintenance balance calculation and repayment fallback
selection. A change while the review dialog was open could leave a stale
surplus estimate or request signing an obsolete fallback/account-creation plan.
Existing contract checks still governed execution; this was a client review
consistency gap, not evidence of unauthorized contract withdrawal.

The client now rebuilds and compares the reviewed plan immediately before
requesting a signature, including wallet, maintenance amount/destination/source,
fallback selection, account-rent estimate, instruction bytes, account roles and
program IDs. Changes require a fresh review. On-chain races remain possible
after this check; simulation and contract checks remain necessary.

Unit and browser regressions cover changing surplus and restoring the lender
account while review is open; no transaction is submitted from the stale review.

## Verification

- 57 client tests and 10 server tests passed.
- Formatting and production TypeScript/Vite build passed.
- Desktop/mobile browser journey passed with simulated wallets and RPC.
- Existing wallet rejection, reconnection, switching, stale terms, pending
  confirmation after reload, duplicate-submit coordination, fallback/delivery
  and vault regressions passed.
- Four unsigned live devnet create simulations passed through the production
  same-origin proxy, one per SOL/USDC pair. Public discovery and finalized
  receipt-history reconstruction passed. No keys, signatures or submissions
  were used in these live checks.

Reproduce automated checks from `solo-vault-web/`:

```sh
npm ci
npm run check
npm run test:browser
```

For read-only live checks, serve the production build in another terminal:

```sh
PORT=4176 npm start
LOAN_WEB_ORIGIN=http://127.0.0.1:4176 npm run test:loan:devnet-readonly
```

The live script uses the existing public devnet deployer address for unsigned
simulation; it needs sufficient on-chain balances but never loads its key.
The fixed historical receipt and public RPC availability are external test
dependencies. No custom RPC was introduced.

## Remaining acceptance gate

Record provider/version, network, participating public addresses, transaction
signatures and expected/observed balances for these real-wallet UI checks:

- Phantom and Solflare: connect, devnet signing, rejection, switching during
  review, reload/reconnection and uncertain-confirmation recovery. Both were
  detected in the user's browser; neither was used to sign in this review.
- Backpack: install/setup or explicitly defer support acceptance. Not detected
  in the current browser. Simulated-provider tests are not extension validation.
- All four pairs: create, restricted/public funding, repay and detail-page
  navigation; verify full addresses, decimals, fees, rent and receipts.
- Cancel, expire, default claim, rent refunds and custody cleanup.
- Wrong-owner USDC fallback and restored-account delivery using isolated test
  participants only; never change an existing user's token-account authority.
- Third-party supported USDC surplus recovery with collateral preservation,
  fixed treasury destination and failure rollback.

The contract's earlier live devnet tests are separate evidence and do not
substitute for these wallet/UI journeys. Squads UI, robust long-term history
indexing, custom RPC/hosting and final mainnet release review remain outside
this scoped pass. Unsupported-token recovery remains a roadmap item.

## Acceptance follow-up: actionable funding errors

A real-wallet funding attempt exposed a missing lender USDC balance. The v1
resource-estimation simulation failed inside `prepare()`, before the Loan-specific
error presentation, so the page displayed raw program logs.

The client now checks required USDC against the connected wallet's canonical
account before simulation. It reports required amount, current balance and
shortfall, includes the origination fee for funding, and confirms nothing was
sent. Both v1 preparation failures and final simulation failures use the same
plain-language Loan message. Transport errors are not mislabeled as balance
failures. Creation, funding and repayment use their respective token debit.

Validation: 59 client tests, 10 server tests and production build passed.
Browser coverage includes insufficient USDC with no signing request, then the
funded path, simulation rejection, wallet rejection and existing Loan/Vault flows.
Contract code and account authority rules are unchanged.

## Interest-form integration review

Independently reviewed `d83158c6918a6bfe9e27cd5bc817ea473e40c10a`, which contains
all fixes through `70b90f2`. Scope was the full-term percentage calculation,
linked asset selection, custom/quick timing controls, status presentation and
preservation of existing-loan behavior. No blocking issue was identified in
this pass. Exact basis-point parsing, integer ceiling rounding, overflow and
zero-interest checks passed. The wire repayment remains an exact u64 amount;
existing discounted loans remain readable and actionable.

Independently reran 63 client tests, 10 server tests, formatting, production
build and the desktop/mobile browser journey with simulated wallets. These
checks do not establish new real-wallet acceptance of the changed creation form.

User-driven real devnet acceptance already independently checked on-chain:

- `49snyqFGVpgUyXhXaty8RxH463jFp1SVnvh3fhBin4Kd`: SOL principal / USDC
  collateral. Create, funding (including treasury fee), repayment, state-rent
  refund and empty collateral-account closure completed successfully.
- `8YXbmFuovd8Pm9tiCxMiUt2fasn7zTpuUtJjMcj8Wqki`: USDC principal / SOL
  collateral. Create, funding (including treasury fee) and repayment completed.
  State-rent refund was still pending at the last verification.

These journeys were reported by the user as UI actions and confirmed by ledger
state and balance deltas. Wallet provider/version was not recorded; do not mark
all provider acceptance complete. Same-asset pairs, other exit paths and the
remaining real-wallet matrix remain outstanding. Main remains unmerged.
