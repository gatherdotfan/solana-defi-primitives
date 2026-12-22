# Frontend integrity and remaining trust boundaries

Scope: web-only hardening; contracts unchanged. This is a source correspondence
review, not a new independent contract audit or deployed-bytecode verification.

## What the contracts enforce

- Native Solo Vault: creation fixes recipient, primary and optional backup.
  Withdrawal checks the stored recipient and signer, canonical vault and reserve.
  See `../solo-vault/program/src/lib.rs` CreateVault/Withdraw branches.
- Solo Loan: funding checks the complete stored terms, permitted lender and fixed
  revenue destination. Settlement uses stored repayment, borrower/lender and
  maturity; surplus goes to fixed recovery and rent to stored rent payer.
  See `../solo-loan/program/src/lib.rs` entry, exit and maintenance handlers and
  `../solo-loan/SPEC.md`. Canonical token accounts and mint are validated.
- These rules constrain calls to the correct program. They do not prevent an
  approved transaction invoking another program, adding a separate transfer, or
  creating a new vault/loan with malicious terms. Program upgrades remain a trust
  boundary while upgrade authority is retained.

## Web controls

The server serves an explicit built-file allowlist, same-origin RPC only, strict
CSP without third-party scripts or eval, security headers, bounded RPC resources,
redacted errors/logs and a devnet genesis guard. Provider credentials stay server
side. Origin checks are not user authentication or a substitute for edge quotas.

The client snapshots action fields, displayed review values and exact simulated
message bytes. It checks account/network/context changes before signing and
broadcast. The wallet integration compares returned message bytes with the
original, rejects changes to other signer slots, verifies the requested signature
with Solana Kit and preserves earlier signatures. Pending storage writes must
succeed before submission; malformed confirmation data keeps recovery pending.
These flows are covered by simulated-wallet browser tests, not a proof of UI-to-
contract refinement or acceptance of every wallet implementation. Browsers must
support Ed25519 verification; unsupported verification fails closed.
Wallet/provider labels are not
identity authentication. Client-side checks protect the legitimate application;
a compromised JavaScript bundle can remove those checks.

Generate a release manifest after a verified build:

```sh
npm run check
npm run test:browser
npm run release:manifest
node scripts/verify-release.mjs artifacts/release-manifest.json
```

Retain the manifest in a separately trusted CI/release store. The verifier checks
complete built-file inventory and exact hashes, including unexpected files. It
must run from trusted tooling against the deployment artifact. Replacing both
manifest and code defeats a local hash check. This is not a browser-side guarantee
and is not a cryptographic signature or proof of provenance.

## Public hosting gates

Require protected main/release approvals, least-privilege short-lived deployment
credentials, immutable image digests, independently retained release evidence,
rollback and deployment monitoring. No runtime third-party analytics/scripts.
Validate hosted content against the approved artifact from an independent check.
Limit who can change DNS, CloudFront, origins, secrets and deployment workflows.
These are requirements to configure and verify, not claims about existing AWS.

## Risks that remain

A compromised browser, extension, wallet, operating system, RPC provider or
release pipeline can mislead users. TLS and CSP cannot make malicious first-party
code trustworthy. A malicious site can request a valid but unintended transaction.
Creation is particularly sensitive because addresses and economics are chosen at
that point; there is no on-chain knowledge of what the human intended.

Before valuable transactions, independently inspect actual program, instructions,
amounts and destinations in a trusted wallet/transaction decoder; blind signing
cannot provide this assurance. Wallet support for readable custom instructions
must be validated per provider. A screenshot or summary from this same site is
not independent confirmation. Existing immutable destinations still matter, but
do not protect unrelated wallet assets from separately approved transfers.

Mainnet readiness is not established by local tests. Real-provider acceptance,
hosted controls and operational release configuration remain outstanding. No
contract modification, AWS deployment or authority change is included here.

## App Check and request direction

`connect-src 'self'` restricts the legitimate page's script API connections to
its own origin. Server-only RPC credentials never go into the bundle. This is
not a guarantee against browser extensions or malicious first-party code using
the permitted backend. Firebase App Check can be added to a custom AWS backend
as an abuse-reduction layer; it is not installed here and must not be presented
as transaction correctness or trusted-display attestation for the web app.

References: [CSP connect-src](https://developer.mozilla.org/en-US/docs/Web/HTTP/Reference/Headers/Content-Security-Policy/connect-src),
[custom backend App Check](https://firebase.google.com/docs/app-check/custom-resource-backend).
