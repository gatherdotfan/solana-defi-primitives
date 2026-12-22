# DeFi Primitives web app

A devnet interface for [Solo Vault](../solo-vault/README.md) and
[Solo Loan](../solo-loan/README.md). Use test assets only. Deployed programs retain
upgrade authorities; this is not a production-approved or immutable service.

## What you can do

| Page                | Purpose                                                                                                      |
| ------------------- | ------------------------------------------------------------------------------------------------------------ |
| `/vaults`           | Find vaults for the connected wallet or look up a public address.                                            |
| `/vaults/new`       | Create a SOL vault with a fixed recipient and optional backup authority.                                     |
| `/vaults/<address>` | Inspect a vault, deposit SOL or withdraw to its fixed recipient.                                             |
| `/loans`            | Browse, filter and sort public offers.                                                                       |
| `/loans/mine`       | Find your offers, active loans and receipts.                                                                 |
| `/loans/new`        | Create a public or lender-restricted collateral-backed offer.                                                |
| `/loans/<address>`  | Review terms, fund, repay, settle or perform supported maintenance.                                          |
| `/verify`           | Compare deployed program bytes, inspect authority/source information and copy an independent review request. |

Loans support SOL and classic devnet USDC, including same-asset pairs. Interest
applies once over the full term. Funding charges the lender a separate 1% fee.
Squads proposal creation and execution are not available in this interface.
See the [Loan specification](../solo-loan/SPEC.md) for precise rules and limitations.

## Run locally

Use Node.js 24 LTS (minimum 22.12) and npm:

```sh
cd web-app
npm ci --ignore-scripts
npm run check
npm start
```

Open `http://127.0.0.1:4175` in a browser with a compatible Wallet Standard wallet.
Public-only RPC configuration and `npm run dev` support browsing but cannot prepare
a signing flow. To enable signing, configure a server-only Helius devnet `RPC_URL`
through your private environment. The built server uses fixed public Solana devnet
as an independent witness. Both providers must be available and agree on the
required network/transaction evidence. See [DEPLOYMENT.md](DEPLOYMENT.md).
Never place provider secrets in `VITE_*` variables or committed files.

The browser must support Ed25519 verification and Web Locks. Connect Phantom,
Solflare or Backpack in devnet mode. For two-authority vault creation, both wallets
must expose the selected accounts and approve their signatures. Either authority
can withdraw later; withdrawals always use the stored recipient.

Wallet changes invalidate stale reviews. Returning to the tab rechecks the active
provider; an authorized Phantom connection also uses its noninteractive trusted
connection check. An unavailable account does not fall back to another signer.
Real extension behavior and hardware/mobile wallets require separate acceptance
testing beyond the simulated browser suite.

## Transaction recovery

The app checks fresh state and the exact message before signing. It saves a pending
record before signed simulation or broadcast. Keep browser storage intact while
the outcome is unresolved; do not retry an uncertain transfer.

Both configured providers must corroborate finalized status before automatic
terminal resolution. Null, unavailable or conflicting responses leave the record
pending. Expiry requires corroborated lifetime, history and blockhash evidence;
older records without trusted lifetime metadata cannot auto-expire. Provider
agreement is not cryptographic proof and depends on independent honest sources.

Review full destinations and amounts in your wallet. Client checks cannot protect
against a compromised first-party bundle, browser or wallet. Program hash matching
establishes byte identity within its stated trust boundary, not contract safety.

## Tests and program verification

```sh
npm run check
npm run test:browser
npm run test:loan:devnet-readonly
```

The browser suite uses synthetic wallets/RPC and does not send real transactions.
The optional last command performs read-only devnet queries and simulation; it
requires network access. Local tests do not establish compatibility with every
installed extension or deployed environment.

A normal build compares live bytes with recorded release hashes. For an explicit
source rebuild, use `npm run build:verify` with the pinned compiler installations
and full repository history described in [LOAN-EVIDENCE.md](LOAN-EVIDENCE.md).
Run that build last when preparing a preview with reproduced-source evidence.

For a manual no-wallet cross-tab lock check, run Vite and open
`/tests/coordination.html` in two tabs. Hold the lock in one tab and confirm the
other cannot acquire it until released. This developer fixture is not shipped
by the production server.

## Optional database index

[CHAIN-INDEX.md](CHAIN-INDEX.md) covers PostgreSQL setup, roles, migrations,
finalized indexing, authenticated webhook hints, reconciliation and recovery.
Indexed loan and vault lists, filters, counts and history use the database without
per-page RPC calls. The worker's RPC traffic is separate. Details and actions still
refresh on-chain data; the index never determines transaction authority.

## Hosting and releases

Use the Node server, not Vite preview or a bare `dist/` upload. Read
[DEPLOYMENT.md](DEPLOYMENT.md) for origins, provider configuration, ingress,
resource limits and privacy, and [RELEASE-PROTECTION.md](RELEASE-PROTECTION.md)
for the owner-approved release procedure. No AWS deployment is configured.
