# DeFi Primitives web app

DeFi Primitives provides wallet-based access to Solo Vault and Solo Loan V1 on Solana devnet.

Solo Vault works with native SOL.
It creates vaults, deposits SOL, and withdraws exact amounts to the stored
recipient. Optional backup authorities are supported: connect both wallets
before creation, select the backup account, and approve both signatures.
Either authority can withdraw later. The recipient does not sign creation.

## Pages and interaction design

The earlier screen repeated the vault heading, put an address field ahead of
wallet discovery, and showed deposit and withdrawal forms together. Its tabs
lost the selected screen on reload. Each task now has a URL.

| Page                       | What happens                                                                                                                                       |
| -------------------------- | -------------------------------------------------------------------------------------------------------------------------------------------------- |
| `/`                        | Introduces devnet vaults and peer-to-peer lending. No wallet connection is required.                                                               |
| `/vaults`                  | My vaults finds the connected wallet’s primary, backup and recipient roles automatically. Each row opens the vault.                                |
| `/vaults?wallet=<address>` | Public lookup is read-only. The address appears in history and never selects a signer.                                                             |
| `/verify`                  | Check each devnet program against [release evidence](LOAN-EVIDENCE.md) and copy a request for independent review.                                  |
| `/loans`                   | Browse open, public offers without connecting.                                                                                                     |
| `/loans/mine`              | Find live loans and receipts as borrower or lender.                                                                                                |
| `/loans/new`               | Create a public or restricted offer.                                                                                                               |
| `/loans/<address>`         | Review full terms, fund, settle, share the URL or inspect a receipt.                                                                               |
| `/vaults/new`              | Choose the primary wallet, fixed recipient, initial deposit and optional backup. The app generates the ID.                                         |
| `/vaults/<address>`        | Inspect available SOL and the fixed recipient. Choose Deposit or Withdraw. Technical details include the full vault address, ID, bump and program. |

Existing `/?wallet=<address>` bookmarks open the corresponding public lookup under `/vaults`.
The browser history keeps page changes in the current wallet session. Reloading
retains the page and any pending record. It also remembers the selected wallet
provider and public account address in localStorage. On reload, the app restores
that exact account only if the wallet exposes it with devnet signing support.
If necessary it requests Wallet Standard `connect({ silent: true })`; it never
retries interactively. Locked or revoked wallets may require manual reconnection.
Silent behavior is provider-dependent, as described in the
[Wallet Standard connect interface](https://github.com/wallet-standard/wallet-standard/blob/master/packages/core/features/src/connect.ts).
Disconnect clears the selection and prevents restoration, including in other
open tabs. No keys, signatures or transaction approvals are saved in this
selection record. Transaction approval is still required. Additional wallets and
an unfinished creation form's backup selection are not restored automatically.
Public lookup URLs remain read-only during restoration.

Choosing a provider switches the active wallet. In vault setup, **Connect another wallet**
adds a backup candidate and keeps the primary active. Account changes from the active
provider update the current page and cancel stale reviews. When several accounts
are authorized, choose one in **Manage wallets**. Reordering those accounts does
not change your selection.

Returning to the tab rechecks the accounts exposed by Wallet Standard. For
an active Phantom connection, the app also checks the existing site authorization
with [Phantom’s trusted connection option](https://docs.phantom.com/solana/establishing-a-connection)
once the extension and Wallet Standard have shared a matching public address.
The app groups repeated focus events, waits for the check before signing and
never retries interactively. A rejected or timed-out check clears the stale
signer. Use **Reconnect Phantom** to authorize the selected account if needed.
The extension must expose the account for devnet signing through Wallet Standard.
Other providers rely on Wallet Standard notifications and the accounts they
expose when the page regains focus.
An unavailable active account never falls back to another connected provider.
Public wallet and vault lookups are available under **Look up a public address**.
Discovery validates the owner, layout, canonical address and wallet role of each
result from the filtered devnet queries. An unavailable RPC presents a retry.

The vault creation estimate excludes fees until simulation. Review uses the fee from
the [simulation response](https://solana.com/developers/docs/rpc/http/simulatetransaction)
when available. Missing fees are labeled unavailable and no fee-inclusive
total is shown. Compare the full addresses and final fee in the wallet.
Confirmed creation replaces the form in history with My vaults. The confirmation
links directly to the new vault even if discovery fails or lags.

**Devnet only. Upgrade authority remains enabled.** This is a developer test
deployment, not an immutable production release. The app never reads the
repository's wallet key files and never asks for a seed phrase or private key.

## Solo Loan V1

[Devnet deployment](../solo-loan/deployments/DEVNET.md) · [Wire specification](../solo-loan/SPEC.md)

The app uses program `62DQiA9GMgbBFTztCxdq82szSbdyUzy8skaaABa4fqFV`
and classic six-decimal devnet USDC `4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU`.
Anyone can browse without connecting. Wallet signing is supported. Squads proposal creation and execution are unavailable.

- Select **Create loan**, and enter the amount to borrow and collateral. Choosing SOL switches the other asset to USDC and vice versa. Select **Use the same asset for both** for SOL/SOL or USDC/USDC.
- Set full-term interest (0% or higher, up to two decimals). Interest rounds up to the smallest principal unit. The offer stores the exact repayment, so existing loans retain their terms.
- Pick a repayment period starting at funding and an offer expiry. Custom dates use your local time zone and the review shows UTC. Restricted offers are accessible by link and remain visible on-chain. Only the chosen lender can fund one.
- Creation locks collateral. Before the deadline the borrower may cancel or a lender can fund. Funding binds the complete original terms, starts the clock and charges the lender the principal plus a separately rounded-up 1% fee. After the deadline, anyone may return an unfunded pledge to the borrower.
- Before maturity a payer other than the lender may repay in full to release collateral to the borrower. At or after maturity anyone can submit settlement to the lender. There is no automatic liquidation.
- For a reassigned, initialized and unfrozen lender USDC account only, review shows the repayment custody account and sole final destination. After restoration, submit delivery from the receipt. Frozen or invalid accounts can prevent settlement.
- **Recovery and maintenance** previews each fixed destination. Extra deposits never change obligations. Supported surplus goes only to the recovery treasury. There is no recovery guarantee for other tokens. State refunds and eligible empty custody account rent go to the original rent payer, while the permanent receipt retains rent.
- The UI displays confirmed snapshots. Refresh to update deadlines and balances. Signing uses the devnet Clock, fresh state, idempotent canonical token account preparation, simulation and a shared cross-tab lock. Review includes estimated rent and network fees. Check a pending signature before submitting another transaction.
- Receipt details search up to 50 recent finalized signatures and inspect up to eight of the oldest successful transactions in that window. Only a matching top-level creation supplies original terms. Missing history, CPI creation or rate limits can leave terms unavailable. Activation and maturity are not inferred from receipt timestamps.

`src/loan-wire.ts` defines the ABI, fixed identities and checked integer amounts.
`src/loan-data.ts` handles discovery, account checks, maintenance and transaction planning.
`src/loan-screen.ts` renders the pages and supplies the shared wallet review flow with loan details.

## Run

Use Node.js 22.12 or newer and npm:

```sh
cd solo-vault-web
npm ci
npm run dev
```

Open the localhost URL printed by Vite in your regular browser with Phantom,
Solflare or Backpack installed. Enable Solana devnet in the wallet and fund it
with devnet SOL. Open **Vaults**, choose **Connect wallet** and approve the connection. Select **Create vault**
to enter the recipient and deposit, then choose **Review creation**. The ChatGPT in-app
browser does not share extensions from Chrome/Brave/Firefox; use the browser
where your wallet is installed. Undetected wallets show official download links.
The dev server binds to loopback. Both the development and production app use
same-origin `/rpc`; the production server keeps upstream configuration and any
future credentials server-side. The current upstream is public Solana devnet.
No API key or environment file is required. Public RPC rate limits may require
retrying later. This app has not been publicly hosted.

```sh
npm test
npm run build
```

The deployed Solo Vault program is
[`GfwsbvZxLU4Jyyw7StcFBzTAvMh7ztPdn9VkYZE4xLgw`](https://explorer.solana.com/address/GfwsbvZxLU4Jyyw7StcFBzTAvMh7ztPdn9VkYZE4xLgw?cluster=devnet).
See [Vault artifact review](audit/ARTIFACT-REVIEW.md).

## Vault test flow

1. Connect the operational authority wallet. Optionally connect a second wallet
   and select its distinct account as backup. The wallets must expose the
   selected accounts concurrently for the two creation signatures.
2. Enter the permanent recipient and initial deposit. Confirm the full recipient
   address on a trusted device. Creation atomically prefunds and initializes the
   PDA; the live rent reserve is added to the initial spendable amount.
3. Review the addresses, amounts, fee payer and network after simulation, then
   sign in the wallet(s). Wallets that all advertise v1 use v1 with measured
   resource limits; otherwise the app requires v0 support.
4. Withdraw a small test amount. A fresh recipient's first credit must meet its
   live rent minimum. Verify receipt and the ability to spend from the recipient
   using its own wallet before depositing significant funds.
5. To deposit into an existing vault, open its row and check the stored
   recipient and authorities. Anyone can occupy an unused recipient/ID first;
   knowing the PDA alone does not prove that you control its authority.

Withdrawals never change the destination. The app checks canonical PDA/state,
available balance, authority and current rent before simulating. All sends are
simulated again with signatures verified. Returned wallet messages must match
the reviewed message, and each signature is merged without losing the other
authority's signature. Fees are paid separately; the vault reserve cannot be
withdrawn or closed. A confirmation timeout includes the transaction signature:
check it before retrying to avoid duplicate operations.

## Browser regression test

After `npm run build`, run `npm run test:browser` with Google Chrome installed.
The test opens the production server on loopback with an in-process RPC fixture.
It uses Wallet Standard doubles and ephemeral test signers. It does not use
real wallets or contact a blockchain. Set `VAULT_SCREENSHOTS=artifacts/screenshots` to record
desktop, tablet and phone views. Screenshots contain simulated data.

The journey exercises wallet discovery and switching, public lookup, direct
entry, history and reload, transaction review, two-wallet creation, withdrawal,
deposit, cross-tab exclusion, duplicate prevention, confirmation independent
of refresh, and pending recovery. Loan coverage includes public discovery, restricted creation, stale funding, rejection, repayment, fallback delivery and maintenance. It also checks keyboard interaction, layout
widths and automated accessibility rules with axe. Actual extension signing,
hardware wallets, physical phone behavior and manual screen-reader testing
remain separate acceptance steps.

In a separate Chrome test on the local diagnostic build, the owner switched
between two authorized accounts inside Phantom in both directions. The open
vault updated its address and role without reload or manual reconnection.
The recipient could view the Withdraw tab but could not enter an amount or
request review. No transaction or signature was requested. This live check
covered Phantom in Chrome only. The release build removes the diagnostic
controls and is covered by the simulated journeys above.

## Explicit live lifecycle test

`scripts/devnet-lifecycle.ts` is a Node-only operator tool. It reads the reusable
ignored `../wallets/devnet-deployer.json` and the four test key files under
`../wallets/solo-vault/` (`devnet-primary.json`, `devnet-backup.json`,
`devnet-donor.json`, `devnet-recipient.json`). It does not generate keys, request
airdrops, deploy or revoke authority. Do not copy key files into this app.

```sh
SOLO_VAULT_RUN_DEVNET=1 npm run test:devnet
```

This **spends devnet transaction fees and permanently locks the rent reserve of
two new vaults** on each run. Expected failures are simulated first, then sent
and checked as confirmed failed transactions. Successful withdrawals assert
exact balance changes, conservation, reserve preservation and unchanged state;
rejections assert unchanged vault/recipient snapshots. At completion spendable
test funds are swept back to the payer. If interrupted, keys and the incremental
`artifacts/devnet-lifecycle.json` report remain available for recovery; do not
delete funded keys. Artifacts, dependencies, builds and `.env` files are ignored.

The app and this script are independent of `vault-v1/` and `solo-spl-vault/`.

## Pending transaction recovery

Before broadcasting, the app saves the signature and expiry height in localStorage
and displays its Explorer link. A polling failure does not erase this record.
After a reload, use **Check pending transaction** to resolve it before creating
another transaction. Confirmation or failure clears the pending record. Expiry is
accepted only after finalized block height passes the validity height and a
second history query still finds no transaction. This depends on the configured
RPC's correctness. Do not clear browser storage to bypass an unresolved outcome.
If storage is unavailable, submission stops before broadcasting.

A disconnected backup remains selected and blocks creation until reconnected or
explicitly removed. Stale vault loads are discarded; fields are locked while an
operation is in progress. See [audit remediation](audit/REMEDIATION-1.md) and the
[production readiness plan](PRODUCTION-READINESS.md).

## Release checks and production server

Run `npm run check` for formatting, client regressions, HTTP server tests and the
build. `npm start` serves the production build at `http://127.0.0.1:4175/` with
security headers and a bounded devnet RPC proxy. See [DEPLOYMENT.md](DEPLOYMENT.md)
for exact origin, HTTPS, rate-limit and monitoring requirements. Fonts are local.
The dev server and Vite preview are not public production hosting.

Transaction review/signing/recovery uses a Web Lock across tabs on the same origin.
A second tab fails closed while another tab owns the lock. Browsers without Web
Locks cannot submit. Duplicate provider names are rejected, but wallet branding
still does not authenticate an extension. Never treat a mock-wallet test as proof
of compatibility with a specific installed wallet version.

## Loan release coordination

See [the Loan release plan](RELEASE-PLAN.md) for the canonical candidate,
acceptance gates, ownership and deployment sequence.

## Optional indexed discovery

See [Chain index](CHAIN-INDEX.md) for private PostgreSQL setup, the finalized worker, optional webhook inbox, recovery, measurement and test commands. The standard server retains direct devnet lookup. The index never supplies transaction authority.
