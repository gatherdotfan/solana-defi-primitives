# DeFi Primitives web app

A standalone interface for DeFi tools on Solana. Vault is the only active product.
Loans is a public preview of Solo Loan, which is under audit and has not been
deployed. The preview has no loan transactions, signature requests or RPC calls.

The current devnet product uses the native-SOL Solo Vault primitive.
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
| `/`                        | Introduces the devnet vault and upcoming loans. No wallet connection is required.                                                                  |
| `/vaults`                  | My vaults finds the connected wallet’s primary, backup and recipient roles automatically. Each row opens the vault.                                |
| `/vaults?wallet=<address>` | Public lookup is read-only. The address appears in history and never selects a signer.                                                             |
| `/loans`                   | Read how fixed-term loans will work without connecting a wallet. The active wallet stays connected when switching products.                        |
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
Public wallet and vault lookups are available under **Look up a public address**.
Discovery validates the owner, layout, canonical address and wallet role of each
result from the filtered devnet queries. An unavailable RPC presents a retry.

The creation estimate excludes fees until simulation. Review uses the fee from
the [simulation response](https://solana.com/developers/docs/rpc/http/simulatetransaction)
when available. Missing fees are labeled unavailable and no fee-inclusive
total is shown. Compare the full addresses and final fee in the wallet.
Confirmed creation replaces the form in history with My vaults. The confirmation
links directly to the new vault even if discovery fails or lags.

**Devnet only. Upgrade authority remains enabled.** This is a developer test
deployment, not an immutable production release. The app never reads the
repository's wallet key files and never asks for a seed phrase or private key.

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

The deployed program is
[`GfwsbvZxLU4Jyyw7StcFBzTAvMh7ztPdn9VkYZE4xLgw`](https://explorer.solana.com/address/GfwsbvZxLU4Jyyw7StcFBzTAvMh7ztPdn9VkYZE4xLgw?cluster=devnet).
See [deployment evidence](../solo-vault/deployments/2026-12-20-devnet.md).

## Test flow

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
It uses Wallet Standard doubles and dummy signature bytes. It does not use keys
or contact a blockchain. Set `VAULT_SCREENSHOTS=artifacts/screenshots` to record
desktop, tablet and phone views. Screenshots contain simulated data.

The journey exercises wallet discovery and switching, public lookup, direct
entry, history and reload, transaction review, two-wallet creation, withdrawal,
deposit, cross-tab exclusion, duplicate prevention, confirmation independent
of refresh, and pending recovery. It also checks keyboard interaction, layout
widths and automated accessibility rules with axe. Actual extension signing,
hardware wallets, physical phone behavior and manual screen-reader testing
remain separate acceptance steps.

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
