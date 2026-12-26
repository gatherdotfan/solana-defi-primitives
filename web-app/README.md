# DeFi Primitives web app

The website of DeFi Primitives. Its first product is peer-to-peer loans on Solana:
USDC with SOL as collateral, or SOL with USDC as collateral. They use the program
[Solo Loan](../solo-loan/README.md).

**Devnet only. Use test assets.** The program can still be changed, and it has had
no independent outside audit. This is not a production-approved service.

The app uses the loan program `8aDAy3oHo9E6DEqE2iLKgdVH8eFRd1qfnzZYXYTiHo6K` on
devnet. It replaced an earlier program with other rules
(`62DQiA9GMgbBFTztCxdq82szSbdyUzy8skaaABa4fqFV`). This app does not open or change
loans of that program.

## What you can do

| Page               | Purpose                                                                                                   |
| ------------------ | --------------------------------------------------------------------------------------------------------- |
| `/loans`           | Browse, filter and sort open offers from borrowers and lenders.                                           |
| `/loans/mine`      | Find your offers, running loans and receipts.                                                             |
| `/loans/new`       | Make an offer to borrow or to lend.                                                                       |
| `/loans/<address>` | Check the terms, then accept, cancel, repay or claim, and withdraw what is yours.                         |
| `/verify`          | Compare the deployed program bytes, inspect authority and source, and copy an independent review request. |
| `/terms`           | Read the Terms of Service.                                                                                |

Squads proposal creation and execution are not available in this interface.

## How loans work

- Either devnet USDC is borrowed with SOL as collateral, or SOL with devnet USDC as
  collateral. Loans with the same coin on both sides are not possible.
- A borrower or a lender makes the offer. The maker locks its side at once: the
  borrower locks the collateral, the lender locks the loan amount and the fee.
- Anyone can accept an open offer, and the first one gets it. An offer cannot be
  reserved for one wallet. It does not expire: it stays open until somebody accepts
  it or the maker cancels it.
- The time to repay starts at the accept. The form allows at most 365 days. The
  program itself accepts any terms, so the app warns about unusual offers.
- The lender pays a fee of 1% on top of the loan amount when the loan starts. A
  cancelled offer costs no fee. Interest applies once over the full term.
- Anyone can repay, in one full payment. This also works after the deadline, until
  the lender claims the collateral. Only the lender can claim, from the deadline on.
- Repay, claim and cancel only decide who gets what. **Withdrawing is a separate step.**
  The app shows a withdraw button only to the wallet that the funds belong to. When it
  can, the app adds the collateral withdrawal to a repay or a claim. The repayment is
  never sent together with the repay itself. The lender withdraws it afterwards, or
  receives it when the borrower withdraws.
- In the program, a withdrawal is called a payout. Anyone can send one, but only to the
  fixed receiver. So a withdrawal in this app can also pay the other side what is theirs.
- After both payouts, about half of the maker's storage deposit comes back. The rest stays
  in the loan account, which remains on the network as a permanent receipt.

Never send SOL or USDC directly to a loan address. That does not repay the loan.

Before the first offer or accept in a browser, the app asks the user to agree to the Terms of
Service. It asks again after the terms change. Withdraw, repay, claim and cancel never ask for it.

## Run locally

Use Node.js 24 LTS (minimum 22.12) and npm:

```sh
cd web-app
npm ci --ignore-scripts
npm run check
npm start
```

The website is not hosted yet. Open `http://127.0.0.1:4175` in a browser with a
compatible Wallet Standard wallet. Public-only RPC configuration and `npm run dev` support browsing but cannot prepare
a signing flow. To enable signing, configure a server-only Helius devnet `RPC_URL`
through your private environment. The built server uses fixed public Solana devnet
as an independent witness. Both providers must be available and agree on the
required network/transaction evidence. See [DEPLOYMENT.md](DEPLOYMENT.md).
Never place provider secrets in `VITE_*` variables or committed files.

The browser must support Ed25519 verification and Web Locks. Connect Phantom,
Solflare or Backpack in devnet mode.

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

The browser suite uses synthetic wallets/RPC and does not send real transactions. It
needs Google Chrome. Set `CHROME_CHANNEL` to use another installed browser, for example
`msedge`.
The optional last command performs read-only devnet queries and simulation. It
requires network access and the app server running at `http://127.0.0.1:4175`, or at
the local address in `LOAN_WEB_ORIGIN`. Local tests do not establish compatibility with every
installed extension or deployed environment.

A normal build compares the live program with the recorded hash. `npm run build:verify`
first rebuilds Solo Loan from its pinned commit, so that the Verify page can also
compare the live program with that rebuild. It needs the pinned tools and the full Git
history described in [LOAN-EVIDENCE.md](LOAN-EVIDENCE.md). `npm run check` makes a
normal build, so run `npm run build:verify` after it.

For a manual no-wallet cross-tab lock check, run Vite and open
`/tests/coordination.html` in two tabs. Hold the lock in one tab and confirm the
other cannot acquire it until released. This developer fixture is not shipped
by the production server.

## Where the loans come from

There is no database. The app searches devnet through both configured providers, joins
the two results, and then reads each loan account through the main one. With more than 100 open offers, the list
shows the search results, and only the page of a loan reads the live account.

## Hosting and releases

Use the Node server, not Vite preview or a bare `dist/` upload. Read
[DEPLOYMENT.md](DEPLOYMENT.md) for origins, provider configuration, ingress,
resource limits and privacy, and [RELEASE-PROTECTION.md](RELEASE-PROTECTION.md)
for the owner-approved release procedure. No AWS deployment is configured.
