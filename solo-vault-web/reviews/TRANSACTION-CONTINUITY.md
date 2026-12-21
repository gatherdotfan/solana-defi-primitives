# Transaction continuity integration review

Reviewed UX tip: `15548afc6e6f01da3e2572f18b2ac4338f961e14`, including
`3c5b15b`, based on integration revision `3821322`. Date: 2026-12-21.

## Result and scope

No blocking issue found in this scoped review. Wallet/context invalidation,
pre-sign plan revalidation, simulation, transaction coordination and pending
recovery remain in place. Confirmed actions update details in place; failed
post-confirmation refreshes retry reads rather than transactions. Deadline actions
require fresh loan state and chain time from the same bank. Cleanup actions now
show amounts and destinations next to the main actions.

All changes relative to pre-integration main `0c15d57` are within
`solo-vault-web/`. Contracts, deployments, authorities and shared wallets are
unchanged. The local Helius configuration is server-only and Git-ignored.
This is a devnet integration, not production qualification.

## Independent verification

From `solo-vault-web/`:

```sh
npm ci --ignore-scripts --no-audit --no-fund
npm run check
npm run test:browser
LOAN_WEB_ORIGIN=http://127.0.0.1:4178 npm run test:loan:devnet-readonly
```

The final UX candidate passed 66 client tests, 10 server tests, formatting,
TypeScript, production build and the desktop/mobile simulated-wallet browser
journey. Checks include exact deadline boundaries, wallet changes, stale signature
results, failed refreshes, pending confirmation, direct reload, invitation counts,
and visible sequential cleanup with preserved scroll.

Live unsigned simulations for all four SOL/USDC pairs and receipt-history reads
passed through the server-side Helius proxy. These started at `3c5b15b`; the final
commit changes presentation and browser tests only, leaving RPC, wire and data
modules unchanged. No real transaction was signed or submitted during this review.

## Previously completed real-wallet acceptance

The user signed transactions in the earlier acceptance preview; the coordinator
reconciled finalized transaction metadata, integer balances and terminal accounts.
These are not new real-wallet tests of the changed UX.

| Scenario                | Loan                                           | Outcome                                                                          |
| ----------------------- | ---------------------------------------------- | -------------------------------------------------------------------------------- |
| SOL/USDC                | `49snyqFGVpgUyXhXaty8RxH463jFp1SVnvh3fhBin4Kd` | Repaid and cleaned up                                                            |
| USDC/SOL                | `8YXbmFuovd8Pm9tiCxMiUt2fasn7zTpuUtJjMcj8Wqki` | Repaid and cleaned up                                                            |
| SOL/SOL                 | `ExdPaci2bZQExXrDPiAPbFV8WLe3MgvHAJYXj2T5nzyV` | Repaid and cleaned up                                                            |
| USDC/USDC               | `6Rsj3M8rTsdDHzrne26oJ2PY566H6wuKQtBF1pq6WBwo` | Repaid and cleaned up                                                            |
| Restricted cancellation | `5jn3GuT5imqULusPxVUe4yLApJd4hEKGJtzbBHgD91HZ` | 3 USDC returned; cleanup complete; invitation removed                            |
| Unfunded expiry         | `HeTijCbdTQA3ZeAqSsS4KfY1LK3ZN3vPtGz3PGJyPena` | 3 USDC returned; cleanup complete                                                |
| Default                 | `ER7cqNSYq9ZReUQaXidUsH3264b79Yr8hYBo62UR7y7J` | Lender received 1 USDC; lender paid cleanup fees, rent returned to borrower      |
| Restricted repayment    | `FUf8t9E32F2tVR1ANuhUW1tqQyWUfeJoqiWbpPPZCp3R` | Designated lender funded; repaid 0.0102 SOL; 0.5 USDC returned; cleanup complete |
| Rejection and switching | `DHBwNU1VLj3wC2VcY3UGrZYa47ikGCaYQWQHGmts973w` | Rejection left loan unfunded; user confirmed switching closed stale review       |

Restricted acceptance verifies UI exclusion for another wallet and successful
invited-lender funding, not a submitted unauthorized transaction. The rejection
test offer was still open at its last check; cleanup must not be assumed.

## Remaining release work

- Real-wallet smoke testing of the newly changed in-place UX and deadline updates.
- Provider/version-specific acceptance, including Backpack, remains incomplete.
- Real-wallet UI supported-surplus recovery and USDC fallback/delivery remain
  outstanding; automated UI and earlier contract tests are separate evidence.
- AWS deployment, hosting hardening, monitoring and production release review.
- Squads UI, durable history indexing and arbitrary unsupported-token recovery
  remain documented limitations.

These items remain explicit for continued devnet acceptance after integration.
