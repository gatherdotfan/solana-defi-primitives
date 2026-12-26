# Running the web server

This application targets Solana devnet. Use test assets. Hosting changes do not
authorize program deployment or upgrade-authority changes.

## Local server

Use Node.js 24 LTS (minimum 22.12) and npm:

```sh
npm ci --ignore-scripts
npm run check
npm run test:browser
npm start
```

Defaults are `HOST=127.0.0.1`, `PORT=4175` and
`APP_ORIGIN=http://127.0.0.1:4175`. Use that exact origin. `npm run dev` is a local
read-only development preview; Vite and `dist/` alone are not production hosting.
The browser communicates only through same-origin routes.

## RPC configuration

`RPC_URL` defaults to public devnet for read-only browsing. Signing and saved
transaction resolution require a server-only HTTPS endpoint on
`devnet.helius-rpc.com`, using the standard HTTPS port. Supply the API key through
private environment configuration, never a `VITE_*` variable or a tracked file.
The server does not read `.env` files by itself. To use a private copy of `.env.example`,
start it with `node --env-file=.env server/index.mjs`.

The server fixes `/witness` to `https://api.devnet.solana.com`. It permits only a bounded
subset of read methods, with no simulation or broadcast. Its only search is the fixed list of
Solo Loan v2 accounts. There is no redirect following, configurable witness URL or silent
provider fallback. Primary and witness share RPC budgets. Both providers must report the devnet
genesis. The reviewed blockhash and the final status of a transaction are checked with both.
Before an action on an existing loan is reviewed, and again just before the wallet signs, the
loan must be the same on both providers, byte for byte. Its USDC account, and the USDC accounts
of the two sides and the fee wallet that the action uses, must be in the same state on both. A
payout must not be larger than the witness knows or smaller than what the loan still owes, and
the clock of the first provider must not be more than a minute ahead. If not, nothing is
signed. The loan page makes the same comparison. It shows a warning if the providers differ or
the witness is silent, and it counts down with the later of the two clocks. "My loans" shows a
warning if the witness knows another state of a loan. The deposits and the network fee of the
review are never lower than what the witness and the message itself say. Not compared are the
wallet balances and own USDC account of the visitor, the deposit that an ended loan gives back,
the list of open offers, the clock of the lists, and a loan in "My loans" that only the first
provider returns. Open the loan to compare it.

Loans are always read directly from devnet. There is no database. One
provider alone can miss some loans, so the browser sends each loan search to both
`/rpc` and `/witness` and joins the addresses they return. It then reads the loan
accounts themselves through `/rpc`. When there are more than 100 open offers, the list
shows the search result as it is, and only the loan page reads the live account. If one
search fails, or `/witness` needs more than 2.5 seconds longer, the list uses the other
answer and says that some loans can be missing. Without a Helius `RPC_URL`, `/witness` is off and only `/rpc`
is searched.

Anybody can open junk offers. So the server answers the search for open offers from one short
list for all visitors: of each of the four kinds (borrower or lender, SOL or USDC) the 100
offers with the most funds locked. To push out a real offer, somebody must open 100 offers of
its kind that each lock at least as much. At most one such reading runs at each provider, and
its answer is used for 2 seconds, or longer when the reading was long. Helius is read in pages (`getProgramAccountsV2`), so the
memory needed does not grow with the number of offers. If a reading takes long, visitors get
the last list, at most about 15 minutes old, and keep it if the new reading fails. Without
such a list, for example after a restart, the search can fail until the reading ends. After 5
minutes a reading fails. The witness has no pages. Its answer may have 16 MB, which is about
40,000 open offers. Above that the list uses the first provider alone and says that one server
did not answer. The public server allows 100 MB in 30 seconds and payments need it too, so
the witness list is read again only after one second for each MB. At the deposits of December 2026,
40,000 offers tie up about 57 SOL, and about 26 of them never come back. Loan links, "My
loans", repayments and claims do not use this list.

The server allows only searches of the program
`8aDAy3oHo9E6DEqE2iLKgdVH8eFRd1qfnzZYXYTiHo6K` for open offers or for the loans of
one wallet. The address is fixed in `server/index.mjs`, `src/loan-wire.ts`,
`src/loan-release.ts` and `scripts/release-manifest.mjs`. Change them together.

`/rpc` is not a general RPC proxy. It accepts only the methods of this app with exactly the
parameters that the app sends. It simulates and sends only transactions with one signer that
consist of Solo Loan calls and, for them, the creation of USDC accounts. Everything else is
refused and never reaches the provider. The `Origin` check is a browser rule, not a login:
anybody can still send requests that look like those of the app, within the limits below.

The witness supplies the transaction lifetime. Before signing and sending, the
client checks the reviewed blockhash against both providers at the issuing slot
or later. This relies on at least one independent honest provider and a trusted
app/wallet. It is not an absolute cryptographic cluster-binding guarantee.

The pending record is saved before signed simulation or broadcast. Automatic
resolution requires matching finalized outcomes and slots. Expiry additionally
requires finalized heights, adequate reported history coverage, invalid blockhash
and repeated absent history on both sources. Conflicting/unavailable evidence
leaves the record pending; legacy records without corroborated lifetime metadata
do not auto-expire. Do not clear storage or resend merely because an RPC timed out.
Provider agreement cannot eliminate correlated faults or gaps in provider history.

## Hosted ingress

An HTTPS `APP_ORIGIN` or non-loopback bind requires explicit
`TRUSTED_INGRESS_IPS`: a comma-separated list of exact immediate proxy peer IPs,
not CIDRs. The edge must strip any incoming `X-Solo-Viewer-IP` and overwrite it
with exactly one bare canonical viewer IP, without a port or forwarding chain.
The application ignores `X-Forwarded-For`. Requests with untrusted peers or
missing/ambiguous viewer metadata are rejected.

Restrict origin access to the trusted proxy at the network layer. Pin/update its
peer identities deliberately; do not expose the origin directly. Preserve the
configured Host, terminate TLS at the trusted edge, and use source-IP and aggregate
rate limits there. This is an operator prerequisite, not protection supplied by a
client-controlled header. No AWS ingress configuration is deployed by this code.

Direct loopback mode uses the socket peer and ignores forwarding headers. NAT
users can share an IP quota. Exact `GET /healthz` is a low-cost liveness exception;
`/readyz` requires the normal ingress gate and checks primary RPC/static readiness.
Neither readiness nor health proves a transaction outcome or witness availability.

## Resource limits and privacy

The standalone server defaults to 180 RPC calls per viewer/minute, 1,200 total per minute and
32 concurrent RPC calls. `RPC_RATE_LIMIT`, `RPC_GLOBAL_RATE_LIMIT` and `RPC_MAX_CONCURRENT`
configure these process-local bounds. Refused requests count for the viewer, not for the shared
limits. A request body may have 8 KB. Bodies that are still arriving do not count as concurrent
RPC calls. The shared reading of open offers does not count either: at most one more call at
each provider.

These process-local limits do not provide a fleet-wide hard cap. Account for all
replicas, rollout overlap and provider quotas. Many visitors
together, or an attacker with many addresses, can still use up the shared limits. Then the
website is slow or unavailable. The program and its loans go on without it, but a borrower may
need the website just before a deadline. So before public exposure use edge controls, a provider key that serves only this website, and a hard
spending limit at the provider.

CSP, framing/MIME protections, local fonts, bounded bodies/responses, exact origins
and redacted errors protect the served application. Access logs omit wallet
addresses, signatures, raw IPs, RPC bodies, provider URLs and credentials. Configure
log retention and alerts outside the application. No third-party analytics are
installed. Browser storage contains the selected wallet, a pending transaction record,
the list settings and the accepted version of the terms. It contains no keys and no signed
transaction bytes.

## Before the website goes public

The server alone cannot stop a flood of requests from many addresses that look like those of
the app. None of these steps is done yet. All must be done and tested before the first public
release:

- [ ] Protection against floods at the hosting edge: limits for one address and for all
      together, and a way to block an attacker.
- [ ] A provider key that serves only this website and nothing else.
- [ ] A hard spending limit at the provider, and an alert well before it is reached.
- [ ] An alert when the server refuses many requests or `/readyz` fails.
- [ ] An alert when there are more than 10,000 open offers, and a check of how many accounts the
      chosen providers return in one search.
- [ ] A test with many requests from many addresses. A visitor must still be able to repay.

## Releases

Run required CI and follow [RELEASE-PROTECTION.md](RELEASE-PROTECTION.md). Package
and deploy only the approved build; keep the prior approved artifact for rollback.
The CI artifact is the standalone server and browser bundle. Contract upgrades are separate
from web releases. No cloud deployment is authorized by these instructions.
