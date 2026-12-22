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

The server fixes `/witness` to `https://api.devnet.solana.com`. It permits only a
bounded subset of read methods, with no simulation or broadcast. There is no
redirect following, configurable witness URL or silent provider fallback. Primary
and witness share RPC budgets. Both providers must report the devnet genesis;
reviewed blockhash validity and required account/terminal evidence are corroborated.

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
Provider agreement cannot eliminate correlated faults or historical-index gaps.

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

The standalone server defaults to 180 RPC calls per viewer/minute, 1,200 total
per minute and 32 concurrent RPC calls. `RPC_RATE_LIMIT`, `RPC_GLOBAL_RATE_LIMIT`
and `RPC_MAX_CONCURRENT` configure these process-local bounds. The index has
separate read quotas and 12 concurrent reads. Webhook authentication precedes
body/database access; its separate budget is 180/minute with three concurrent
requests. Configure the provider's expected delivery volume accordingly.

These process-local limits do not provide a fleet-wide hard cap. Account for all
replicas, rollout overlap, index workers and provider quotas. Use edge controls
and provider limits before public exposure. The optional index and webhook setup
is documented in [CHAIN-INDEX.md](CHAIN-INDEX.md).

CSP, framing/MIME protections, local fonts, bounded bodies/responses, exact origins
and redacted errors protect the served application. Access logs omit wallet
addresses, signatures, raw IPs, RPC bodies, provider URLs and credentials. Configure
log retention and alerts outside the application. No third-party analytics are
installed. Browser storage contains public selection/pending metadata, not keys
or signed transaction bytes.

## Releases

Run required CI and follow [RELEASE-PROTECTION.md](RELEASE-PROTECTION.md). Package
and deploy only the approved build; keep the prior approved artifact for rollback.
The current CI artifact is the standalone server and browser bundle. The optional
index runtime requires its own reviewed packaging. Contract upgrades are separate
from web releases. No cloud deployment is authorized by these instructions.
