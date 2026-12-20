# Deploying the web app

This application is still a devnet release candidate. Keep upgrade authority until
explicitly authorized otherwise. No hosting provider or public domain has been
configured by this work.

## Build and run

Use Node.js 24 LTS (or a compatible supported Node version >=22.12) and npm:

```sh
npm ci
npm run check
npm audit --audit-level=moderate
npm start
```

The production server binds to `127.0.0.1:4175` by default. Open exactly
`http://127.0.0.1:4175/`. `npm run dev` remains a local development tool; do not
expose it as the public server. The built app now always uses same-origin `/rpc`.
Do not deploy `dist/` alone without this server or an equivalent configured proxy
and headers. `vite preview` is not the production deployment path.

## Hosting configuration

- Place the Node server behind an HTTPS reverse proxy. Set `APP_ORIGIN` to the
  exact public origin, e.g. `https://vault.example.com` (no path or trailing slash).
  Preserve that Host header to the application. Redirect HTTP to HTTPS at the edge.
- `HOST` defaults to loopback; set it explicitly only for a deployment that needs
  a container interface. `PORT` defaults to 4175. Do not expose alternate origins.
- `RPC_URL` defaults to the **public devnet RPC**. Leave it unset for now. When a
  custom endpoint is supplied, set it only in the host's secret environment, never
  a `VITE_*` variable or committed `.env`. The proxy checks devnet genesis before
  forwarding requests and caches readiness for 30 seconds.
- No automatic RPC failover is configured. A replacement endpoint requires
  explicit devnet validation and confirmation-consistency testing.
- `/healthz` is process liveness; `/readyz` checks the built entrypoint and devnet
  RPC readiness. Monitor these separately. A failed readiness probe is not a
  confirmed transaction failure.

The server provides CSP (self-only scripts/styles/fonts/connections; data images
for wallet icons), frame denial, MIME sniffing protection, a no-referrer policy,
permissions restrictions and HSTS when configured with an HTTPS origin. Fonts
are bundled locally. Requests must match the configured Host, and `/rpc` requires
same-origin JSON POST, an allowlisted RPC method and bounded body/response sizes.
The server never forwards upstream headers or upstream error strings that might
contain credentials. This is not a substitute for a trusted host and TLS setup.

The built-in limit is 180 RPC requests per minute per **socket peer IP**. It does
not trust X-Forwarded-For. Behind a reverse proxy, multiple clients may therefore
share this limit. Before public rollout, configure trusted client-IP rate limits
at the edge and tune the application's aggregate limit deliberately; do not
blindly trust forwarded IP headers. Origin checks are not user authentication
and do not prevent non-browser clients from spoofing Origin. Protect paid RPC
capacity with edge limits, provider quotas and alerts.

## Monitoring and privacy

The server emits structured JSON access records with a random request ID, route
category, status and elapsed time. It does not log wallet addresses, RPC bodies,
signatures, IP addresses, request headers, upstream URLs or credentials. Connect
stdout to the chosen host's log sink, define a short retention period, and alert
on sustained 5xx/429 responses and readiness failure. That external monitoring
integration remains pending a hosting choice.

No third-party browser analytics are installed. Browser localStorage retains only
the unresolved transaction's public signature, expiry height and review summary,
scoped to this origin/program/devnet. It is cleared when resolved. It contains no
private keys or signed transaction bytes. Clearing browser storage while a send
is unresolved bypasses the app's recovery record and must be avoided.

## CI and release records

`.github/workflows/solo-vault-web.yml` runs locked install, formatting, client
regressions, HTTP server tests, TypeScript/Vite build and advisory scanning. The
third-party action references are pinned to full commits. This workflow has not
run remotely until the changes are committed and pushed.

Before release, record source/lockfile and built-file hashes with
`npm run release:manifest`, independently review the candidate, then deploy that
exact build. Retain the previous reviewed build/config for rollback. Never roll
back over unresolved user transactions without preserving the program ID,
network, origin and pending-record format. Keep application updates separate from
contract upgrades; changes to the contract require their own review and approval.
