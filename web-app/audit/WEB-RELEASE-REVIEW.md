# Independent internal web release review

Date: 2026-12-20. Scope: current working-tree production server and client
coordination/wallet/pending transaction changes. Read-only application review;
no keys accessed, transactions sent, deployments, or excluded-contract reads.
This is an internal-agent review, not external security certification.

## Finding WR-01 — Medium: exhausted IP limiter never evicts expired entries

In the initial reviewed `server/index.mjs`, pruning runs only when map size is
**greater than** 10,000, while new entries are rejected at size **greater than
or equal to** 10,000. The pruning condition is unreachable. After enough distinct
client IPs, new clients remain rejected indefinitely despite expiration.

Reproduction executed the actual `rateAllowed` function extracted from the source
in a VM with a controlled clock: fill 10,000 entries at time zero, advance to
61,000 ms, try a new IP. Result: false, map size remains 10,000.
No network calls or application modifications were needed.

Required correction: evict expired entries at or before capacity; add a regression
that fills the configured capacity, advances beyond the window, and admits a new
client. Status: **fixed and independently re-reviewed**. The limiter now prunes at
capacity, and the expiry/capacity regression passes.

## Additional hardening observations

- Readiness uses unbounded `response.json()` while the normal proxy response is
  bounded. Apply the same bounded JSON reader to readiness. This is robustness
  against an oversized upstream response, not an observed public-RPC attack.
- Behind a reverse proxy, socket.remoteAddress commonly identifies the proxy,
  so all users share the limiter. Document and enforce edge rate limiting;
  never trust arbitrary forwarded-IP headers to grant new limits.
- Same-origin checks are browser protections, not authentication for RPC credits:
  non-browser clients can provide Host/Origin headers. Method/size/rate restrictions
  remain necessary, including at the ingress edge for a public deployment.
- A valid provider's name/icon remains self-reported metadata. Duplicate-name
  rejection reduces ambiguity but cannot authenticate an installed extension.
- Pending outcome resolution and expiry depend on honest, coherent RPC results.
  Web Locks coordinate only the same browser origin/storage partition.

## Positive observations

The examined client retains exact message-byte comparison and signature-verifying
simulation. Pending state is saved before broadcasting, uncertain polling errors
retain the signature, and unresolved state blocks new operations. The financial
flow and pending recovery use the same exclusive Web Lock with a fail-closed
unsupported-browser path. Account changes preserve selected backup intent.

The server fixes the upstream destination, checks devnet genesis, limits RPC
methods/body sizes, rejects foreign origins/hosts, restricts static files to the
build output, uses realpath containment, sanitizes upstream error responses, and
emits structured metadata logs without transaction bodies or URL credentials.

No new fund-redirection or signature-substitution bypass was identified in this
review. This does not substitute for real Phantom/Solflare/Backpack acceptance,
actual hosting/header validation, concurrency/fault integration tests, or an
external review of the final pinned release candidate.

## Final re-review

The shared bounded JSON reader now limits readiness responses to 16 KiB and
normal proxy responses to 2 MB. Source review confirms RPC URL credentials stay
server-side: outbound requests use the configured URL, while access logs omit
URLs/headers/bodies and upstream error bodies are replaced with generic errors.
CSP allows self-hosted scripts, styles and fonts and blocks framing; final host
behavior still requires deployment verification. Font imports now use local
Fontsource dependencies rather than Google-hosted CSS.

Independently reran `npm run test:server`: **7/7 passed**, including capacity
recovery, wrong-genesis rejection, bounded responses, credential/error redaction,
origin/method checks, headers and static-file access restrictions.
Independently reran `npm test`: **26/26 passed**, including lock contention,
unsupported-lock rejection, duplicate provider names, pending persistence,
expired review, rejected signatures and the original audit regressions.
These are controlled unit/HTTP integration tests, not actual vendor-extension
or multi-browser wallet-signing acceptance. No remaining actionable code finding
was identified in this re-review. Reverse-proxy client-rate policy and trusted
RPC consistency remain explicit deployment assumptions.

### Final reviewed hashes (SHA-256)

- `server/index.mjs`: `e38a9e8aee666e9a9f34972a0367e27d27fb9fa7c32af6805007e40f2f90b73b`
- `src/coordination.ts`: `a02967c425ce904fb43a997ea51e24086a86d2027aec8d28d87f193d340bb46d`
- `src/pending.ts`: `9d7952daa1d4b2e7c0c6add6e58ac35cfd96cdf9ccc4675fd3ff2516912011d6`
- `src/wallet.ts`: `f8f55665fe66dffcc8e0f0400a84cecf1a988b8c6076897748e4f60354016549`
- `src/rpc.ts`: `51839e7e8ba60275eca79ac5060fbee8ec1cface179503d2ac4c3ee4f768c151`
- `src/main.ts`: `01a48002fb81574c774eed376437bb9ebc28c5ac32f9617c6b6956160a41c35d`
