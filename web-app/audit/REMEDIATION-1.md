# Round 1 remediation

The three findings in [ROUND-1.md](ROUND-1.md) have been fixed locally.

- **SVW-01:** save pending signature/expiry/summary before broadcasting; preserve
  an Explorer link and pending record across RPC polling failures and reloads;
  block new operations until recovery resolves the prior outcome. Every polling
  error retains the signature. Confirmed, failed, unresolved and expired outcomes
  are distinguished. Expiry uses finalized height plus a second history lookup.
  Failure to persist prevents broadcasting. A post-confirmation balance-refresh
  error explicitly preserves the confirmed outcome instead of suggesting a retry.
- **SVW-02:** requested-address and generation checks discard stale load results,
  including out-of-order completions and changes away and back. Inputs are locked
  while operations run. Financial actions check input/loaded address agreement.
- **SVW-03:** desired backup is independent of connected accounts. A missing
  backup remains visible as disconnected; creation is blocked until reconnection
  or explicit selection of No backup. Reconnection preserves the intended choice.

Validation: **20/20 tests passed**, including the converted audit regressions,
pending persistence/reload, blocked retries, pre-broadcast persistence failure,
confirmation/expiry classification, out-of-order loads, backup reconnection and
post-confirmation refresh failure. TypeScript/Vite build and formatting checks
passed. Browser smoke testing loaded the existing live devnet vault successfully.
No financial transactions were sent in this remediation round.

RPC remains the public Solana devnet endpoint. Contract source and `vault-v1/`
were unchanged. Temporary build output was removed; reusable local dependencies
and the development server remain available.

This does not close the provider-authentication trust boundary or establish
production readiness. Multi-tab serialization, real extension acceptance tests,
host hardening, observability and independent final review remain release gates
in [PRODUCTION-READINESS.md](../PRODUCTION-READINESS.md). No commit, push, mainnet
deployment or authority revocation was performed.
