# Optional devnet chain index

The index is a PostgreSQL read model for discovery, history and in-app updates. Only the worker projects chain state. The browser reads the application origin and retains the existing RPC path for details, action eligibility, confirmation and signing. A database row grants no wallet authority. The plain `npm start` server has no PostgreSQL dependency at runtime and runs in direct lookup mode. Indexed mode uses `npm run index:serve` and a separate worker.

## Run locally

Use Node as pinned by the web project, PostgreSQL 16+ with its command line tools, and a private disposable cluster. Tested on PostgreSQL 18. The integration suite creates a random database, applies the migration twice, exercises the group roles, and drops only that database. Roles are cluster-wide, so use a fresh cluster. Run from `web-app`. Use a separate local port for this example.

```sh
npm ci --ignore-scripts
npm run check
npm run test:browser
export PGHOST="$(mktemp -d /tmp/defi-index.XXXXXX)" PGPORT=55489
export PGUSER=index_owner PGDATABASE=web_index
initdb -U "$PGUSER" -D "$PGHOST/data" -A trust --encoding=UTF8 --locale=C
pg_ctl -D "$PGHOST/data" -l "$PGHOST/server.log" -o "-h '' -p $PGPORT -k $PGHOST" -w start
createdb web_index
INDEX_TEST_PRIVATE=yes npm run test:index
psql -X -v ON_ERROR_STOP=1 -f scripts/chain/001.sql
psql -X -v ON_ERROR_STOP=1 <<'SQL'
CREATE ROLE web_read LOGIN IN ROLE chain_reader;
CREATE ROLE web_project LOGIN IN ROLE chain_worker;
CREATE ROLE web_accept LOGIN IN ROLE chain_hook;
SQL
PGUSER=web_project npm run index -- reconcile blue
PGUSER=web_project npm run index -- promote blue
PGUSER=web_project npm run index -- watch blue &
worker=$!
PGUSER=web_read PORT=4189 APP_ORIGIN=http://127.0.0.1:4189 npm run index:serve
```

Trust authentication is for the private Unix socket in this owner-only temporary directory, with TCP disabled. Use a supervisor or run the worker in a separate terminal with the same PG environment. Stop the foreground server and worker with Ctrl+C or SIGTERM, then `pg_ctl -D "$PGHOST/data" -m fast -w stop`. Dispose of only that private directory after preserving any desired backup. No wallet software is needed. The anonymous public devnet RPC is the default. Keep any custom RPC_URL in server processes only. The optional CLI `PGUSER=web_read npm run index:compare -- PUBLIC_ADDRESS` checks the first vault and My loans pages of an address with both products against one separate finalized account batch. Rerun reconciliation first if stale.

## Read and write boundaries

- Run migration files in lexical order with the schema owner and a role administrator. 001 is transactional and repeatable. Use dedicated group names on an isolated instance. In production the owner creates non-superuser logins without schema creation, role administration or replication rights, each inheriting only its designated group. Use authenticated, certificate-verified TLS, private networking, restricted CONNECT and a secrets manager. No client `VITE_` settings. Use a separate database per cluster. Configure PGHOST, PGPORT, PGDATABASE, PGUSER and PGPASSWORD per process.
- `chain_reader` has SELECT on runs, accounts and events. It uses read-only repeatable-read transactions and 1.5 s statement timeouts. `chain_worker` has the projection, checkpoint and inbox processing grants. Run one serial worker per generation. `chain_hook` has only the narrowly scoped insert function. The web service optional second pool uses INDEX_HOOK_USER and INDEX_HOOK_PASSWORD. Supply INDEX_HOOK_AUTH separately as an exact random Authorization value of at least 32 characters. Leave all hook settings unset to disable it.
- HTTP preserves the server's origin, Host, CSP, no-store and redacted logging. No cross-origin browser API or wallet-write endpoints. GET `/api/index/{loans,vaults,invitations,notifications,history,status}`. Use valid base58 `wallet` for private views and roles, or `address` for history. These are public-chain filters. Restricted offers are discoverable by address. No identity or confidentiality is implied.
- Loans support `view=public|mine|offers`, `principal` and `collateral` (SOL or USDC), `by` (inclusive Unix second for funding deadline, or active maturity), and `sort=soonest|latest` for offers or `current|recent|status` for mine. Filter by status label and borrower/lender on My loans. Vault roles are primary, backup and recipient. Default page 12, maximum 20. Pass `next` unchanged as `cursor` with the same filters. Cursors include a generation, filter digest, insertion ceiling and last sort tuple. Concurrent inserts wait until the first page is refreshed. State and chain time can change between pages. Refresh from the start on generation changes. No monetary ranking across assets.
- Independent read budgets default to 180 requests per viewer per minute, 1,200 globally per minute and 12 concurrent read requests. Hook intake has separate admission and authentication. See DEPLOYMENT.md for trusted ingress and edge limits. No raw RPC, payload, request query, headers or database errors in application logs. Disable query logging at proxies too.
- Lists show a finalized checkpoint time, row-specific finalized slots, and sweep-time progress. Only the clock sysvar determines deadline labels. If the last sweep is older than two minutes, the chain clock differs by more than three minutes or reconciliation failed, existing rows are labeled delayed. Absence of an active run or DB failure gives 503 and labeled direct discovery. Direct confirmed reads also bridge creation and post-transaction finality lag. Detail and approval checks still use the actual accounts. Stale or missing history never authorizes an action.
- Updates are a current-state feed, keyed by loan address and notice type, derived from validated roles and phase, pending payment and refundable rent. Claim-ready and unfunded expiry use `clock >= deadline`. A reminder is not a settlement. Revalidation at the detail page and again before signing remains mandatory. Provenance includes the snapshot slot and available origin signature. Historical transactions remain in the activity feed after a status changes. Dismissals are local to the browser and wallet, capped at 256 IDs. No outbound delivery, accounts, profile or signed authentication service.

## Ingestion and recovery

1. One generation binds genesis, both program addresses and decoder version. Reconcile checks devnet, executable programs and clock together, reserves, then the three account sizes, with ascending finalized minimum slots. Slots are floors across calls, not an atomic bank across layouts. Live loans are read before permanent receipts. The worker reuses the app's owner, layout, asset, PDA and bump checks. Unsupported sizes are excluded. It stores original account bytes, exact decimal base units, decoded roles and immutable terms. Unsafe JSON integer amounts fail closed. No tentative fork state is projected. Older snapshots cannot replace newer rows. A failed or partial scan cannot delete prior rows. A first scan still depends on the provider returning the complete filtered set.
2. POST `/hooks/helius` accepts authenticated JSON arrays of 1–32 raw transaction envelopes, at most 512 KiB. Only the first signature per envelope is retained. The response is 200 after PostgreSQL commits, with no RPC in that request. The inbox has a 10,000 row hard ceiling, serialized acceptance, unique scope/signature, a 600 ms statement budget and 24 h retention of handled hints. Late duplicates after pruning still meet event uniqueness. Overload fails closed. Each tick verifies up to one due hint against devnet finalized transaction evidence, matching signature, successful execution, direct program instructions and a batched account read at or above the transaction slot. It commits events, projections and disposition atomically. Failed and unrelated transactions produce no events. Missing finalization or RPC errors retry with backoff up to 900 s, then flag unresolved after 16 attempts. A crash before commit leaves a pending hint. A crash after commit leaves the deduplicated result. Hooks do not advance history cursors.
3. Every sweep checks current completeness independently of delivery. New or changed records schedule history reads. Each tick examines at most one due address, newest first, five signatures per page. A frozen head, `before` cursor and previous completed head allow restart and incremental catch-up. Commit a page with its events in one transaction. Retry exceptions without advancing. Repeated null archival reads become explicit gaps after three retries. Idle addresses are eligible again after 15 min. The queue is fair by due time and account sequence. Catch-up latency depends on backlog. Creation evidence validates borrower, payer, loan ID, assets and restrictions, or vault recipient, authorities and ID. Ordinary vault SOL transfers are recognized in address history. Only direct decoded top-level instructions are attributed. Unsupported references, including inner-only activity, can leave gaps. An empty or pruned history cannot recover omitted terms. Funding dates are not inferred from a receipt.
4. `npm run index -- history blue` takes one due page. `watch blue` also sweeps at most once per minute with a minimum 5 s between iterations and error backoff up to 160 s. Requests are serial with at least 220 ms spacing, 12 s timeout, 8 MB response and 5,000 records per layout ceilings. A sweep costs six RPC requests. One hint costs up to three, a due history page up to seven, zero if no work is due. No full-history scan per tick. The hard ceilings are for the current small devnet programs. Before exceeding them adopt provider pagination or an external verified snapshot and measure queue throughput. A low traffic site can spend more on background work than it saves on reads.
5. To rebuild use `reconcile green` and `watch green` with a fresh name. Inspect progress and gaps via operator SQL below. Repeat `reconcile green` immediately before `promote green`. Stop the old worker at cutover. Promotion takes an advisory lock, requires a recent successful run and refuses older accounts, missing rows or missing previously known terms. It retains same-scope verified events and origin evidence and changes the active generation atomically. If refused, keep the old generation, repair archive access and resume or restore a backup. Check receipt coverage before switching even when promotion would succeed. Use the same procedure to switch back after catching up the retained generation. Cursors from a different run expire. Never truncate the active generation.

```sql
SELECT generation, active, checkpoint, synced, degraded, progress FROM chain.runs;
SELECT outcome, count(*), min(received) FROM chain.inbox GROUP BY outcome;
SELECT generation, count(*) FILTER (WHERE NOT scanned) AS outstanding,
 count(*) FILTER (WHERE gap OR (scanned AND origin IS NULL)) AS gaps,
 count(*) FILTER (WHERE errors>0) AS retrying FROM chain.accounts GROUP BY generation;
```

`/healthz` reports process liveness. `/readyz` retains the base server RPC check. `/api/index/status` reads only PostgreSQL. Monitor HTTP errors, stale flag, lag_seconds, checkpoint advancement, queued/unresolved hints, gaps, retrying and scanned versus total. Progress aggregates update at each successful sweep. Availability does not imply completed history. Operations owns alerts, retry budget, archive access and restore drills. Preserve the active and one rollback generation and their public evidence. Remove superseded runs only as owner after a tested backup, in events → accounts → runs order. Back up with `pg_dump -Fc -f "$BACKUP" "$PGDATABASE"` outside the repository. Restore into an empty isolated database with group roles provisioned using `pg_restore --exit-on-error --no-owner -d "$RESTORE_DB" "$BACKUP"` as owner. Reconcile and compare evidence before routing. Encrypt and rotate backups under operator policy. Losing the database and backups can permanently lose historical terms.

For future AWS packaging the browser still uses one HTTPS origin. Forward the configured generated HTTPS Host, query strings and necessary headers without caching API, RPC or hook responses. Keep PostgreSQL private. The current portable release contains only static assets and the standalone server. The opt-in TS worker, PostgreSQL adapter, migrations and runtime dependencies need **separate packaging and release verification** before enabling hosted indexed mode. No cloud resources or provider registrations are created by these commands.

## Provider integration

The optional inbox supports Helius rawDevnet transaction envelopes and an exact
Authorization header. Register delivery only after configuring private credentials,
HTTPS ingress and independent reconciliation. Plain transfers to a vault may omit
the program address; webhooks alone cannot establish completeness.

Consult the provider's [webhook API](https://www.helius.dev/docs/api-reference/webhooks/create-webhook)
and [delivery FAQ](https://www.helius.dev/docs/faqs/webhooks). Check current plan,
retention, retry and request limits before enabling a subscription. No provider
subscription is created by the application. Live delivery needs separate acceptance
beyond the synthetic inbox tests.

## Repeatable measurements

Run the private PostgreSQL test above after building. The 32-account fixture contains 30 live loans (224 bytes), a 144-byte receipt and a 115-byte vault. It measures the prior discovery functions and indexed HTTP endpoints for public offers, My loans, directed offers and vaults. The former path includes separate invitation discovery on the first two tabs. The test counts the actual method calls (8 + 11 + 4 + 6 = 29) and asserts zero indexed browser and server RPC calls including filters, sort, next page, invitation count, history and notifications. It measures application method calls, excluding cold proxy readiness overhead. The worker runs separately. The test logs a representative EXPLAIN ANALYZE, response bytes, loopback HTTP time, in-memory fixture time and synthetic webhook acknowledgment. The timings have different transports and do not establish end-to-end speedup.
