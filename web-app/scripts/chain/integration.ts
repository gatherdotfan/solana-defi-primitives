import { test } from "node:test";
import assert from "node:assert/strict";
import { randomBytes } from "node:crypto";
import { execFileSync } from "node:child_process";
import postgres from "postgres";
import { indexHandler } from "./http";
import { Indexer } from "./worker";
import { project, scope } from "./evidence";
import {
  Bank,
  borrower,
  lender,
  recipient,
  sig,
  offer,
  makeVault,
} from "./fixture";
import { discover, readLoan, eligible, unchanged } from "../../src/loan-data";
import { LOAN, decodeLoan } from "../../src/loan-wire";
import { GENESIS, PROGRAM } from "../../src/vault";
// @ts-expect-error Standalone JS server
import { createAppServer } from "../../server/index.mjs";
import { indexedBrowser, outageBrowser } from "./journey";

test("PostgreSQL index, delivery, recovery and browser reads", async (t) => {
  const database = "index_test_" + randomBytes(6).toString("hex");
  assert.ok(
    process.env.PGHOST?.startsWith("/") &&
      process.env.INDEX_TEST_PRIVATE === "yes",
    "Use a disposable local cluster",
  );
  execFileSync("createdb", [database]);
  const connect = () =>
    postgres({
      database,
      max: 1,
      connect_timeout: 2,
      connection: { statement_timeout: 2500 },
    });
  const db = connect(),
    reader = connect(),
    hook = connect(),
    writer = connect();
  t.after(async () => {
    for (const sql of [db, reader, hook, writer]) await sql.end();
    execFileSync("dropdb", [database]);
  });
  for (let i = 0; i < 2; i++)
    execFileSync(
      "psql",
      [
        "-X",
        "-q",
        "-v",
        "ON_ERROR_STOP=1",
        "-d",
        database,
        "-f",
        "scripts/chain/001.sql",
      ],
      { stdio: ["ignore", "ignore", "pipe"] },
    );
  await reader`set role chain_reader`;
  await writer`set role chain_worker`;
  await hook`set role chain_hook`;
  await assert.rejects(async () => reader`delete from chain.accounts`);
  await assert.rejects(async () => hook`select * from chain.accounts`);
  await assert.rejects(async () => reader`select chain.accept('fake','{}')`);
  await assert.rejects(async () => writer`delete from chain.accounts`);
  const bank = new Bank();
  const a = await offer(1n),
    invite = await offer(2n, 0, lender),
    active = await offer(3n, 1),
    receipt = await offer(4n, 4),
    vault = await makeVault();
  for (const row of [a, invite, active, receipt, vault]) bank.add(row);
  for (let i = 10; i < 37; i++) bank.add(await offer(BigInt(i)));
  const restart = (run = "first") => new Indexer(writer, run, bank.call);
  const index = restart();
  await assert.rejects(project(a.pubkey, PROGRAM, a.account, 100));
  await assert.rejects(project(invite.pubkey, LOAN, a.account, 100));
  await assert.rejects(
    project(a.pubkey, LOAN, { ...a.account, data: ["AAAA", "base64"] }, 100),
  );
  assert.equal(await index.reconcile(), 32);
  assert.equal(bank.calls.length, 6);
  await index.promote();
  const secret = randomBytes(32).toString("hex");
  let proxy = 0;
  const server = createAppServer({
    appOrigin: "http://localhost",
    log: () => {},
    rateLimit: 500,
    index: indexHandler(reader, { secret, db: hook }),
    fetchImpl: async (_url: string, opts: { body: string }) => {
      proxy++;
      const { id, method, params } = JSON.parse(opts.body);
      return Response.json({
        jsonrpc: "2.0",
        id,
        result: await bank.call(method, params),
      });
    },
  });
  await new Promise<void>((resolve) => server.listen(0, "127.0.0.1", resolve));
  t.after(() => server.close());
  const base = "http://127.0.0.1:" + server.address().port;
  server.prependListener(
    "request",
    (req: import("node:http").IncomingMessage) => {
      if (req.headers.host === new URL(base).host)
        req.headers.host = "localhost";
      if (req.headers.origin === base) req.headers.origin = "http://localhost";
    },
  );
  const api = (path: string) => fetch(base + "/api/index/" + path);
  const get = async (path: string) => {
    const response = await api(path);
    assert.equal(response.status, 200, path);
    return response.json();
  };
  const deliver = (body: unknown, token = secret) =>
    fetch(base + "/hooks/helius", {
      method: "POST",
      headers: { authorization: token, "content-type": "application/json" },
      body: JSON.stringify(body),
    });
  const push = async (...values: number[]) => {
    const response = await deliver(
      values.map((n) => ({ transaction: { signatures: [sig(n)] } })),
    );
    assert.equal(response.status, 200);
  };
  const counts = () =>
    db`select count(*)::int as n from chain.events`.then(([r]) => r.n);
  const resetRetry = () =>
    db`update chain.inbox set retry=now() where outcome is null`;
  const queue = () => db`select * from chain.inbox where outcome is null`;
  const list = "loans?wallet=" + lender;
  const notices = () => get("notifications?wallet=" + lender);
  const archive = (key: string) => get("history?address=" + key);
  const clock = async (time: bigint) => {
    bank.time = time;
    bank.slot++;
    await index.reconcile();
  };
  const urls = [
    list,
    list + "&view=mine",
    list + "&view=offers",
    "vaults?wallet=" + borrower,
  ];
  bank.calls = [];
  const then = performance.now();
  await Promise.all([
    discover(bank),
    discover(bank, lender, true),
    discover(bank, lender),
    discover(bank, lender, true),
    discover(bank, lender, true),
    bank.myVaults(borrower),
    bank.reserve(),
  ]);
  const old = bank.calls.length,
    elapsed = performance.now() - then;
  assert.equal(old, 29);
  bank.calls = [];
  const start = performance.now();
  const pages = await Promise.all(urls.map(get));
  console.log({
    accounts: bank.entries.size,
    formerCalls: old,
    formerFixtureMs: elapsed,
    indexHttpMs: performance.now() - start,
    indexResponseBytes: Buffer.byteLength(JSON.stringify(pages)),
    indexRPC: proxy,
  });
  assert.equal(pages[0].invitations, 1);
  assert.equal(pages[1].rows[0].address, active.pubkey);
  assert.equal(
    (await get(list + "&view=mine&role=lender&status=Active")).rows.length,
    1,
  );
  assert.equal((await get("invitations?wallet=" + lender)).invitations, 1);
  assert.equal((await get("status")).meta.stale, true); // Simulated clock far behind host.
  const plan = await db`explain (analyze,buffers,format json)
 select address,deadline from chain.accounts where generation='first' and program=${LOAN} and phase='Open'
 and invited=${"11111111111111111111111111111111"} and deadline>250 and seq<=100
 order by deadline,address limit 13`;
  const explain = plan[0]["QUERY PLAN"][0];
  assert.equal(explain.Plan["Actual Rows"], 13);
  console.log({
    plan: explain.Plan["Node Type"],
    source: explain.Plan.Plans[0]["Node Type"],
    ms: explain["Execution Time"],
  });
  assert.equal(pages[2].rows[0].address, invite.pubkey);
  assert.equal(pages[3].rows[0].address, vault.pubkey);
  assert.equal(
    (await get("vaults?role=backup&wallet=" + lender)).rows.length,
    1,
  );
  assert.equal(
    (await get("vaults?role=recipient&wallet=" + recipient)).rows.length,
    1,
  );
  assert.equal((await get("loans?by=299")).rows.length, 0);
  assert.equal(
    (await get("loans?principal=SOL&collateral=USDC&sort=latest")).rows.length,
    12,
  );
  assert.equal((await archive(receipt.pubkey)).archive.terms, null);
  assert.equal((await notices()).rows.length, 3);
  for (const path of [
    "loans?limit=0",
    "loans?limit=200",
    "loans?view=mine",
    "vaults?wallet=bad",
    "loans?sort=bad",
    "loans?cursor=abc",
    "loans?limit=2&limit=1",
  ])
    assert.equal((await api(path)).status, 400);
  assert.equal(
    (
      await fetch(base + "/api/index/status", {
        headers: { origin: "https://other.invalid" },
      })
    ).status,
    403,
  );
  assert.equal(proxy + bank.calls.length, 0);
  const first = pages[0];
  const added = await offer(55n);
  bank.add(added);
  bank.add(await makeVault(2n));
  await index.reconcile();
  bank.calls = [];
  const vaultQuery = "vaults?limit=1&wallet=" + borrower;
  const head = await get(vaultQuery);
  assert.ok(head.next);
  const tail = await get(vaultQuery + "&cursor=" + head.next);
  assert.notEqual(head.rows[0].address, tail.rows[0].address);
  const seen = new Set<string>();
  let page = first;
  while (true) {
    for (const row of page.rows) {
      assert.ok(!seen.has(row.address));
      seen.add(row.address);
    }
    if (!page.next) break;
    page = await get(list + "&cursor=" + page.next);
  }
  assert.equal(seen.size, 28);
  assert.ok(!seen.has(added.pubkey));
  assert.equal(proxy + bank.calls.length, 0);
  await indexedBrowser(base, borrower, lender);
  assert.equal(proxy, 0);
  assert.equal((await deliver([], "denied")).status, 403);
  for (const bad of [
    [],
    [{}],
    [{ transaction: { signatures: ["bad"] } }],
    Array(33).fill({}),
  ])
    assert.equal((await deliver(bad)).status, 400);
  assert.equal((await deliver("x".repeat(530000))).status, 413);
  await db`insert into chain.inbox(scope,signature) select ${scope},i::text from generate_series(1,10000) i`;
  assert.equal(
    (await deliver([{ transaction: { signatures: [sig(1)] } }])).status,
    503,
  );
  await db`delete from chain.inbox`;
  const accepted = performance.now();
  await push(1, 1);
  console.log({ duplicateAcceptMs: performance.now() - accepted });
  await push(1);
  assert.equal((await queue()).length, 1);
  await assert.rejects(restart().hint()); // not finalized
  await resetRetry();
  bank.transactions.set(sig(1), a.tx(1));
  bank.genesis = "wrong";
  await assert.rejects(index.hint());
  await resetRetry();
  bank.genesis = GENESIS;
  bank.fail = true;
  await assert.rejects(index.hint());
  await resetRetry();
  await assert.rejects(index.reconcile());
  assert.equal((await get("status")).meta.stale, true);
  bank.fail = false;
  // Abort after the event write, before the ack update. Both must roll back.
  await db`alter table chain.inbox add constraint abort_ack check(outcome is null)`;
  await assert.rejects(restart().hint());
  assert.equal(await counts(), 0);
  await db`alter table chain.inbox drop constraint abort_ack`;
  await resetRetry();
  await restart().hint();
  await push(1);
  await restart().hint();
  assert.equal(await counts(), 1);
  assert.equal((await queue()).length, 0);
  const failed = a.tx(2),
    wrong = a.tx(3);
  failed.meta.err = "failure";
  wrong.transaction.message.accountKeys[0] = recipient;
  bank.transactions.set(sig(2), failed);
  bank.transactions.set(sig(3), wrong);
  await push(2, 3);
  await index.hint();
  await index.hint();
  assert.equal(await counts(), 1);
  const oldLoan = await decodeLoan(a.pubkey, a.account);
  const closed = await offer(1n, 4);
  bank.add(closed);
  // Omit repayment hook. Live detail and pre-sign comparison must still reject an old offer.
  const direct = await readLoan(bank, a.pubkey);
  assert.throws(() => unchanged(oldLoan, direct.loan));
  assert.deepEqual(eligible(direct.loan, lender, direct.now), []);
  bank.history.set(a.pubkey, [sig(4), sig(1)]);
  bank.transactions.set(sig(4), a.tx(4, 4));
  const focus = async (key: string) =>
    db`update chain.accounts set next_scan=case when address=${key} then now() else now()+interval '1 hour' end`;
  await clock(299n);
  await focus(a.pubkey);
  bank.fail = true;
  await assert.rejects(index.history());
  bank.fail = false;
  await focus(a.pubkey);
  await restart().history();
  assert.equal(await counts(), 2);
  const newHead = (
    await db`select head_sig from chain.accounts where address=${a.pubkey}`
  )[0].head_sig;
  await focus(a.pubkey);
  bank.calls = [];
  await restart().history();
  assert.equal(bank.calls.filter((x) => x === "getTransaction").length, 0);
  assert.equal(newHead, sig(4));
  const one = await get("history?limit=1&address=" + a.pubkey);
  assert.ok(one.next);
  assert.notEqual(
    (await get("history?limit=1&address=" + a.pubkey + "&cursor=" + one.next))
      .rows[0].signature,
    one.rows[0].signature,
  );
  assert.equal((await archive(a.pubkey)).archive.origin, sig(1));
  assert.ok((await archive(a.pubkey)).archive.terms);
  assert.equal(
    (await get(list + "&view=mine&status=Repaid")).rows.find(
      (r: { address: string }) => r.address === a.pubkey,
    ).data,
    closed.account.data[0],
  );
  await push(4);
  await index.hint();
  await push(5);
  bank.transactions.set(sig(5), a.tx(5, 3, 71));
  await index.hint();
  assert.equal((await archive(a.pubkey)).rows.length, 3);
  assert.equal(
    (await notices()).rows.filter(
      (r: { address: string }) => r.address === a.pubkey,
    ).length,
    1,
  );
  assert.equal((await get(list)).invitations, 1);
  await clock(300n);
  assert.equal((await get(list)).invitations, 0);
  assert.match(JSON.stringify(await notices()), /Collateral claim ready/);
  await clock(301n);
  assert.equal((await get(list)).rows.length, 0);
  bank.entries.delete(a.pubkey);
  await assert.rejects(index.reconcile());
  bank.add(closed);
  assert.ok((await archive(a.pubkey)).archive.terms);
  // Six entries plus restart exercise the durable 'before' cursor.
  const numbers = [11, 10, 9, 8, 7, 6];
  for (const n of numbers)
    bank.transactions.set(sig(n), receipt.tx(n, n === 6 ? 0 : 7));
  bank.history.set(receipt.pubkey, numbers.map(sig));
  await focus(receipt.pubkey);
  await index.history();
  assert.equal((await archive(receipt.pubkey)).rows.length, 5);
  await focus(receipt.pubkey);
  await restart().history();
  assert.equal((await archive(receipt.pubkey)).rows.length, 6);
  assert.equal((await archive(receipt.pubkey)).archive.origin, sig(6));
  // An archive miss is not a fabricated create event, an empty reply or a successful cursor step.
  bank.history.set(invite.pubkey, [sig(22)]);
  await focus(invite.pubkey);
  await assert.rejects(index.history());
  assert.equal(
    (
      await db`select head_sig from chain.accounts where address=${invite.pubkey}`
    )[0].head_sig,
    null,
  );
  await db`update chain.accounts set errors=3 where address=${invite.pubkey}`;
  await focus(invite.pubkey);
  await restart().history();
  assert.equal((await archive(invite.pubkey)).archive.gap, true);
  assert.equal((await archive(invite.pubkey)).archive.origin, null);
  const green = restart("green");
  await green.reconcile();
  await assert.rejects(green.promote());
  assert.equal((await get("status")).meta.generation, "first");
  for (const key of [a.pubkey, receipt.pubkey]) {
    await db`update chain.accounts set next_scan=case when generation='green' and address=${key} then now() else now()+interval '1 hour' end`;
    await green.history();
    if (key === receipt.pubkey) {
      await db`update chain.accounts set next_scan=now() where generation='green' and address=${key}`;
      await green.history();
    }
  }
  await green.promote();
  assert.equal((await get("status")).meta.generation, "green");
  assert.equal((await archive(a.pubkey)).rows.length, 3);
  assert.equal((await api(list + "&cursor=" + first.next)).status, 400);
  await reader.end();
  assert.equal((await api("loans")).status, 503);
  bank.time = 250n;
  await outageBrowser(base);
  assert.ok(proxy > 0);
});
