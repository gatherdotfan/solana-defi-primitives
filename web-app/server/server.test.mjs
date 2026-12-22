import { request as httpRequest } from "node:http";
import { test } from "node:test";
import assert from "node:assert/strict";
import { mkdtemp, mkdir, writeFile, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { createAppServer, createRateLimiter } from "./index.mjs";
const genesis = "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG";
async function fixture(t, options = {}) {
  const dist = await mkdtemp(join(tmpdir(), "solo-vault-server-"));
  await mkdir(join(dist, "assets"));
  await writeFile(
    join(dist, "index.html"),
    "<!doctype html><title>Test</title>",
  );
  await writeFile(join(dist, "assets", "app.js"), "export const ok=true;");
  const logs = [];
  const requests = [];
  const server = createAppServer({
    dist,
    appOrigin: "http://localhost",
    log: (x) => logs.push(x),
    fetchImpl: async (url, request) => {
      const body = JSON.parse(request.body);
      requests.push(body.method);
      return Response.json({
        jsonrpc: "2.0",
        id: body.id,
        result: body.method === "getGenesisHash" ? genesis : 123,
      });
    },
    ...options,
  });
  await new Promise((resolve) => server.listen(0, "127.0.0.1", resolve));
  t.after(async () => {
    server.closeAllConnections();
    await new Promise((resolve) => server.close(resolve));
    await rm(dist, { recursive: true, force: true });
  });
  const base = `http://127.0.0.1:${server.address().port}`;
  const request = (path, init = {}) =>
    new Promise((resolve, reject) => {
      const request = httpRequest(
        base + path,
        {
          method: init.method ?? "GET",
          signal: init.signal,
          headers: { Host: "localhost", ...init.headers },
        },
        (response) => {
          const chunks = [];
          response.on("data", (chunk) => chunks.push(chunk));
          response.on("end", () =>
            resolve(
              new Response(Buffer.concat(chunks), {
                status: response.statusCode,
                headers: response.headers,
              }),
            ),
          );
        },
      );
      request.on("error", reject);
      request.end(init.body);
    });
  const rpc = (method = "getBlockHeight", headers = {}) =>
    request("/rpc", {
      method: "POST",
      headers: {
        Origin: "http://localhost",
        "Content-Type": "application/json",
        ...headers,
      },
      body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params: [] }),
    });
  return { request, rpc, logs, requests };
}
test("production headers, static allowlist, caching and no source/key exposure", async (t) => {
  const { request } = await fixture(t);
  const html = await request("/");
  assert.equal(html.status, 200);
  assert.match(
    html.headers.get("content-security-policy"),
    /frame-ancestors 'none'/,
  );
  assert.match(
    html.headers.get("content-security-policy"),
    /connect-src 'self'/,
  );
  assert.equal(html.headers.get("x-content-type-options"), "nosniff");
  assert.equal(html.headers.get("cache-control"), "no-store");
  assert.equal(
    (await request("/assets/app.js")).headers.get("cache-control"),
    "public, max-age=31536000, immutable",
  );
  for (const path of [
    "/src/main.ts",
    "/wallets/devnet-deployer.json",
    "/.env",
    "/server/index.mjs",
    "/assets/%2e%2e/%2e%2e/wallets/devnet-deployer.json",
  ])
    assert.equal((await request(path)).status, 404, path);
  assert.equal(
    (await request("/", { headers: { Host: "attacker.invalid" } })).status,
    403,
  );
});
test("RPC proxy rejects foreign origins, unsupported methods and batches", async (t) => {
  const { request, rpc, requests } = await fixture(t);
  assert.equal(
    (await rpc("getBlockHeight", { Origin: "https://attacker.invalid" }))
      .status,
    403,
  );
  assert.equal((await rpc("requestAirdrop")).status, 400);
  assert.equal(
    (
      await request("/rpc", {
        method: "POST",
        headers: {
          Origin: "http://localhost",
          "Content-Type": "application/json",
        },
        body: "[]",
      })
    ).status,
    400,
  );
  assert.equal((await request("/rpc", { method: "GET" })).status, 405);
  assert.equal(
    (
      await request("/rpc", {
        method: "POST",
        headers: {
          Origin: "http://localhost",
          "Content-Type": "application/json",
        },
        body: "x".repeat(65_537),
      })
    ).status,
    413,
  );
  assert.equal(requests.length, 0);
});
test("devnet readiness guard, bounded rate limit and redacted access logs", async (t) => {
  const { rpc, requests, logs } = await fixture(t, { rateLimit: 2 });
  assert.equal((await rpc()).status, 200);
  assert.equal((await rpc()).status, 200);
  assert.equal((await rpc()).status, 429);
  assert.equal(requests.filter((x) => x === "getGenesisHash").length, 1);
  assert(
    logs.every(
      (x) =>
        !x.includes("getBlockHeight") &&
        !x.includes("params") &&
        !x.includes("localhost"),
    ),
  );
});
test("wrong genesis fails closed before forwarding the requested RPC", async (t) => {
  let count = 0;
  const { rpc } = await fixture(t, {
    fetchImpl: async () => {
      count++;
      return Response.json({ result: "wrong-network" });
    },
  });
  assert.equal((await rpc()).status, 503);
  assert.equal(count, 1);
});
test("upstream errors and credentials are not forwarded or logged", async (t) => {
  const { rpc, logs } = await fixture(t, {
    rpcUrl: "https://rpc.example.invalid/?api-key=TEST_SECRET",
    fetchImpl: async (_url, req) => {
      if (JSON.parse(req.body).method === "getGenesisHash")
        return Response.json({ result: genesis });
      return Response.json({
        error: { code: -32000, message: "TEST_SECRET upstream URL" },
      });
    },
  });
  const response = await rpc();
  assert.equal(response.status, 200);
  assert(!(await response.text()).includes("TEST_SECRET"));
  assert(!logs.join("").includes("TEST_SECRET"));
});
test("readiness and proxy responses have size limits", async (t) => {
  const { rpc } = await fixture(t, {
    fetchImpl: async () => Response.json({ result: "x".repeat(20_000) }),
  });
  assert.equal((await rpc()).status, 503);
});
test("rate limiter recovers after a full bucket map expires", () => {
  let time = 0;
  const limit = createRateLimiter({ capacity: 3, limit: 2, now: () => time });
  assert(limit("a"));
  assert(limit("b"));
  assert(limit("c"));
  assert.equal(limit("d"), false);
  time = 60_001;
  assert.equal(limit("d"), true);
  assert(limit("d"));
  assert.equal(limit("d"), false);
});

test("discovery proxy permits only wallet-filtered Solo Vault queries", async (t) => {
  const { request } = await fixture(t);
  const query = async (params) =>
    request("/rpc", {
      method: "POST",
      headers: {
        Origin: "http://localhost",
        "Content-Type": "application/json",
      },
      body: JSON.stringify({
        jsonrpc: "2.0",
        id: 1,
        method: "getProgramAccounts",
        params,
      }),
    });
  const program = "GfwsbvZxLU4Jyyw7StcFBzTAvMh7ztPdn9VkYZE4xLgw";
  const options = {
    encoding: "base64",
    commitment: "confirmed",
    filters: [
      { dataSize: 115 },
      { memcmp: { offset: 42, bytes: "11111111111111111111111111111111" } },
    ],
  };
  assert.equal((await query([program, options])).status, 200);
  assert.equal(
    (await query([program, { ...options, filters: [] }])).status,
    400,
  );
  assert.equal(
    (await query(["11111111111111111111111111111111", options])).status,
    400,
  );
  assert.equal(
    (
      await query([
        program,
        {
          ...options,
          filters: [
            { dataSize: 115 },
            {
              memcmp: { offset: 0, bytes: "11111111111111111111111111111111" },
            },
          ],
        },
      ])
    ).status,
    400,
  );
});
test("only explicit product pages serve the application on direct navigation", async (t) => {
  const { request } = await fixture(t);
  for (const path of [
    "/vaults",
    "/vaults/",
    "/vaults?wallet=example",
    "/verify",
    "/verify/",
    "/loans",
    "/loans/",
    "/loans/mine",
    "/loans/new",
    "/loans/" + "1".repeat(32),
    "/vaults/new",
    "/vaults/new/",
    "/vaults/" + "1".repeat(32),
  ]) {
    const response = await request(path);
    assert.equal(response.status, 200);
    assert.match(await response.text(), /<title>Test/);
    assert.equal(response.headers.get("cache-control"), "no-store");
    assert.equal((await request(path, { method: "HEAD" })).status, 200);
    assert.equal((await request(path, { method: "POST" })).status, 405);
  }
  for (const path of [
    "/verify/nope",
    "/loans/nope",
    "/vaults/other",
    "/vaults/new/file",
    "/vaults/.env",
    "/vaults/" + "0".repeat(44),
    "/anything",
  ])
    assert.equal((await request(path)).status, 404);
});
test("Solo Loan RPC scope accepts only the expected filters and bounded history shapes", async (t) => {
  const { request } = await fixture(t);
  const program = "62DQiA9GMgbBFTztCxdq82szSbdyUzy8skaaABa4fqFV";
  const invoke = async (method, params) =>
    (
      await request("/rpc", {
        method: "POST",
        headers: {
          Origin: "http://localhost",
          "Content-Type": "application/json",
        },
        body: JSON.stringify({ jsonrpc: "2.0", id: 2, method, params }),
      })
    ).status;
  const query = (filters) =>
    invoke("getProgramAccounts", [
      program,
      { encoding: "base64", commitment: "confirmed", filters },
    ]);
  const pub = [
    { dataSize: 224 },
    { memcmp: { offset: 9, bytes: "1" } },
    { memcmp: { offset: 160, bytes: "1".repeat(32) } },
  ];
  assert.equal(await query(pub), 200);
  assert.equal(await query(pub.slice(0, 2)), 400);
  assert.equal(
    await query([
      ...pub.slice(0, 2),
      { memcmp: { offset: 160, bytes: program } },
    ]),
    400,
  );
  assert.equal(
    await query([
      { dataSize: 224 },
      { memcmp: { offset: 160, bytes: program } },
    ]),
    200,
  );
  assert.equal(
    await query([
      { dataSize: 144 },
      { memcmp: { offset: 160, bytes: program } },
    ]),
    400,
  );
  for (const offset of [16, 48])
    for (const dataSize of [144, 224])
      assert.equal(
        await query([{ dataSize }, { memcmp: { offset, bytes: program } }]),
        200,
      );
  assert.equal(
    await query([
      { dataSize: 224 },
      { memcmp: { offset: 80, bytes: program } },
    ]),
    400,
  );
  for (const limit of [50, 1000])
    assert.equal(
      await invoke("getSignaturesForAddress", [
        program,
        { limit, commitment: "finalized" },
      ]),
      limit === 50 ? 200 : 400,
    );
  for (const encoding of ["json", "base64"])
    assert.equal(
      await invoke("getTransaction", [
        "1".repeat(64),
        {
          encoding,
          commitment: "finalized",
          maxSupportedTransactionVersion: 1,
        },
      ]),
      encoding === "json" ? 200 : 400,
    );
  assert.equal(
    await invoke("getFeeForMessage", ["AQID", { commitment: "confirmed" }]),
    200,
  );
  assert.equal(
    await invoke("getFeeForMessage", [
      "z".repeat(2049),
      { commitment: "confirmed" },
    ]),
    400,
  );
});

test("target health checks bypass Host only for exact liveness", async (t) => {
  const { request, requests } = await fixture(t);
  const headers = { Host: "10.0.0.1:4175" };
  assert.equal((await request("/healthz", { headers })).status, 200);
  for (const path of ["/", "/rpc", "/readyz", "/healthz?x=1"])
    assert.equal((await request(path, { headers })).status, 403);
  assert.equal(requests.length, 0);
});

test("RPC admission is bounded and released after upstream failure", async (t) => {
  let release;
  let entered;
  let started = new Promise((resolve) => {
    entered = resolve;
  });
  const { rpc } = await fixture(t, {
    maxConcurrentRpc: 1,
    fetchImpl: async (_url, req) => {
      if (JSON.parse(req.body).method === "getGenesisHash")
        return Response.json({ result: genesis });
      entered();
      await new Promise((resolve) => {
        release = resolve;
      });
      throw new Error("private provider failure");
    },
  });
  const first = rpc();
  await started;
  assert.equal((await rpc()).status, 503);
  release();
  assert.equal((await first).status, 503);
  started = new Promise((resolve) => {
    entered = resolve;
  });
  const next = rpc();
  await started;
  release();
  assert.equal((await next).status, 503);
});

test("aggregate RPC budget is independent of forwarded IP headers", async (t) => {
  const { rpc } = await fixture(t, { globalRateLimit: 1 });
  assert.equal((await rpc()).status, 200);
  const busy = await rpc("getBlockHeight", { "X-Forwarded-For": "192.0.2.1" });
  assert.equal(busy.status, 503);
  assert.equal(busy.headers.get("retry-after"), "1");
});

test("invalid runtime budgets fail at startup", () => {
  for (const value of [0, -1, NaN, 1.5, Infinity])
    assert.throws(
      () => createAppServer({ maxConcurrentRpc: value }),
      /Invalid server limit/,
    );
});

test("direct clients cannot choose their rate key with forwarding headers", async (t) => {
  const { rpc } = await fixture(t, { rateLimit: 1 });
  assert.equal(
    (await rpc("getBlockHeight", { "X-Solo-Viewer-IP": "192.0.2.1" })).status,
    200,
  );
  assert.equal(
    (
      await rpc("getBlockHeight", {
        "X-Solo-Viewer-IP": "192.0.2.2",
        "X-Forwarded-For": "192.0.2.3",
      })
    ).status,
    429,
  );
});

test("only pinned ingress peers supply one viewer IP and equivalent addresses share a bucket", async (t) => {
  const { rpc, requests } = await fixture(t, {
    trustedIngress: "127.0.0.1",
    rateLimit: 1,
  });
  const viewer = (address) =>
    rpc("getBlockHeight", { "X-Solo-Viewer-IP": address });
  assert.equal(
    (await rpc("getBlockHeight", { "X-Forwarded-For": "192.0.2.1" })).status,
    403,
  );
  for (const value of [
    "",
    "192.0.2.1:8080",
    "not-an-ip",
    "fe80::1%1",
    "192.0.2.1,192.0.2.2",
    ["192.0.2.1", "192.0.2.2"],
  ]) {
    assert.equal((await viewer(value)).status, 403);
  }
  assert.equal(requests.length, 0);
  assert.equal((await viewer("192.0.2.1")).status, 200);
  assert.equal((await viewer("::ffff:192.0.2.1")).status, 429);
  assert.equal((await viewer("192.0.2.2")).status, 200);
  assert.equal((await viewer("2001:0db8::1")).status, 200);
  assert.equal((await viewer("2001:db8:0::1")).status, 429);
  const other = await fixture(t, { trustedIngress: "192.0.2.42" });
  assert.equal(
    (await other.rpc("getBlockHeight", { "X-Solo-Viewer-IP": "192.0.2.2" }))
      .status,
    403,
  );
  for (const value of ["", "*", "127.0.0.1,", "0.0.0.0", "::", "127.0.0.1/8"])
    assert.throws(
      () => createAppServer({ trustedIngress: value }),
      /explicit peer/,
    );
});

test("authenticated hook admission is isolated from public reads and released on failure", async (t) => {
  let count = 0;
  let entered, release;
  const started = new Promise((resolve) => {
    entered = resolve;
  });
  const index = Object.assign(
    async (_req, url) => {
      if (url.pathname === "/hooks/helius" && ++count === 1) {
        entered();
        await new Promise((resolve) => {
          release = resolve;
        });
        throw Error("temporary fixture error");
      }
      return [200, {}];
    },
    { authorizeHook: (req) => req.headers.authorization === "fixture" },
  );
  const { request, rpc } = await fixture(t, {
    rateLimit: 1,
    globalRateLimit: 1,
    hookLimit: 2,
    maxConcurrentHooks: 1,
    index,
  });
  const hook = (authorization = "fixture") =>
    request("/hooks/helius", { method: "POST", headers: { authorization } });
  assert.equal((await hook("missing")).status, 403);
  assert.equal(count, 0);
  assert.equal((await request("/api/index/one")).status, 200);
  assert.equal((await request("/api/index/two")).status, 429);
  const first = hook();
  await started;
  try {
    assert.equal((await hook()).status, 429);
    assert.equal((await rpc()).status, 200);
  } finally {
    release();
  }
  assert.equal((await first).status, 503);
  assert.equal((await hook()).status, 200);
  assert.equal((await hook()).status, 429);
  assert.equal(count, 2);
});

test("witness uses the pinned second operator, accepts narrowly scoped reads only and shares RPC caps", async (t) => {
  const post = (f, method, params = []) =>
    f.request("/witness", {
      method: "POST",
      headers: {
        Origin: "http://localhost",
        "Content-Type": "application/json",
      },
      body: JSON.stringify({ jsonrpc: "2.0", id: 9, method, params }),
    });
  for (const rpcUrl of [
    undefined,
    "https://api.devnet.solana.com/?a=1",
    "https://example.invalid",
    "https://devnet.helius-rpc.com:444/",
  ]) {
    const f = await fixture(t, { rpcUrl });
    const unavailable = await post(f, "getGenesisHash");
    assert.equal(unavailable.status, 503);
    assert.equal(
      unavailable.headers.get("X-Solo-Verification"),
      "unconfigured",
    );
    assert.equal(f.requests.length, 0);
  }
  let reads = 0;
  const f = await fixture(t, {
    rpcUrl: "https://devnet.helius-rpc.com/",
    globalRateLimit: 5,
    fetchImpl: async (url, init) => {
      assert.equal(init.redirect, "error");
      const body = JSON.parse(init.body);
      if (body.id === 9) {
        assert.equal(url.href, "https://api.devnet.solana.com/");
        reads++;
      }
      return Response.json({ jsonrpc: "2.0", id: body.id, result: genesis });
    },
  });
  assert.equal((await post(f, "sendTransaction")).status, 400);
  assert.equal((await post(f, "getProgramAccounts")).status, 400);
  assert.equal(
    (
      await post(f, "isBlockhashValid", [
        "1".repeat(32),
        { commitment: "confirmed" },
      ])
    ).status,
    400,
  );
  assert.equal((await post(f, "getGenesisHash")).status, 200);
  assert.equal(
    (
      await post(f, "isBlockhashValid", [
        "1".repeat(32),
        { commitment: "confirmed", minContextSlot: 3 },
      ])
    ).status,
    200,
  );
  assert.equal(reads, 2);
  assert.equal((await f.rpc()).status, 503);
});

test("disconnect cancels an RPC read and releases its admission slot", async (t) => {
  let started, cancelled;
  const start = new Promise((resolve) => {
    started = resolve;
  });
  const end = new Promise((resolve) => {
    cancelled = resolve;
  });
  let first = true;
  const { request, rpc } = await fixture(t, {
    maxConcurrentRpc: 1,
    fetchImpl: async (_url, init) => {
      const { id, method } = JSON.parse(init.body);
      if (method === "getGenesisHash")
        return Response.json({ jsonrpc: "2.0", id, result: genesis });
      if (first) {
        first = false;
        started();
        await new Promise((resolve) =>
          init.signal.addEventListener("abort", resolve, { once: true }),
        );
        cancelled();
        throw Error("cancelled");
      }
      return Response.json({ jsonrpc: "2.0", id, result: 123 });
    },
  });
  const abort = new AbortController();
  const reading = request("/rpc", {
    signal: abort.signal,
    method: "POST",
    headers: { Origin: "http://localhost", "Content-Type": "application/json" },
    body: JSON.stringify({
      jsonrpc: "2.0",
      id: 2,
      method: "getBlockHeight",
      params: [],
    }),
  });
  await start;
  abort.abort();
  await assert.rejects(reading, { name: "AbortError" });
  await end;
  assert.equal((await rpc()).status, 200);
});

test("hosted origins require explicit ingress even when embedded", () => {
  assert.throws(
    () => createAppServer({ appOrigin: "https://example.invalid" }),
    /requires trusted ingress/,
  );
});

test("an upstream outage cannot set the server-owned browse-only marker", async (t) => {
  const f = await fixture(t, {
    rpcUrl: "https://devnet.helius-rpc.com/",
    fetchImpl: async (url) =>
      url.hostname === "api.devnet.solana.com"
        ? new Response("fixture", {
            status: 503,
            headers: { "X-Solo-Verification": "unconfigured" },
          })
        : Response.json({ result: genesis }),
  });
  const response = await f.request("/witness", {
    method: "POST",
    headers: { Origin: "http://localhost", "Content-Type": "application/json" },
    body: JSON.stringify({
      jsonrpc: "2.0",
      id: 1,
      method: "getGenesisHash",
      params: [],
    }),
  });
  assert.equal(response.status, 502);
  assert.equal(response.headers.get("X-Solo-Verification"), null);
  assert(!(await response.text()).includes("fixture"));
});
