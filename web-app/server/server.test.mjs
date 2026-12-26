import { request as httpRequest } from "node:http";
import { test } from "node:test";
import assert from "node:assert/strict";
import { mkdtemp, mkdir, writeFile, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { createAppServer, createRateLimiter } from "./index.mjs";
const genesis = "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG";
async function fixture(t, options = {}) {
  const dist = await mkdtemp(join(tmpdir(), "solo-loan-server-"));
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

test("only explicit product pages serve the application on direct navigation", async (t) => {
  const { request } = await fixture(t);
  for (const path of [
    "/verify",
    "/verify/",
    "/terms",
    "/terms/",
    "/loans",
    "/loans/",
    "/loans?wallet=example",
    "/loans/mine",
    "/loans/offers",
    "/loans/new",
    "/loans/" + "1".repeat(32),
    "/loans/new/",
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
    "/terms/nope",
    "/loans/nope",
    "/loans/new/file",
    "/loans/.env",
    "/loans/" + "0".repeat(44),
    "/anything",
    // Pages and routes that this server does not have.
    "/vaults",
    "/vaults/",
    "/vaults/new",
    "/vaults/" + "1".repeat(32),
    "/api/index/vaults",
    "/hooks/helius",
  ]) {
    const plain = await request(path);
    assert.equal(plain.status, 404, path);
    assert.deepEqual(await plain.json(), { error: "Not found" });
    // A browser gets the app, which shows its own page for a wrong address.
    const html = await request(path, { headers: { Accept: "text/html,*/*" } });
    assert.equal(html.status, 404, path);
    assert.match(html.headers.get("content-type"), /^text\/html/);
    assert.equal(
      await html.text(),
      await (await request("/")).text(),
      "only the start page, never another file",
    );
  }
  // A missing file stays a plain error, also for a browser.
  const file = await request("/assets/none.js", {
    headers: { Accept: "text/html" },
  });
  assert.equal(file.status, 404);
  assert.deepEqual(await file.json(), { error: "Not found" });
});
const loanProgram = "8aDAy3oHo9E6DEqE2iLKgdVH8eFRd1qfnzZYXYTiHo6K";
const oldLoanProgram = "62DQiA9GMgbBFTztCxdq82szSbdyUzy8skaaABa4fqFV";
const vaultProgram = "GfwsbvZxLU4Jyyw7StcFBzTAvMh7ztPdn9VkYZE4xLgw";
const someWallet = "7WUn1YVXkBmsG1wBg2zpbVRCEqKfLVQXqvKRgtNA7oqq";
const systemProgram = "1".repeat(32);

// Every search that must be refused, for both servers.
function refusedLoanSearches() {
  const options = { encoding: "base64", commitment: "confirmed" };
  const size = { dataSize: 129 };
  const at = (offset, bytes) => ({ memcmp: { offset, bytes } });
  const open = [size, at(0, "2")];
  const mine = [size, at(47, someWallet)];
  const filters = [
    undefined,
    null,
    {},
    [],
    [size],
    [at(0, "2")],
    [at(47, someWallet)],
    // The order and the number are fixed.
    [at(0, "2"), size],
    [...open, at(47, someWallet)],
    [...mine, at(79, someWallet)],
    [...open, size],
    [size, null],
    [size, {}],
    [size, size],
    // Only open offers can be listed without a wallet. "2" is the byte 1.
    ...["", "1", "3", "4", "5", "6", "22", 2, null, undefined, ["2"]].map(
      (bytes) => [size, at(0, bytes)],
    ),
    [size, at(0, someWallet)],
    ...["0", null, undefined, -1, 0.5].map((offset) => [size, at(offset, "2")]),
    // A wallet is searched only as borrower or lender.
    ...[1, 2, 3, 9, 16, 31, 39, 46, 48, 78, 80, 111, 119, 120, 128, 160].map(
      (offset) => [size, at(offset, someWallet)],
    ),
    ...["47", "79", -47, 47.5, null, undefined].map((offset) => [
      size,
      at(offset, someWallet),
    ]),
    ...[47, 79].flatMap((offset) =>
      [
        systemProgram,
        "2",
        "",
        "0".repeat(44),
        "1".repeat(31),
        someWallet + "1",
        someWallet + " ",
        [someWallet],
        null,
        undefined,
      ].map((bytes) => [size, at(offset, bytes)]),
    ),
    // Only accounts of the size of a loan. 224 and 144 were the old program.
    ...[0, 115, 128, 130, 144, 165, 224, "129", null, undefined].flatMap(
      (dataSize) => [
        [{ dataSize }, at(0, "2")],
        [{ dataSize }, at(47, someWallet)],
      ],
    ),
  ].map((f) => [loanProgram, { ...options, filters: f }]);
  const good = { ...options, filters: open };
  return [
    ...filters,
    [],
    [loanProgram],
    [loanProgram, null],
    [loanProgram, good, {}],
    [loanProgram, { ...good, dataSlice: { offset: 0, length: 0 } }],
    [loanProgram, { ...good, withContext: true }],
    [loanProgram, { ...good, minContextSlot: 1 }],
    [loanProgram, { filters: open, encoding: "base64" }],
    [loanProgram, { filters: open, commitment: "confirmed" }],
    ...["jsonParsed", "base58", "base64+zstd"].map((encoding) => [
      loanProgram,
      { ...good, encoding },
    ]),
    ...["processed", "finalized"].map((commitment) => [
      loanProgram,
      { ...good, commitment },
    ]),
    // Other programs, among them the previous loan program, the USDC token
    // program and a vault program that this server once allowed.
    ...[
      oldLoanProgram,
      systemProgram,
      "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA",
      vaultProgram,
      someWallet,
      null,
      [loanProgram],
    ].flatMap((program) => [
      [program, good],
      [program, { ...options, filters: mine }],
    ]),
    // The exact vault searches that were once allowed.
    ...[10, 42, 74].map((offset) => [
      vaultProgram,
      { ...options, filters: [{ dataSize: 115 }, at(offset, someWallet)] },
    ]),
    // The exact searches of the previous program.
    [
      oldLoanProgram,
      {
        ...options,
        filters: [{ dataSize: 224 }, at(9, "1"), at(160, systemProgram)],
      },
    ],
    [
      loanProgram,
      {
        ...options,
        filters: [{ dataSize: 224 }, at(9, "1"), at(160, systemProgram)],
      },
    ],
  ];
}
const poster =
  (f, path) =>
  (method, params = []) =>
    f.request(path, {
      method: "POST",
      headers: {
        Origin: "http://localhost",
        "Content-Type": "application/json",
      },
      body: JSON.stringify({ jsonrpc: "2.0", id: 2, method, params }),
    });

for (const path of ["/rpc", "/witness"])
  test(
    "loan searches on " + path + " accept only the three fixed filters",
    async (t) => {
      const forwarded = [];
      const f = await fixture(t, {
        rpcUrl: "https://devnet.helius-rpc.com/",
        rateLimit: 10_000,
        globalRateLimit: 10_000,
        fetchImpl: async (url, init) => {
          const body = JSON.parse(init.body);
          if (body.method !== "getGenesisHash")
            forwarded.push([url.hostname, body.method, body.params]);
          return Response.json({
            jsonrpc: "2.0",
            id: body.id,
            result: body.method === "getGenesisHash" ? genesis : [],
          });
        },
      });
      const post = poster(f, path);
      for (const params of refusedLoanSearches())
        assert.equal(
          (await post("getProgramAccounts", params)).status,
          400,
          JSON.stringify(params),
        );
      assert.deepEqual(forwarded, []);
      const accepted = [
        { offset: 0, bytes: "2" },
        { offset: 47, bytes: someWallet },
        { offset: 79, bytes: someWallet },
      ].map((memcmp) => [
        loanProgram,
        {
          encoding: "base64",
          commitment: "confirmed",
          filters: [{ dataSize: 129 }, { memcmp }],
        },
      ]);
      for (const params of accepted)
        assert.equal((await post("getProgramAccounts", params)).status, 200);
      // Forwarded unchanged, and only to the operator of this path.
      assert.deepEqual(
        forwarded,
        accepted.map((params) => [
          path === "/rpc" ? "devnet.helius-rpc.com" : "api.devnet.solana.com",
          "getProgramAccounts",
          params,
        ]),
      );
    },
  );

test("fee and account requests keep their bounded shapes", async (t) => {
  const f = await fixture(t);
  const post = poster(f, "/rpc");
  const invoke = async (method, params) => (await post(method, params)).status;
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
  // One loan needs at most three accounts, a list is read in groups of 20.
  for (const [count, status] of [
    [20, 200],
    [21, 400],
  ])
    assert.equal(
      await invoke("getMultipleAccounts", [
        Array(count).fill(someWallet),
        { commitment: "confirmed", encoding: "base64" },
      ]),
      status,
    );
});

test("history requests, which no loan page needs, are refused on both servers", async (t) => {
  const f = await fixture(t, { rpcUrl: "https://devnet.helius-rpc.com/" });
  for (const path of ["/rpc", "/witness"])
    for (const [method, params] of [
      [
        "getSignaturesForAddress",
        [loanProgram, { limit: 50, commitment: "finalized" }],
      ],
      [
        "getTransaction",
        [
          "1".repeat(64),
          {
            encoding: "json",
            commitment: "finalized",
            maxSupportedTransactionVersion: 1,
          },
        ],
      ],
    ])
      assert.equal((await poster(f, path)(method, params)).status, 400, method);
  assert.deepEqual(f.requests, []);
});

test("the witness never simulates, sends or searches another program", async (t) => {
  const f = await fixture(t, {
    rpcUrl: "https://devnet.helius-rpc.com/",
    rateLimit: 10_000,
  });
  const post = poster(f, "/witness");
  const options = { encoding: "base64", commitment: "confirmed" };
  for (const [method, params] of [
    ["sendTransaction", ["AQID", { encoding: "base64" }]],
    ["simulateTransaction", ["AQID", options]],
    ["getMultipleAccounts", [[someWallet], options]],
    ["getMinimumBalanceForRentExemption", [129]],
    ["getFeeForMessage", ["AQID", { commitment: "confirmed" }]],
    [
      "getProgramAccounts",
      [
        vaultProgram,
        {
          ...options,
          filters: [
            { dataSize: 115 },
            { memcmp: { offset: 42, bytes: someWallet } },
          ],
        },
      ],
    ],
  ]) {
    const response = await post(method, params);
    assert.equal(response.status, 400, method);
    assert.match(await response.text(), /Unsupported verification request/);
  }
  assert.deepEqual(f.requests, []);
  assert.equal(
    (await post("getAccountInfo", [loanProgram, options])).status,
    200,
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
