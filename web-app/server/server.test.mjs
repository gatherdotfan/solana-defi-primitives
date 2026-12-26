import { request as httpRequest } from "node:http";
import { test } from "node:test";
import assert from "node:assert/strict";
import { mkdtemp, mkdir, writeFile, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import {
  AccountRole,
  appendTransactionMessageInstructions,
  compileTransaction,
  createTransactionMessage,
  getBase64EncodedWireTransaction,
  setTransactionMessageConfig,
  setTransactionMessageFeePayer,
  setTransactionMessageLifetimeUsingBlockhash,
} from "@solana/kit";
import { topOffers, createAppServer, createRateLimiter } from "./index.mjs";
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
  const rpc = (
    method = "getBlockHeight",
    headers = {},
    params = [{ commitment: "confirmed" }],
  ) =>
    request("/rpc", {
      method: "POST",
      headers: {
        Origin: "http://localhost",
        "Content-Type": "application/json",
        ...headers,
      },
      body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }),
    });
  return { request, rpc, logs, requests, address: server.address() };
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
            result:
              body.method === "getGenesisHash"
                ? genesis
                : body.method.endsWith("V2")
                  ? { accounts: [], paginationKey: null }
                  : [],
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
      // Forwarded unchanged, and only to the operator of this path. Helius is
      // asked for all offers in pages.
      const first = path === "/rpc";
      assert.deepEqual(
        forwarded,
        accepted.map(([program, options], i) => [
          first ? "devnet.helius-rpc.com" : "api.devnet.solana.com",
          "getProgramAccounts" + (first && !i ? "V2" : ""),
          [program, first && !i ? { ...options, limit: 2000 } : options],
        ]),
      );
    },
  );

test("fee and account requests keep their bounded shapes", async (t) => {
  const f = await fixture(t);
  const post = poster(f, "/rpc");
  const invoke = async (method, params) => (await post(method, params)).status;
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
    ["getMultipleAccounts", [Array(5).fill(someWallet), options]],
    ["getMinimumBalanceForRentExemption", ["129"]],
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
    assert.match(await response.text(), /Unsupported/);
  }
  assert.deepEqual(f.requests, []);
  // A loan and its USDC account, to compare them with the first server.
  assert.equal(
    (await post("getMultipleAccounts", [[someWallet, loanProgram], options]))
      .status,
    200,
  );
  assert.equal(
    (await post("getAccountInfo", [loanProgram, options])).status,
    200,
  );
  // The deposit of a loan, to show the higher answer of both servers.
  assert.equal(
    (await post("getMinimumBalanceForRentExemption", [129])).status,
    200,
  );
});

// ---------------------------------------- only the requests of this app
const USDC = "4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU";
const ATA_PROGRAM = "ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL";
const lengths = [39, 1, 31, 63, 1, 2, 1];
const loanCall = (action, length = lengths[action]) => ({
  programAddress: loanProgram,
  accounts: [
    { address: someWallet, role: AccountRole.WRITABLE_SIGNER },
    { address: vaultProgram, role: AccountRole.WRITABLE },
  ],
  data: Uint8Array.from({ length }, (_, i) => (i ? 7 : action)),
});
const openUsdc = (mint = USDC, data = [1]) => ({
  programAddress: ATA_PROGRAM,
  accounts: [
    someWallet,
    vaultProgram,
    loanProgram,
    mint,
    systemProgram,
    ATA_PROGRAM,
  ].map((address, i) => ({
    address,
    role: i ? AccountRole.READONLY : AccountRole.WRITABLE_SIGNER,
  })),
  data: Uint8Array.from(data),
});
const transfer = {
  programAddress: systemProgram,
  accounts: [
    { address: someWallet, role: AccountRole.WRITABLE_SIGNER },
    { address: vaultProgram, role: AccountRole.WRITABLE },
  ],
  data: Uint8Array.of(2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0),
};
function wire(version, list, config = {}) {
  let message = setTransactionMessageLifetimeUsingBlockhash(
    { blockhash: someWallet, lastValidBlockHeight: 9n },
    setTransactionMessageFeePayer(
      someWallet,
      createTransactionMessage({ version }),
    ),
  );
  if (version === 1)
    message = setTransactionMessageConfig(
      {
        computeUnitLimit: 50_000,
        loadedAccountsDataSizeLimit: 90_000,
        priorityFeeLamports: 1000n,
        ...config,
      },
      message,
    );
  const compiled = compileTransaction(
    appendTransactionMessageInstructions(list, message),
  );
  return {
    message: Buffer.from(compiled.messageBytes).toString("base64"),
    transaction: getBase64EncodedWireTransaction(compiled),
  };
}
const requests = ({ message, transaction }) => [
  ["getFeeForMessage", [message, { commitment: "confirmed" }]],
  ...[true, false].map((sigVerify) => [
    "simulateTransaction",
    [transaction, { encoding: "base64", commitment: "confirmed", sigVerify }],
  ]),
  [
    "sendTransaction",
    [
      transaction,
      {
        encoding: "base64",
        skipPreflight: false,
        preflightCommitment: "confirmed",
        maxRetries: 3,
      },
    ],
  ],
];
const strict = (t) =>
  fixture(t, {
    rpcUrl: "https://devnet.helius-rpc.com/",
    rateLimit: 10_000,
    globalRateLimit: 10_000,
  });

test("only transactions of the loan program reach the private provider", async (t) => {
  const f = await strict(t);
  const post = poster(f, "/rpc");
  const status = async (made) =>
    Promise.all(requests(made).map(async (r) => (await post(...r)).status));
  const all = (n) => Array(4).fill(n);
  for (const version of [0, 1]) {
    for (const action of lengths.keys()) {
      const made = wire(version, [openUsdc(), loanCall(action)]);
      assert.deepEqual(await status(made), all(200), `${version} ${action}`);
    }
    // Everything the end of a loan can need, in one transaction.
    const long = [openUsdc(), loanCall(5), loanCall(5), loanCall(6)];
    assert.deepEqual(await status(wire(version, long)), all(200));
  }
  const sent = f.requests.length;
  const bad = {
    transfer: [transfer],
    "transfer beside a loan call": [loanCall(4), transfer],
    "transfer before a loan call": [transfer, loanCall(4)],
    "no loan call": [openUsdc()],
    nothing: [],
    "another program": [{ ...transfer, programAddress: USDC }],
    "another program with the data of a token account call": [
      loanCall(4),
      { ...openUsdc(), programAddress: USDC },
    ],
    "unknown action": [loanCall(7, 1)],
    "wrong length": [loanCall(4, 2)],
    "no data": [loanCall(4, 0)],
    "another coin": [openUsdc(vaultProgram), loanCall(4)],
    "other token account call": [openUsdc(USDC, [0]), loanCall(4)],
    "second signer": [
      loanCall(4),
      {
        ...loanCall(4),
        accounts: [
          { address: vaultProgram, role: AccountRole.READONLY_SIGNER },
        ],
      },
    ],
  };
  for (const version of [0, 1])
    for (const [name, list] of Object.entries(bad))
      assert.deepEqual(await status(wire(version, list)), all(400), name);
  // The size of the heap is never set by this app.
  assert.deepEqual(
    await status(wire(1, [loanCall(4)], { heapSize: 65_536 })),
    all(400),
  );
  // Cut, padded or changed bytes.
  for (const version of [0, 1]) {
    const good = wire(version, [openUsdc(), loanCall(4)]);
    const change = (edit) => ({
      message: edit(Buffer.from(good.message, "base64")).toString("base64"),
      transaction: edit(Buffer.from(good.transaction, "base64")).toString(
        "base64",
      ),
    });
    for (const edit of [
      (b) => b.subarray(0, -1),
      (b) => b.subarray(1),
      (b) => Buffer.concat([b, Buffer.from([0])]),
      (b) => Buffer.concat([b, Buffer.alloc(64)]),
      () => Buffer.alloc(0),
      () => Buffer.from([0x81]),
      () => Buffer.alloc(2000, 255),
    ])
      assert.deepEqual(await status(change(edit)), all(400), String(edit));
  }
  // The same key twice, and an account that does not exist. Version 0 starts with
  // the version, three counts and the number of keys. Then come the keys.
  const plain = Buffer.from(wire(0, [loanCall(4)]).message, "base64");
  const fee = async (b) =>
    (
      await post("getFeeForMessage", [
        b.toString("base64"),
        { commitment: "confirmed" },
      ])
    ).status;
  assert.equal(await fee(plain), 200);
  const twice = Buffer.from(plain);
  twice[3]++;
  twice[4]++;
  assert.equal(
    await fee(Buffer.concat([twice.subarray(0, 37), plain.subarray(5)])),
    400,
  );
  const compiled = wire(0, [
    {
      ...loanCall(4),
      accounts: [{ address: USDC, role: AccountRole.READONLY }],
    },
  ]);
  const far = Buffer.from(compiled.message, "base64");
  // The end is: account count, account, data length, data, no lookup tables.
  const at = far.length - 1 - loanCall(4).data.length - 2;
  assert.equal(await fee(far), 200);
  far[at] = 9;
  assert.equal(await fee(far), 400);
  // More than the network takes.
  const huge = wire(0, Array(20).fill(loanCall(3)));
  assert(Buffer.from(huge.transaction, "base64").length > 1232);
  const sends = requests(huge).slice(1);
  for (const [method, params] of sends)
    assert.equal((await post(method, params)).status, 400, method);
  // Only the two good ones above.
  assert.equal(f.requests.length, sent + 2, "A refused request was sent on");
});

test("every method takes exactly the parameters of this app", async (t) => {
  const f = await strict(t);
  const post = poster(f, "/rpc");
  const read = { encoding: "base64", commitment: "confirmed" };
  const good = wire(0, [loanCall(4)]);
  const hash = "5".repeat(88);
  const accepted = [
    ...requests(good),
    ["getGenesisHash", []],
    ["getFirstAvailableBlock", []],
    ...["getLatestBlockhash", "getEpochInfo", "getBlockHeight"].flatMap((m) =>
      ["confirmed", "finalized"].map((commitment) => [m, [{ commitment }]]),
    ),
    ["getAccountInfo", [someWallet, read]],
    ["getAccountInfo", [someWallet, { ...read, minContextSlot: 5 }]],
    ["getMultipleAccounts", [[someWallet], read]],
    [
      "getMultipleAccounts",
      [
        [someWallet, loanProgram, USDC],
        { encoding: "base64", commitment: "finalized", minContextSlot: 5 },
      ],
    ],
    ...[0, 129, 165].map((n) => ["getMinimumBalanceForRentExemption", [n]]),
    [
      "isBlockhashValid",
      [someWallet, { commitment: "finalized", minContextSlot: 0 }],
    ],
    ["getSignatureStatuses", [[hash], { searchTransactionHistory: true }]],
  ];
  for (const [method, params] of accepted) {
    assert.equal((await post(method, params)).status, 200, method);
    const before = f.requests.length;
    const last = params.at(-1);
    const wrong = [
      [...params, {}],
      [...params, null],
    ];
    if (params.length) wrong.push([], params.slice(0, -1).concat(null));
    if (params.length === 2) wrong.push([last, params[0]], [null, last]);
    if (last && typeof last === "object")
      wrong.push(
        [...params.slice(0, -1), { ...last, extra: 1 }],
        [...params.slice(0, -1), [last]],
        ...Object.keys(last).map((name) => [
          ...params.slice(0, -1),
          { ...last, [name]: "other" },
        ]),
        ...["skipPreflight", "searchTransactionHistory"]
          .filter((name) => name in last)
          .map((name) => [
            ...params.slice(0, -1),
            { ...last, [name]: !last[name] },
          ]),
      );
    for (const p of wrong)
      assert.equal(
        (await post(method, p)).status,
        400,
        method + JSON.stringify(p),
      );
    assert.equal(f.requests.length, before, method);
  }
  for (const [method, params] of [
    [
      "getSignatureStatuses",
      [[hash, hash], { searchTransactionHistory: true }],
    ],
    ["getSignatureStatuses", [[], { searchTransactionHistory: true }]],
    ["getMultipleAccounts", [[], read]],
    ["getMultipleAccounts", [["not a key"], read]],
    [
      "getAccountInfo",
      [someWallet, { ...read, dataSlice: { offset: 0, length: 1 } }],
    ],
    ["getMinimumBalanceForRentExemption", [10_000_000]],
    ["constructor", []],
    ["__proto__", []],
    ["toString", []],
  ])
    assert.equal((await post(method, params)).status, 400, method);
});

test("refused requests do not use up what all visitors share", async (t) => {
  const f = await fixture(t, { globalRateLimit: 1, maxConcurrentRpc: 1 });
  for (let n = 0; n < 20; n++)
    assert.equal((await f.rpc("sendTransaction")).status, 400);
  assert.equal((await f.rpc()).status, 200);
  assert.equal((await f.rpc()).status, 503);
});

// A request whose body is written by hand.
function open(t, f, head = {}) {
  const { port } = f.address;
  const sent = httpRequest({
    port,
    host: "127.0.0.1",
    path: "/rpc",
    method: "POST",
    headers: {
      Host: "localhost",
      Origin: "http://localhost",
      "Content-Type": "application/json",
      "Transfer-Encoding": "chunked",
      ...head,
    },
  });
  sent.setNoDelay(true);
  t.after(() => sent.destroy());
  const status = new Promise((resolve) => {
    sent.on("response", (r) => {
      r.resume();
      resolve(r.statusCode);
    });
    sent.on("error", () => resolve("closed"));
  });
  return { sent, status };
}
const body = JSON.stringify({
  jsonrpc: "2.0",
  id: 1,
  method: "getBlockHeight",
  params: [{ commitment: "confirmed" }],
});

test("unfinished requests take no place from other visitors", async (t) => {
  const f = await fixture(t, { maxConcurrentRpc: 1 });
  const slow = Array.from({ length: 5 }, () => open(t, f));
  for (const { sent } of slow) sent.write(body.slice(0, 10));
  await new Promise((resolve) => setTimeout(resolve, 50));
  assert.equal((await f.rpc()).status, 200);
  slow[0].sent.end(body.slice(10));
  assert.equal(await slow[0].status, 200);
});

test("a request in tiny pieces works and cannot fill the memory", async (t) => {
  const f = await fixture(t);
  const pieces = open(t, f);
  for (const letter of body) pieces.sent.write(letter);
  pieces.sent.end();
  assert.equal(await pieces.status, 200);
  const endless = open(t, f);
  for (let n = 0; n < 8193; n++) endless.sent.write(" ");
  assert([413, "closed"].includes(await endless.status));
  const exact = (size) =>
    f.request("/rpc", {
      method: "POST",
      headers: {
        Origin: "http://localhost",
        "Content-Type": "application/json",
      },
      body: body.padEnd(size),
    });
  assert.equal((await exact(8192)).status, 200);
  assert.equal((await exact(8193)).status, 413);
});

test("a request without a free place does not use the shared budget", async (t) => {
  let release;
  let entered;
  const started = new Promise((resolve) => (entered = resolve));
  const held = new Promise((resolve) => (release = resolve));
  const f = await fixture(t, {
    maxConcurrentRpc: 1,
    globalRateLimit: 2,
    fetchImpl: async (_url, req) => {
      const { id, method } = JSON.parse(req.body);
      if (method === "getGenesisHash")
        return Response.json({ jsonrpc: "2.0", id, result: genesis });
      entered();
      await held;
      return Response.json({ jsonrpc: "2.0", id, result: 1 });
    },
  });
  const first = f.rpc();
  await started;
  for (let n = 0; n < 5; n++) assert.equal((await f.rpc()).status, 503);
  release();
  assert.equal((await first).status, 200);
  assert.equal((await f.rpc()).status, 200);
});

// ---------------------------------------- the shared list of open offers
let made = 0;
function offer(side, coin, locked, edit = () => {}) {
  const data = Buffer.alloc(129);
  data[0] = 1;
  data[1] = side;
  data[2] = coin;
  data.writeBigUInt64LE(BigInt(locked), side ? 3 : 11);
  // The other amount is a mere promise and must not help.
  data.writeBigUInt64LE(2n ** 64n - 1n, side ? 11 : 3);
  edit(data);
  return {
    pubkey: "offer" + ++made,
    account: {
      lamports: 1788720,
      data: [data.toString("base64"), "base64"],
      owner: loanProgram,
      executable: false,
      rentEpoch: 18446744073709552000,
      space: 129,
    },
  };
}
const allOpen = [
  loanProgram,
  {
    encoding: "base64",
    commitment: "confirmed",
    filters: [{ dataSize: 129 }, { memcmp: { offset: 0, bytes: "2" } }],
  },
];
const kinds = [
  [0, 0],
  [0, 1],
  [1, 0],
  [1, 1],
];
// A server whose providers answer the search for all offers with `search`.
const market = (t, search, options = {}) =>
  fixture(t, {
    rpcUrl: "https://devnet.helius-rpc.com/",
    rateLimit: 10_000,
    globalRateLimit: 10_000,
    fetchImpl: async (url, init) => {
      const { id, method, params } = JSON.parse(init.body);
      if (method === "getGenesisHash")
        return Response.json({ jsonrpc: "2.0", id, result: genesis });
      if (!method.startsWith("getProgramAccounts"))
        return Response.json({ jsonrpc: "2.0", id, result: 7 });
      return search(id, url.hostname, params[1]);
    },
    ...options,
  });

test("the offer list keeps the most funds locked of each kind", () => {
  const real = kinds.map(([s, c]) => offer(s, c, 5000));
  const junk = kinds.flatMap(([s, c]) =>
    Array.from({ length: 150 }, (_, i) => offer(s, c, i)),
  );
  const strange = [
    null,
    {},
    { pubkey: "x", account: null },
    { pubkey: "x", account: { data: ["AQ==", "base64"] } },
    { pubkey: "x", account: { data: [7, "base64"] } },
    offer(0, 0, 2n ** 60n, (d) => (d[0] = 2)),
    offer(2, 0, 2n ** 60n),
    offer(0, 2, 2n ** 60n),
  ];
  // Each offer counts once, also when a provider sends it twice.
  const list = topOffers([...junk, ...strange, ...real, ...real]);
  assert.equal(list.length, 400);
  assert.deepEqual(
    [0, 100, 200, 300].map((i) => list[i]).sort(),
    [...real].sort(),
  );
  const locked = ({ account }) =>
    Buffer.from(account.data[0], "base64").readBigUInt64LE(11);
  // 5000, then 149 down to 51.
  assert.deepEqual(list.slice(0, 100).map(locked), [
    5000n,
    ...Array.from({ length: 99 }, (_, i) => BigInt(149 - i)),
  ]);
  for (const answer of [null, {}, 123, "x"])
    assert.throws(() => topOffers(answer), /Invalid offer list/);
});

test("very many junk offers do not hide the offers on either server", async (t) => {
  const real = kinds.map(([s, c]) => offer(s, c, 10n ** 9n));
  const junk = Array.from({ length: 12_000 }, (_, i) =>
    offer(...kinds[i % 4], 1),
  );
  const rows = [...junk, ...real];
  assert(JSON.stringify(rows).length > 4_000_000, "more than the old limit");
  // The real offers are the last ones, on the last page.
  const asked = [];
  const f = await market(t, (id, host, { limit, paginationKey: key }) => {
    if (host === "api.devnet.solana.com") {
      assert.equal(limit ?? key, undefined);
      return Response.json({ jsonrpc: "2.0", id, result: rows });
    }
    const at = Number(key ?? 0);
    asked.push([limit, at]);
    const next = at + limit < rows.length ? String(at + limit) : null;
    return Response.json({
      jsonrpc: "2.0",
      id,
      result: { accounts: rows.slice(at, at + limit), paginationKey: next },
    });
  });
  for (const path of ["/rpc", "/witness"]) {
    const answer = await poster(f, path)("getProgramAccounts", allOpen);
    assert.equal(answer.status, 200);
    const { result } = await answer.json();
    assert.equal(result.length, 400);
    const keys = result.map((r) => r.pubkey);
    for (const { pubkey } of real) assert(keys.includes(pubkey), path);
    assert.equal(new Set(keys).size, 400);
  }
  assert.deepEqual(
    asked,
    [0, 2000, 4000, 6000, 8000, 10_000, 12_000].map((at) => [2000, at]),
  );
});

const page = (id, accounts, paginationKey = null) =>
  Response.json({ jsonrpc: "2.0", id, result: { accounts, paginationKey } });

test("a long reading gives visitors the last list in the meantime", async (t) => {
  let release;
  let held;
  let turn = 0;
  const f = await market(
    t,
    async (id) => {
      const mine = ++turn;
      await held;
      return page(id, [offer(0, 0, mine)]);
    },
    { offerCacheMs: 0, offerPatienceMs: 30 },
  );
  const locked = async () => {
    const answer = await poster(f, "/rpc")("getProgramAccounts", allOpen);
    const [{ account }] = (await answer.json()).result;
    return Number(Buffer.from(account.data[0], "base64").readBigUInt64LE(11));
  };
  assert.equal(await locked(), 1);
  await new Promise((r) => setTimeout(r, 2));
  held = new Promise((resolve) => (release = resolve));
  assert.deepEqual(await Promise.all([locked(), locked()]), [1, 1]);
  assert.equal(turn, 2);
  release();
  // The waiting answer, or a newer one.
  assert((await locked()) >= 2);
});

test("a long list stays when the next reading fails, a short one does not", async (t) => {
  const wait = (ms) => new Promise((r) => setTimeout(r, ms));
  const refused = () => new Response("", { status: 429 });
  const row = offer(0, 0, 5);
  // How long the first (good) and the second (failed) reading take.
  for (const [first, second, status] of [
    [0, 0, 429],
    [0, 900, 200],
    [900, 0, 200],
  ]) {
    const turns = [
      (id) => wait(first).then(() => page(id, [row])),
      () => wait(second).then(refused),
      (id) => page(id, []),
    ];
    const f = await market(t, (id) => turns.shift()(id), {
      offerCacheMs: 0,
      offerPatienceMs: 450,
    });
    const search = () => poster(f, "/rpc")("getProgramAccounts", allOpen);
    assert.deepEqual((await (await search()).json()).result, [row]);
    await wait(2);
    const during = await search();
    assert.equal(during.status, status);
    if (status === 200) assert.deepEqual((await during.json()).result, [row]);
    // After the failure the last list is still there, and a new reading replaces it.
    await wait(second + 10);
    assert.deepEqual((await (await search()).json()).result, []);
    assert.equal(turns.length, 0);
  }
});

test("a large list at the public server is not read again at once", async (t) => {
  const many = Array.from({ length: 5000 }, () => offer(0, 0, 1));
  for (const [result, status] of [
    [many, 200],
    ["x".repeat(16_000_001), 503],
  ]) {
    let asked = 0;
    const f = await market(
      t,
      (id) => {
        asked++;
        return Response.json({ jsonrpc: "2.0", id, result });
      },
      { offerCacheMs: 0 },
    );
    const search = () => poster(f, "/witness")("getProgramAccounts", allOpen);
    for (let i = 0; i < 3; i++) {
      assert.equal((await search()).status, status);
      await new Promise((r) => setTimeout(r, 5));
    }
    assert.equal(asked, 1);
  }
});

test("a broken page is a failure, never a short list", async (t) => {
  const row = offer(0, 0, 5);
  const bad = {
    "the same page again": (id) => page(id, [row], "again"),
    "no accounts": (id, key) => page(id, key ? null : [row], "a"),
    "an error": (id, key) =>
      key
        ? Response.json({ jsonrpc: "2.0", id, error: { code: 1 } })
        : page(id, [row], "a"),
    "too many requests": (id, key) =>
      key ? new Response("", { status: 429 }) : page(id, [row], "a"),
  };
  for (const [name, answer] of Object.entries(bad)) {
    const f = await market(t, (id, _host, options) =>
      answer(id, options.paginationKey),
    );
    const response = await poster(f, "/rpc")("getProgramAccounts", allOpen);
    assert(!("result" in (await response.json())), name);
  }
});

test("all visitors share one search, which takes no place from other requests", async (t) => {
  const asked = [];
  let release;
  const held = new Promise((resolve) => (release = resolve));
  const f = await market(
    t,
    async (id, host) => {
      asked.push(host);
      await held;
      return host === "devnet.helius-rpc.com"
        ? page(id, [offer(0, 0, 1)])
        : Response.json({ jsonrpc: "2.0", id, result: [offer(0, 0, 1)] });
    },
    { maxConcurrentRpc: 1, offerCacheMs: 60_000 },
  );
  const search = (path, id = 1) =>
    f.request(path, {
      method: "POST",
      headers: {
        Origin: "http://localhost",
        "Content-Type": "application/json",
      },
      body: JSON.stringify({
        jsonrpc: "2.0",
        id,
        method: "getProgramAccounts",
        params: allOpen,
      }),
    });
  const waiting = Array.from({ length: 20 }, (_, i) =>
    search(i % 2 ? "/rpc" : "/witness", i),
  );
  while (asked.length < 2) await new Promise((r) => setTimeout(r, 5));
  assert.equal((await f.rpc()).status, 200);
  release();
  for (const [i, answer] of (await Promise.all(waiting)).entries()) {
    assert.equal(answer.status, 200);
    const { id, result } = await answer.json();
    assert.deepEqual([id, result.length], [i, 1]);
  }
  assert.equal((await search("/rpc")).status, 200);
  assert.deepEqual(asked.sort(), [
    "api.devnet.solana.com",
    "devnet.helius-rpc.com",
  ]);
});

test("only the offer list may be long, and no provider call can hang for ever", async (t) => {
  const signals = [];
  const f = await fixture(t, {
    rpcUrl: "https://devnet.helius-rpc.com/",
    fetchImpl: async (_url, init) => {
      const { id, method } = JSON.parse(init.body);
      signals.push(init.signal);
      return Response.json({
        jsonrpc: "2.0",
        id,
        result: method === "getGenesisHash" ? genesis : "x".repeat(2_000_001),
      });
    },
  });
  assert.equal((await f.rpc()).status, 503);
  for (const path of ["/rpc", "/witness"])
    await poster(f, path)("getProgramAccounts", allOpen);
  assert(signals.length >= 4);
  for (const signal of signals) assert(signal instanceof AbortSignal);
});

test("a failed search for offers is asked again after a moment", async (t) => {
  const answers = [
    () => new Response("", { status: 429 }),
    () => new Response("", { status: 500 }),
    (id) => Response.json({ jsonrpc: "2.0", id, error: { code: -5 } }),
    (id) => Response.json({ jsonrpc: "2.0", id, result: null }),
    () => {
      throw Error("private provider failure");
    },
    (id) => page(id, []),
  ];
  const f = await market(t, (id) => answers.shift()(id), { offerCacheMs: 0 });
  const search = () => poster(f, "/rpc")("getProgramAccounts", allOpen);
  const seen = [];
  while (answers.length) {
    const answer = await search();
    const text = await answer.text();
    assert(!text.includes("private"));
    seen.push([answer.status, text.includes('"error"')]);
    await new Promise((r) => setTimeout(r, 2));
  }
  assert.deepEqual(seen, [
    [429, true],
    [502, true],
    [200, true],
    [503, true],
    [503, true],
    [200, false],
  ]);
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
    // Refused requests do not count here.
    globalRateLimit: 2,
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
      params: [{ commitment: "confirmed" }],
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
