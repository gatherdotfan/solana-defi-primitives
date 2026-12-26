import { isIP } from "node:net";
import { createServer } from "node:http";
import { readFile, realpath, stat } from "node:fs/promises";
import { resolve, extname, sep } from "node:path";
import { fileURLToPath } from "node:url";
import { randomUUID } from "node:crypto";

// Direct mode never interprets forwarding headers. In ingress mode the edge
// must strip incoming copies and set exactly one bare IP (no client port).
function canonical(value) {
  if (typeof value !== "string" || value.includes("%")) return;
  if (isIP(value) === 4) return value;
  if (isIP(value) !== 6) return;
  const ip = new URL("http://[" + value + "]/").hostname.slice(1, -1);
  const mapped = /^::ffff:([a-f0-9]+):([a-f0-9]+)$/.exec(ip);
  if (!mapped) return ip;
  const high = parseInt(mapped[1], 16),
    low = parseInt(mapped[2], 16);
  return [high >> 8, high & 255, low >> 8, low & 255].join(".");
}

function clientIdentity(peers) {
  if (peers === undefined) return (req) => canonical(req.socket.remoteAddress);
  const allowed = new Set(
    peers.split(",").map((entry) => canonical(entry.trim())),
  );
  if (allowed.has(undefined) || allowed.has("0.0.0.0") || allowed.has("::"))
    throw new Error("Trusted ingress requires explicit peer IPs");
  return (req) => {
    if (!allowed.has(canonical(req.socket.remoteAddress))) return;
    const values = req.headersDistinct["x-solo-viewer-ip"];
    if (values?.length !== 1) return;
    return canonical(values[0]);
  };
}

const GENESIS = "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG";
const LOAN = "8aDAy3oHo9E6DEqE2iLKgdVH8eFRd1qfnzZYXYTiHo6K";
const key = (v) =>
  typeof v === "string" && /^[1-9A-HJ-NP-Za-km-z]{32,44}$/.test(v);
const natural = (v) => Number.isSafeInteger(v) && v >= 0;
// The options must be exactly these: { name: allowed values or test }.
// A name that ends with "?" may be missing.
function exactly(options, shape) {
  if (!options || typeof options !== "object" || Array.isArray(options))
    return false;
  const names = Object.keys(shape).map((name) => name.replace("?", ""));
  return (
    Object.keys(options).every((name) => names.includes(name)) &&
    Object.entries(shape).every(([name, wanted]) => {
      const value = options[name.replace("?", "")];
      if (value === undefined) return name.endsWith("?");
      return typeof wanted === "function"
        ? wanted(value)
        : wanted.includes(value);
    })
  );
}

// The largest request of this app has about 1,200 bytes.
const MAX_BODY = 8192;

const ALPHABET = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
const keyHex = (text) =>
  [...text]
    .reduce((n, c) => n * 58n + BigInt(ALPHABET.indexOf(c)), 0n)
    .toString(16)
    .padStart(64, "0");
const LOAN_KEY = keyHex(LOAN);
const ATA_KEY = keyHex("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL");
const USDC_KEY = keyHex("4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU");
// Bytes of call data of the actions 0 to 6 of the loan program.
const CALL_LENGTHS = [39, 1, 31, 63, 1, 2, 1];

// Only what this app makes: one signer, calls of the loan program, and the
// creation of USDC accounts for it. So nobody can send anything else through the
// private provider. The network still checks the content of every call.
function loanMessage(bytes) {
  let at = 0;
  const take = (n) => {
    if (at + n > bytes.length) throw new Error("Too short");
    at += n;
    return bytes.subarray(at - n, at);
  };
  const u8 = () => take(1)[0];
  // Lengths of 128 or more need a second byte. No transaction of this app has them.
  const short = () => {
    const n = u8();
    if (n > 127) throw new Error("Too long");
    return n;
  };
  const version = u8();
  if (version !== 0x80 && version !== 0x81) return false;
  // One signature, and that signer pays and is writable.
  if (u8() !== 1 || u8() !== 0) return false;
  u8();
  let keys;
  const calls = [];
  const readKeys = (n) =>
    Array.from({ length: n }, () => Buffer.from(take(32)).toString("hex"));
  if (version === 0x80) {
    keys = readKeys(short());
    take(32); // blockhash
    for (let n = short(); n > 0; n--)
      calls.push({
        program: u8(),
        accounts: take(short()),
        data: take(short()),
      });
    if (short() !== 0) return false; // no address lookup tables
  } else {
    // Priority fee, compute units and loaded data are always set, the heap never.
    if (Buffer.from(take(4)).readUInt32LE() !== 0b1111) return false;
    take(32);
    const count = u8();
    keys = readKeys(u8());
    take(16);
    const heads = Array.from({ length: count }, () => {
      const h = Buffer.from(take(4));
      return [h[0], h[1], h.readUInt16LE(2)];
    });
    for (const [program, accounts, data] of heads)
      calls.push({ program, accounts: take(accounts), data: take(data) });
  }
  return (
    at === bytes.length &&
    new Set(keys).size === keys.length &&
    calls.every((c) => c.accounts.every((i) => i < keys.length)) &&
    calls.some((c) => keys[c.program] === LOAN_KEY) &&
    calls.every(({ program, accounts, data }) =>
      keys[program] === LOAN_KEY
        ? data.length === CALL_LENGTHS[data[0]]
        : keys[program] === ATA_KEY &&
          data.length === 1 &&
          data[0] === 1 &&
          accounts.length === 6 &&
          keys[accounts[3]] === USDC_KEY,
    )
  );
}
function loanBytes(text, signed) {
  // 4096 bytes is the largest transaction of the network.
  if (typeof text !== "string" || !/^[A-Za-z0-9+/]{1,5464}={0,2}$/.test(text))
    return false;
  const wire = Buffer.from(text, "base64");
  if (wire.toString("base64") !== text) return false;
  try {
    if (!signed) return loanMessage(wire);
    if (wire.length < 65) return false;
    // Version 1 has its signature at the end, version 0 at the start.
    if (wire[0] === 0x81) return loanMessage(wire.subarray(0, -64));
    return (
      wire[0] === 1 &&
      wire[65] === 0x80 &&
      wire.length <= 1232 &&
      loanMessage(wire.subarray(65))
    );
  } catch {
    return false;
  }
}

const base64 = ["base64"];
const confirmed = ["confirmed"];
const either = ["confirmed", "finalized"];
// Every method with exactly the parameters that this app sends.
const none = (params) => params.length === 0;
const at = (params) =>
  params.length === 1 && exactly(params[0], { commitment: either });
const SHAPES = {
  getGenesisHash: none,
  getFirstAvailableBlock: none,
  getLatestBlockhash: at,
  getEpochInfo: at,
  getBlockHeight: at,
  getAccountInfo: ([id, options, ...rest]) =>
    !rest.length &&
    key(id) &&
    exactly(options, {
      encoding: base64,
      commitment: confirmed,
      "minContextSlot?": natural,
    }),
  getMultipleAccounts: ([ids, options, ...rest]) =>
    !rest.length &&
    Array.isArray(ids) &&
    ids.length > 0 &&
    ids.length <= 20 &&
    ids.every(key) &&
    exactly(options, {
      encoding: base64,
      commitment: either,
      "minContextSlot?": natural,
    }),
  // An empty wallet, a loan and a token account.
  getMinimumBalanceForRentExemption: (params) =>
    params.length === 1 && [0, 129, 165].includes(params[0]),
  isBlockhashValid: ([hash, options, ...rest]) =>
    !rest.length &&
    key(hash) &&
    exactly(options, { commitment: either, minContextSlot: natural }),
  getSignatureStatuses: ([list, options, ...rest]) =>
    !rest.length &&
    Array.isArray(list) &&
    list.length === 1 &&
    typeof list[0] === "string" &&
    /^[1-9A-HJ-NP-Za-km-z]{64,88}$/.test(list[0]) &&
    exactly(options, { searchTransactionHistory: [true] }),
  getProgramAccounts: ([id, options, ...rest]) => {
    if (
      rest.length ||
      id !== LOAN ||
      !exactly(options, {
        encoding: base64,
        commitment: confirmed,
        filters: (f) => Array.isArray(f) && f.length === 2,
      })
    )
      return false;
    const [size, match] = options.filters;
    return (
      exactly(size, { dataSize: [129] }) &&
      exactly(match, {
        // All open offers (phase 1), or the loans of one wallet.
        memcmp: (m) =>
          exactly(m, { offset: [0], bytes: ["2"] }) ||
          (exactly(m, { offset: [47, 79], bytes: key }) &&
            m.bytes !== "11111111111111111111111111111111"),
      })
    );
  },
  getFeeForMessage: ([message, options, ...rest]) =>
    !rest.length &&
    exactly(options, { commitment: confirmed }) &&
    loanBytes(message, false),
  simulateTransaction: ([transaction, options, ...rest]) =>
    !rest.length &&
    exactly(options, {
      encoding: base64,
      commitment: confirmed,
      sigVerify: [true, false],
    }) &&
    loanBytes(transaction, true),
  sendTransaction: ([transaction, options, ...rest]) =>
    !rest.length &&
    exactly(options, {
      encoding: base64,
      skipPreflight: [false],
      preflightCommitment: confirmed,
      maxRetries: [3],
    }) &&
    loanBytes(transaction, true),
};
// The second server never gets a transaction. It confirms one loan at a time.
const WITNESS = new Set([
  "getGenesisHash",
  "getFirstAvailableBlock",
  "getLatestBlockhash",
  "getEpochInfo",
  "getBlockHeight",
  "getAccountInfo",
  "getMultipleAccounts",
  "isBlockhashValid",
  "getSignatureStatuses",
  "getProgramAccounts",
  "getMinimumBalanceForRentExemption",
]);
const witnessRead = (method, params) =>
  WITNESS.has(method) &&
  (method !== "getMultipleAccounts" || params[0].length <= 4);
const CSP =
  "default-src 'none'; script-src 'self'; style-src 'self'; img-src 'self' data:; font-src 'self'; connect-src 'self'; object-src 'none'; base-uri 'none'; form-action 'none'; frame-ancestors 'none'";
const MIME = {
  ".html": "text/html; charset=utf-8",
  ".js": "text/javascript; charset=utf-8",
  ".css": "text/css; charset=utf-8",
  ".svg": "image/svg+xml",
  ".png": "image/png",
  ".woff2": "font/woff2",
};

// Anybody can open as many offers as they have SOL for. The search for all of them is
// therefore answered from one short list for all visitors: of each kind (who made the
// offer, which coin is lent) those with the most funds locked. To push out a real
// offer, somebody must open 100 offers of its kind that each lock as much.
const OFFER_BYTES = 16_000_000; // about 40,000 offers, for a provider without pages
const OFFERS_OF_A_PAGE = 2000;
const OFFERS_OF_A_KIND = 100; // the same number is in src/loan-data.ts
const allOffers = (method, params) =>
  method === "getProgramAccounts" && params[1].filters[1].memcmp.offset === 0;
export function topOffers(rows) {
  if (!Array.isArray(rows)) throw new Error("Invalid offer list");
  const kinds = new Map();
  const seen = new Set();
  for (const row of rows) {
    const [text, encoding] = row?.account?.data ?? [];
    if (typeof text !== "string" || encoding !== "base64") continue;
    const data = Buffer.from(text, "base64");
    // Only open offers, and each one once.
    if (data.length !== 129 || data[0] !== 1 || seen.has(row.pubkey)) continue;
    if (data[1] > 1 || data[2] > 1) continue; // there are only four kinds
    seen.add(row.pubkey);
    // A borrower locks the collateral, a lender the principal and 1%.
    const locked = data.readBigUInt64LE(data[1] ? 3 : 11);
    const kind = data[1] + "," + data[2];
    if (!kinds.has(kind)) kinds.set(kind, []);
    kinds.get(kind).push({ row, locked });
  }
  return [...kinds.values()].flatMap((list) =>
    list
      .sort((a, b) => (a.locked < b.locked ? 1 : a.locked > b.locked ? -1 : 0))
      .slice(0, OFFERS_OF_A_KIND)
      .map(({ row }) => row),
  );
}

export function createRateLimiter({
  limit = 180,
  capacity = 10_000,
  now = Date.now,
} = {}) {
  const buckets = new Map();
  return (ip) => {
    const current = now();
    if (buckets.size >= capacity)
      for (const [key, value] of buckets)
        if (current - value.start >= 60_000) buckets.delete(key);
    if (!buckets.has(ip)) {
      if (buckets.size >= capacity) return false;
      buckets.set(ip, { start: current, count: 0 });
    }
    const bucket = buckets.get(ip);
    if (current - bucket.start >= 60_000) {
      bucket.start = current;
      bucket.count = 0;
    }
    return ++bucket.count <= limit;
  };
}
async function boundedJson(response, limit) {
  const reader = response.body?.getReader();
  if (!reader) throw new Error("Missing response body");
  let bytes = 0;
  const parts = [];
  try {
    for (;;) {
      const { done, value } = await reader.read();
      if (done) break;
      bytes += value.length;
      if (bytes > limit) throw new RangeError("Response too large");
      parts.push(value);
    }
  } finally {
    await reader.cancel().catch(() => {});
  }
  return JSON.parse(Buffer.concat(parts).toString("utf8"));
}

export function createAppServer({
  dist = resolve(import.meta.dirname, "../dist"),
  appOrigin = "http://127.0.0.1:4175",
  rpcUrl = "https://api.devnet.solana.com",
  fetchImpl = fetch,
  log = console.log,
  trustedIngress,
  rateLimit = 180,
  maxResponseBytes = 2_000_000,
  maxConcurrentRpc = 32,
  globalRateLimit = 1200,
  offerCacheMs = 2000,
  offerPatienceMs = 2000, // less than the browser waits, see src/loan-data.ts
} = {}) {
  for (const value of [
    rateLimit,
    maxResponseBytes,
    maxConcurrentRpc,
    globalRateLimit,
  ])
    if (!Number.isSafeInteger(value) || value < 1)
      throw new Error("Invalid server limit");
  const origin = new URL(appOrigin);
  if (
    origin.origin !== appOrigin ||
    !["https:", "http:"].includes(origin.protocol) ||
    (origin.protocol !== "https:" &&
      !["127.0.0.1", "localhost", "[::1]"].includes(origin.hostname))
  )
    throw new Error(
      "APP_ORIGIN must be an HTTPS origin (HTTP allowed only on loopback).",
    );
  if (!URL.canParse(rpcUrl)) throw new Error("Invalid RPC_URL");
  const upstream = new URL(rpcUrl);
  if (
    upstream.protocol !== "https:" ||
    upstream.username ||
    upstream.password ||
    upstream.hash
  )
    throw new Error(
      "RPC_URL must be an HTTPS URL without userinfo or fragment.",
    );
  if (origin.protocol === "https:" && !trustedIngress)
    throw new Error(
      "Hosted mode requires trusted ingress and an isolated origin",
    );
  const identify = clientIdentity(trustedIngress);
  const witness =
    upstream.origin === "https://devnet.helius-rpc.com"
      ? new URL("https://api.devnet.solana.com")
      : undefined;
  const root = resolve(dist);
  let readiness;
  let readyUntil = 0;
  async function ready() {
    if (Date.now() < readyUntil) return;
    if (!readiness)
      readiness = (async () => {
        const response = await fetchImpl(upstream, {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({
            jsonrpc: "2.0",
            id: 1,
            method: "getGenesisHash",
            params: [],
          }),
          signal: AbortSignal.timeout(10_000),
          redirect: "error",
        });
        if (
          !response.ok ||
          (await boundedJson(response, 16_384)).result !== GENESIS
        )
          throw new Error("Devnet unavailable");
        await stat(resolve(root, "index.html"));
        readyUntil = Date.now() + 30_000;
      })().finally(() => {
        readiness = undefined;
      });
    return readiness;
  }
  // Asks one of the two providers. Upstream headers and errors can contain a
  // provider URL or key and are never forwarded.
  async function ask(verify, { id, method, params }, signal, limit) {
    const response = await fetchImpl(verify ? witness : upstream, {
      method: "POST",
      headers: { "content-type": "application/json" },
      body: JSON.stringify({ jsonrpc: "2.0", id, method, params }),
      signal,
      redirect: "error",
    });
    if (!response.ok) return { status: response.status === 429 ? 429 : 502 };
    const data = await boundedJson(response, limit);
    if (data.error) return { code: data.error.code };
    if (
      data?.jsonrpc !== "2.0" ||
      data.id !== id ||
      !Object.hasOwn(data, "result")
    )
      throw new Error("Invalid RPC response");
    return { result: data.result };
  }
  // Reads all open offers of one provider and keeps only the best of each kind.
  async function readOffers(verify, [program, options]) {
    if (verify || !witness) {
      const answer = await ask(
        verify,
        { id: 1, method: "getProgramAccounts", params: [program, options] },
        AbortSignal.timeout(20_000),
        OFFER_BYTES,
      ).catch((error) => ({
        status: 503,
        rest: error instanceof RangeError ? OFFER_BYTES / 1000 : 0,
      }));
      if (!("result" in answer)) return answer;
      // The public server allows 100 MB in 30 seconds, and payments need it too. So
      // rest one second for each MB. An offer has about 400 bytes.
      return {
        result: topOffers(answer.result),
        rest: Math.min(answer.result.length * 0.4, OFFER_BYTES / 1000),
      };
    }
    // Helius gives the same search in pages, so the memory needed does not grow
    // with the number of offers.
    const whole = AbortSignal.timeout(300_000);
    let best = [];
    let next;
    do {
      const answer = await ask(
        verify,
        {
          id: 1,
          method: "getProgramAccountsV2",
          params: [
            program,
            {
              ...options,
              limit: OFFERS_OF_A_PAGE,
              ...(next ? { paginationKey: next } : {}),
            },
          ],
        },
        AbortSignal.any([whole, AbortSignal.timeout(20_000)]),
        maxResponseBytes,
      );
      if (!("result" in answer)) return answer;
      const { accounts, paginationKey } = answer.result;
      if (!Array.isArray(accounts) || (next && paginationKey === next))
        throw new Error("Invalid offer page");
      best = topOffers([...best, ...accounts]);
      next = paginationKey;
    } while (next);
    return { result: best };
  }
  // One reading for all visitors at each provider. Its answer is used again for a
  // moment, also when it failed. If a very long list takes longer, visitors get the
  // last one in the meantime, and keep it if the new reading fails.
  const offerLists = new Map();
  const later = (ms, value) =>
    new Promise((resolve) => setTimeout(() => resolve(value()), ms).unref());
  function offers(verify, params) {
    if (!offerLists.has(verify))
      offerLists.set(verify, { until: 0, read: 0, took: 0 });
    const list = offerLists.get(verify);
    const start = Date.now();
    if (!list.running && start >= list.until)
      list.running = readOffers(verify, params)
        .catch(() => ({ status: 503 }))
        .then((answer) => {
          const now = Date.now();
          const took = now - start;
          const rest = Math.max(offerCacheMs, answer.rest ?? 0);
          list.running = undefined;
          if (
            !answer.result &&
            list.answer?.result &&
            now - list.read < 600_000 &&
            Math.max(took, list.took) > offerPatienceMs
          ) {
            list.until = now + rest;
            return list.answer;
          }
          // After a long reading, rest for about as long.
          list.until = now + Math.max(rest, took - 5000);
          list.answer = answer;
          list.read = now;
          list.took = took;
          return answer;
        });
    if (!list.running) return list.answer;
    return list.answer?.result && start - list.read < 600_000
      ? Promise.race([list.running, later(offerPatienceMs, () => list.answer)])
      : Promise.race([list.running, later(20_000, () => ({ status: 503 }))]);
  }
  const rateAllowed = createRateLimiter({ limit: rateLimit });
  const globalAllowed = createRateLimiter({ limit: globalRateLimit });
  let activeRpc = 0;
  const server = createServer(async (req, res) => {
    const id = randomUUID(),
      started = Date.now();
    let category = "static";
    let admitted = false;
    const disconnected = new AbortController();
    res.once("close", () => disconnected.abort());
    for (const [key, value] of Object.entries({
      "Content-Security-Policy": CSP,
      "X-Content-Type-Options": "nosniff",
      "X-Frame-Options": "DENY",
      "Referrer-Policy": "no-referrer",
      "Permissions-Policy": "camera=(), microphone=(), geolocation=()",
      "Cache-Control": "no-store",
      "X-Request-ID": id,
    }))
      res.setHeader(key, value);
    if (origin.protocol === "https:")
      res.setHeader("Strict-Transport-Security", "max-age=31536000");
    res.on("finish", () =>
      log(
        JSON.stringify({
          event: "http_request",
          id,
          category,
          status: res.statusCode,
          durationMs: Date.now() - started,
        }),
      ),
    );
    const reply = (code, body) => {
      res.statusCode = code;
      res.setHeader("Content-Type", "application/json; charset=utf-8");
      res.end(JSON.stringify(body));
    };
    try {
      // Load balancers use the target IP as Host. Only exact liveness is exempt.
      if (req.url === "/healthz" && req.method === "GET")
        return reply(200, { status: "ok" });
      if (req.headers.host !== origin.host)
        return reply(403, { error: "Unrecognized host" });
      const url = new URL(req.url, appOrigin);
      if (url.pathname === "/healthz" && req.method === "GET")
        return reply(200, { status: "ok" });
      const client = identify(req);
      if (!client) return reply(403, { error: "Unverified request origin" });
      if (url.pathname === "/readyz" && req.method === "GET") {
        category = "readiness";
        await ready();
        return reply(200, { status: "ready", cluster: "devnet" });
      }
      const verify = url.pathname === "/witness";
      if (url.pathname === "/rpc" || verify) {
        if (verify && !witness) {
          // Local configuration only. Upstream headers are never forwarded.
          res.setHeader("X-Solo-Verification", "unconfigured");
          return reply(503, {
            error: "Independent devnet verification is not configured",
          });
        }
        category = "rpc";
        if (req.method !== "POST")
          return reply(405, { error: "POST required" });
        if (req.headers.origin !== appOrigin)
          return reply(403, { error: "Same-origin requests required" });
        if (
          req.headers["content-type"]?.split(";")[0].trim().toLowerCase() !==
          "application/json"
        )
          return reply(415, { error: "JSON required" });
        if (!rateAllowed(client)) {
          res.setHeader("Retry-After", "60");
          return reply(429, { error: "Rate limit exceeded" });
        }
        if (Number(req.headers["content-length"] ?? 0) > MAX_BODY)
          return reply(413, { error: "Request too large" });
        // One fixed buffer. A list of chunks would need far more memory than the
        // body when somebody sends it in tiny pieces.
        const store = Buffer.alloc(MAX_BODY);
        let size = 0;
        for await (const chunk of req) {
          if (size + chunk.length > MAX_BODY) {
            reply(413, { error: "Request too large" });
            return;
          }
          chunk.copy(store, size);
          size += chunk.length;
        }
        let body;
        try {
          body = JSON.parse(store.toString("utf8", 0, size));
        } catch {
          return reply(400, { error: "Invalid JSON" });
        }
        if (
          !body ||
          Array.isArray(body) ||
          body.jsonrpc !== "2.0" ||
          typeof body.method !== "string" ||
          !Object.hasOwn(SHAPES, body.method) ||
          !Array.isArray(body.params) ||
          !natural(body.id)
        )
          return reply(400, { error: "Unsupported RPC request" });
        if (!SHAPES[body.method](body.params))
          return reply(400, { error: "Unsupported parameters" });
        if (verify && !witnessRead(body.method, body.params))
          return reply(400, { error: "Unsupported verification request" });
        // Refused requests never use up what all visitors share. Waiting for the
        // shared offer list takes no place from somebody who wants to repay.
        const shared = allOffers(body.method, body.params);
        if (
          (!shared && activeRpc >= maxConcurrentRpc) ||
          !globalAllowed("all")
        ) {
          res.setHeader("Retry-After", "1");
          return reply(503, { error: "Service busy; retry shortly" });
        }
        if (!shared) {
          activeRpc++;
          admitted = true;
        }
        await ready();
        if (disconnected.signal.aborted) return;
        const answer = shared
          ? await offers(verify, body.params)
          : await ask(
              verify,
              body,
              AbortSignal.any([
                AbortSignal.timeout(20_000),
                disconnected.signal,
              ]),
              maxResponseBytes,
            );
        if (answer.status)
          return reply(answer.status, { error: "Devnet RPC unavailable" });
        if (!("result" in answer))
          return reply(200, {
            jsonrpc: "2.0",
            id: body.id,
            error: {
              code: Number.isInteger(answer.code) ? answer.code : -32000,
              message: "Devnet RPC rejected the request",
            },
          });
        return reply(200, {
          jsonrpc: "2.0",
          id: body.id,
          result: answer.result,
        });
      }
      if (!["GET", "HEAD"].includes(req.method))
        return reply(405, { error: "Method not allowed" });
      // Serve built assets only. No source files, keys or dotfiles.
      const pathname = decodeURIComponent(url.pathname);
      const page =
        pathname === "/" ||
        pathname === "/verify" ||
        pathname === "/verify/" ||
        pathname === "/terms" ||
        pathname === "/terms/" ||
        pathname === "/loans" ||
        pathname === "/loans/" ||
        /^\/loans\/(?:mine|offers|new|[1-9A-HJ-NP-Za-km-z]{32,44})\/?$/.test(
          pathname,
        );
      const asset = /^\/(?:assets|wallets)\/[a-zA-Z0-9._/-]+$/.test(pathname);
      // A visitor with a wrong address gets the app, which says that the page does
      // not exist. Everything else gets the plain error.
      const lost = !page && !asset;
      if (lost && !req.headers.accept?.includes("text/html"))
        return reply(404, { error: "Not found" });
      if (lost) res.statusCode = 404;
      const relative = asset ? pathname.slice(1) : "index.html";
      if (relative.split("/").some((part) => part.startsWith(".")))
        return reply(404, { error: "Not found" });
      const filename = await realpath(resolve(root, relative)).catch(
        () => null,
      );
      const realRoot = await realpath(root);
      if (
        !filename ||
        !filename.startsWith(realRoot + sep) ||
        !MIME[extname(filename)]
      )
        return reply(404, { error: "Not found" });
      res.setHeader("Content-Type", MIME[extname(filename)]);
      if (pathname.startsWith("/assets/"))
        res.setHeader("Cache-Control", "public, max-age=31536000, immutable");
      if (req.method === "HEAD") return res.end();
      res.end(await readFile(filename));
    } catch {
      if (!res.headersSent)
        reply(503, { error: "Service temporarily unavailable", requestId: id });
      else res.end();
    } finally {
      if (admitted) activeRpc--;
    }
  });
  server.requestTimeout = 30_000;
  server.headersTimeout = 10_000;
  server.keepAliveTimeout = 5_000;
  return server;
}

function start() {
  const port = Number(process.env.PORT ?? 4175);
  if (!Number.isInteger(port) || port < 1 || port > 65535)
    throw new Error("Invalid PORT");
  const host = process.env.HOST ?? "127.0.0.1";
  const trustedIngress = process.env.TRUSTED_INGRESS_IPS;
  if (!["127.0.0.1", "::1", "localhost"].includes(host) && !trustedIngress)
    throw new Error(
      "Hosted mode requires trusted ingress and an isolated origin",
    );
  const server = createAppServer({
    trustedIngress,
    appOrigin: process.env.APP_ORIGIN ?? `http://127.0.0.1:${port}`,
    rpcUrl: process.env.RPC_URL ?? "https://api.devnet.solana.com",
    rateLimit: Number(process.env.RPC_RATE_LIMIT ?? 180),
    globalRateLimit: Number(process.env.RPC_GLOBAL_RATE_LIMIT ?? 1200),
    maxConcurrentRpc: Number(process.env.RPC_MAX_CONCURRENT ?? 32),
  });
  let stopping = false;
  for (const signal of ["SIGTERM", "SIGINT"])
    process.on(signal, () => {
      if (stopping) return;
      stopping = true;
      const deadline = setTimeout(() => server.closeAllConnections(), 25_000);
      deadline.unref();
      server.close(() => {
        clearTimeout(deadline);
      });
    });
  server.listen(port, host, () =>
    console.log(JSON.stringify({ event: "server_started", port })),
  );
}

if (
  process.argv[1] &&
  resolve(process.argv[1]) === fileURLToPath(import.meta.url)
)
  start();
