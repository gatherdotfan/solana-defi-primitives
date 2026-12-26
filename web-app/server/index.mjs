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
const METHODS = new Set([
  "getGenesisHash",
  "getFeeForMessage",
  "getAccountInfo",
  "getMultipleAccounts",
  "getProgramAccounts",
  "getMinimumBalanceForRentExemption",
  "getLatestBlockhash",
  "isBlockhashValid",
  "getFirstAvailableBlock",
  "getEpochInfo",
  "getBlockHeight",
  "getSignatureStatuses",
  "simulateTransaction",
  "sendTransaction",
]);
const key = (v) =>
  typeof v === "string" && /^[1-9A-HJ-NP-Za-km-z]{32,44}$/.test(v);
// The witness has no broadcast, simulation or arbitrary URL API. Its only search
// is the fixed list of loans, because one server alone can miss some.
function witnessRead(method, params) {
  const [first, options] = params;
  if (method === "getProgramAccounts") return permitted(method, params);
  if (method === "getGenesisHash" || method === "getFirstAvailableBlock")
    return params.length === 0;
  if (
    method === "getLatestBlockhash" ||
    method === "getEpochInfo" ||
    method === "getBlockHeight"
  )
    return (
      params.length === 1 &&
      ["confirmed", "finalized"].includes(first?.commitment) &&
      Object.keys(first).length === 1
    );
  if (params.length !== 2) return false;
  if (method === "getSignatureStatuses")
    return (
      Array.isArray(first) &&
      first.length === 1 &&
      typeof first[0] === "string" &&
      /^[1-9A-HJ-NP-Za-km-z]{64,88}$/.test(first[0]) &&
      options?.searchTransactionHistory === true &&
      Object.keys(options).length === 1
    );
  if (method === "getAccountInfo")
    return (
      key(first) &&
      options?.encoding === "base64" &&
      options.commitment === "confirmed" &&
      Object.keys(options).length === 2
    );
  if (method === "isBlockhashValid")
    return (
      key(first) &&
      ["confirmed", "finalized"].includes(options?.commitment) &&
      Number.isSafeInteger(options.minContextSlot) &&
      options.minContextSlot >= 0 &&
      Object.keys(options).length === 2
    );
  return false;
}
function permitted(method, params) {
  const [id, opts] = params;
  if (method === "getFeeForMessage")
    return (
      params.length === 2 &&
      typeof id === "string" &&
      /^[A-Za-z0-9+/=]{1,2048}$/.test(id) &&
      opts?.commitment === "confirmed" &&
      Object.keys(opts).length === 1
    );
  if (method !== "getProgramAccounts") return true;
  const f = opts?.filters;
  if (
    id !== LOAN ||
    params.length !== 2 ||
    opts?.encoding !== "base64" ||
    opts.commitment !== "confirmed" ||
    Object.keys(opts).length !== 3 ||
    !Array.isArray(f) ||
    f.length !== 2 ||
    f[0]?.dataSize !== 129
  )
    return false;
  const m = f[1]?.memcmp;
  // All open offers (phase 1), or the loans of one wallet.
  if (m?.offset === 0) return m.bytes === "2";
  return (
    key(m?.bytes) &&
    m.bytes !== "11111111111111111111111111111111" &&
    [47, 79].includes(m.offset)
  );
}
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
      if (bytes > limit) throw new Error("Response too large");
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
        if (!globalAllowed("all") || activeRpc >= maxConcurrentRpc) {
          res.setHeader("Retry-After", "1");
          return reply(503, { error: "Service busy; retry shortly" });
        }
        activeRpc++;
        admitted = true;
        if (Number(req.headers["content-length"] ?? 0) > 65_536)
          return reply(413, { error: "Request too large" });
        let size = 0;
        const chunks = [];
        for await (const chunk of req) {
          size += chunk.length;
          if (size > 65_536) {
            reply(413, { error: "Request too large" });
            return;
          }
          chunks.push(chunk);
        }
        let body;
        try {
          body = JSON.parse(Buffer.concat(chunks).toString("utf8"));
        } catch {
          return reply(400, { error: "Invalid JSON" });
        }
        if (
          !body ||
          Array.isArray(body) ||
          body.jsonrpc !== "2.0" ||
          !METHODS.has(body.method) ||
          !Array.isArray(body.params) ||
          !(typeof body.id === "number" || typeof body.id === "string")
        )
          return reply(400, { error: "Unsupported RPC request" });
        // Bound amplification on the one batch account method used by the app.
        if (
          body.method === "getMultipleAccounts" &&
          (!Array.isArray(body.params[0]) || body.params[0].length > 20)
        )
          return reply(400, { error: "At most 20 accounts permitted" });
        if (
          (verify ||
            [
              "isBlockhashValid",
              "getFirstAvailableBlock",
              "getEpochInfo",
            ].includes(body.method)) &&
          !witnessRead(body.method, body.params)
        )
          return reply(400, { error: "Unsupported verification request" });
        if (!permitted(body.method, body.params))
          return reply(400, {
            error: "Unsupported discovery or transaction query",
          });
        await ready();
        if (disconnected.signal.aborted) return;
        const response = await fetchImpl(verify ? witness : upstream, {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({
            jsonrpc: "2.0",
            id: body.id,
            method: body.method,
            params: body.params,
          }),
          signal: AbortSignal.any([
            AbortSignal.timeout(20_000),
            disconnected.signal,
          ]),
          redirect: "error",
        });
        if (!response.ok)
          return reply(response.status === 429 ? 429 : 502, {
            error: "Devnet RPC unavailable",
          });
        // Never forward upstream headers/errors containing a provider URL or API key.
        const data = await boundedJson(response, maxResponseBytes);
        if (data.error)
          return reply(200, {
            jsonrpc: "2.0",
            id: body.id,
            error: {
              code: Number.isInteger(data.error.code)
                ? data.error.code
                : -32000,
              message: "Devnet RPC rejected the request",
            },
          });
        if (
          data?.jsonrpc !== "2.0" ||
          data.id !== body.id ||
          !Object.hasOwn(data, "result")
        )
          throw new Error("Invalid RPC response");
        return reply(200, { jsonrpc: "2.0", id: body.id, result: data.result });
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
