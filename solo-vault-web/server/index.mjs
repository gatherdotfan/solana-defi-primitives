import { createServer } from "node:http";
import { readFile, realpath, stat } from "node:fs/promises";
import { resolve, extname, sep } from "node:path";
import { fileURLToPath } from "node:url";
import { randomUUID } from "node:crypto";

const GENESIS = "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG";
const METHODS = new Set([
  "getGenesisHash",
  "getAccountInfo",
  "getMultipleAccounts",
  "getProgramAccounts",
  "getMinimumBalanceForRentExemption",
  "getLatestBlockhash",
  "getBlockHeight",
  "getSignatureStatuses",
  "simulateTransaction",
  "sendTransaction",
]);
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
  rateLimit = 180,
  maxResponseBytes = 2_000_000,
} = {}) {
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
  const server = createServer(async (req, res) => {
    const id = randomUUID(),
      started = Date.now();
    let category = "static";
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
      if (req.headers.host !== origin.host)
        return reply(403, { error: "Unrecognized host" });
      const url = new URL(req.url, appOrigin);
      if (url.pathname === "/healthz" && req.method === "GET")
        return reply(200, { status: "ok" });
      if (url.pathname === "/readyz" && req.method === "GET") {
        category = "readiness";
        await ready();
        return reply(200, { status: "ready", cluster: "devnet" });
      }
      if (url.pathname === "/rpc") {
        category = "rpc";
        if (req.method !== "POST")
          return reply(405, { error: "POST required" });
        if (req.headers.origin !== appOrigin)
          return reply(403, { error: "Same-origin requests required" });
        if (!req.headers["content-type"]?.startsWith("application/json"))
          return reply(415, { error: "JSON required" });
        if (!rateAllowed(req.socket.remoteAddress ?? "unknown")) {
          res.setHeader("Retry-After", "60");
          return reply(429, { error: "Rate limit exceeded" });
        }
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
        if (body.method === "getProgramAccounts") {
          const [program, options] = body.params;
          const filters = options?.filters;
          if (
            body.params.length !== 2 ||
            program !== "GfwsbvZxLU4Jyyw7StcFBzTAvMh7ztPdn9VkYZE4xLgw" ||
            options?.encoding !== "base64" ||
            options?.commitment !== "confirmed" ||
            !Array.isArray(filters) ||
            filters.length !== 2 ||
            filters[0]?.dataSize !== 115 ||
            ![10, 42, 74].includes(filters[1]?.memcmp?.offset) ||
            !/^[1-9A-HJ-NP-Za-km-z]{32,44}$/.test(
              filters[1]?.memcmp?.bytes ?? "",
            )
          )
            return reply(400, {
              error: "Only wallet-filtered Solo Vault discovery permitted",
            });
        }
        await ready();
        const response = await fetchImpl(upstream, {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify(body),
          signal: AbortSignal.timeout(20_000),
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
        if (!Object.hasOwn(data, "result"))
          throw new Error("Invalid RPC response");
        return reply(200, { jsonrpc: "2.0", id: body.id, result: data.result });
      }
      if (!["GET", "HEAD"].includes(req.method))
        return reply(405, { error: "Method not allowed" });
      // Serve built assets only. No SPA catch-all, source files, keys or dotfiles.
      const pathname = decodeURIComponent(url.pathname);
      const page =
        pathname === "/" ||
        pathname === "/vaults" ||
        pathname === "/vaults/" ||
        pathname === "/loans" ||
        pathname === "/loans/" ||
        /^\/vaults\/(?:new|[1-9A-HJ-NP-Za-km-z]{32,44})\/?$/.test(pathname);
      if (!page && !/^\/(?:assets|wallets)\/[a-zA-Z0-9._/-]+$/.test(pathname))
        return reply(404, { error: "Not found" });
      const relative = page ? "index.html" : pathname.slice(1);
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
    }
  });
  server.requestTimeout = 30_000;
  server.headersTimeout = 10_000;
  server.keepAliveTimeout = 5_000;
  return server;
}

if (
  process.argv[1] &&
  resolve(process.argv[1]) === fileURLToPath(import.meta.url)
) {
  const port = Number(process.env.PORT ?? 4175);
  if (!Number.isInteger(port) || port < 1 || port > 65535)
    throw new Error("Invalid PORT");
  const server = createAppServer({
    appOrigin: process.env.APP_ORIGIN ?? `http://127.0.0.1:${port}`,
    rpcUrl: process.env.RPC_URL ?? "https://api.devnet.solana.com",
  });
  server.listen(port, process.env.HOST ?? "127.0.0.1", () =>
    console.log(JSON.stringify({ event: "server_started", port })),
  );
}
