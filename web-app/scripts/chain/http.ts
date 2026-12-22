import type { IncomingMessage } from "node:http";
import { timingSafeEqual } from "node:crypto";
import { signature } from "@solana/kit";
import type { Sql } from "postgres";
import { InvalidQuery, readIndex } from "./read";
import { scope } from "./evidence";

export function indexHandler(reader: Sql, hook?: { secret: string; db: Sql }) {
  if (hook && hook.secret.length < 32)
    throw new Error("Webhook secret too short");
  const authorizeHook = (req: IncomingMessage, url: URL) => {
    if (
      !hook ||
      req.method !== "POST" ||
      url.search ||
      req.headers.origin !== undefined
    )
      return false;
    const values = req.headersDistinct.authorization;
    if (values?.length !== 1) return false;
    const token = Buffer.from(values[0]),
      secret = Buffer.from(hook.secret);
    return token.length === secret.length && timingSafeEqual(token, secret);
  };
  const handle = async (
    req: IncomingMessage,
    url: URL,
  ): Promise<[number, unknown]> => {
    if (url.pathname !== "/hooks/helius") {
      if (req.method !== "GET") return [405, {}];
      try {
        return [200, await readIndex(reader, url)];
      } catch (e) {
        return [
          e instanceof InvalidQuery ? 400 : 503,
          { error: "Index request unavailable" },
        ];
      }
    }
    if (!hook) return [404, {}];
    if (!authorizeHook(req, url)) return [403, {}];
    if (req.headers["content-type"]?.split(";")[0] !== "application/json")
      return [415, {}];
    const limit = 512 * 1024,
      chunks: Buffer[] = [];
    if (Number(req.headers["content-length"]) > limit) return [413, {}];
    let size = 0;
    for await (const part of req.iterator({ destroyOnReturn: false })) {
      size += part.length;
      if (size > limit) {
        req.resume();
        return [413, {}];
      }
      chunks.push(part);
    }
    let signatures: string[];
    try {
      const payload = JSON.parse(Buffer.concat(chunks).toString());
      if (!Array.isArray(payload) || !payload.length || payload.length > 32)
        return [400, {}];
      signatures = payload.map((item) => {
        const sig = item.transaction.signatures[0];
        if (typeof sig !== "string" || sig.length > 88)
          throw new InvalidQuery();
        return signature(sig);
      });
    } catch {
      return [400, {}];
    }
    await hook.db`select chain.accept(${scope},${signatures}::text[])`;
    return [200, { accepted: true }];
  };
  return Object.assign(handle, {
    authorizeHook: hook ? authorizeHook : undefined,
  });
}
