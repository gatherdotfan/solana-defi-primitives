import { address } from "@solana/kit";
import { test } from "node:test";
import assert from "node:assert/strict";
import type { IncomingMessage } from "node:http";
import type { Sql } from "postgres";
import { indexHandler } from "../scripts/chain/http";
import { DevnetRpc } from "../src/rpc";
import { GENESIS, PROGRAM, SYSTEM, transferInstruction } from "../src/vault";
import { readPending, savePending } from "../src/pending";

test("both providers must recognize the compiled message lifetime, at or above its issuing slot", async () => {
  const witness = new DevnetRpc("witness");
  const rpc = new DevnetRpc("primary", witness);
  const responses = [
    { context: { slot: 51 }, value: true },
    { context: { slot: 50 }, value: true },
  ];
  let genesis = GENESIS;
  const checks: number[] = [];
  for (const [i, p] of [rpc, witness].entries())
    p.call = async <T>(method: string, params: unknown[] = []) => {
      if (method === "getGenesisHash")
        return (i === 1 ? genesis : GENESIS) as T;
      if (method === "getAccountInfo")
        return { value: { executable: true } } as T;
      if (method === "getLatestBlockhash") {
        assert.equal(i, 1);
        return {
          context: { slot: 50 },
          value: { blockhash: SYSTEM, lastValidBlockHeight: 180 },
        } as T;
      }
      if (method === "isBlockhashValid") {
        assert.deepEqual(params, [
          SYSTEM,
          { commitment: "confirmed", minContextSlot: 50 },
        ]);
        checks.push(i);
        return responses[i] as T;
      }
      throw Error(method);
    };
  const prepared = await rpc.prepare(PROGRAM, [
    transferInstruction(PROGRAM, address(GENESIS), 1n),
  ]);
  await rpc.verifyLifetime(prepared);
  assert.deepEqual(checks.sort(), [0, 1]);
  for (const i of [0, 1]) {
    responses[i].value = false;
    await assert.rejects(rpc.verifyLifetime(prepared), /blockhash/);
    responses[i].value = true;
    responses[i].context.slot = 49;
    await assert.rejects(rpc.verifyLifetime(prepared), /blockhash/);
    responses[i].context.slot = 50;
  }
  genesis = "different";
  await assert.rejects(rpc.verifyLifetime(prepared), /not Solana devnet/);
  await assert.rejects(
    rpc.verifyLifetime({ ...prepared, lifetime: { slot: 50, hash: PROGRAM } }),
    /lifetime changed/,
  );
  for (const single of [
    new DevnetRpc("one"),
    new DevnetRpc("one", new DevnetRpc("one")),
  ])
    await assert.rejects(
      single.verifyLifetime(prepared),
      /Independent devnet verification/,
    );
});

test("expiry needs two fresh history rechecks, sufficient coverage, finalized heights and an invalid hash on both", async () => {
  for (const mismatch of [
    "valid",
    "stale",
    "history",
    "bank",
    "truncated",
    "wrongNetwork",
    "unavailable",
    "none",
  ]) {
    const witness = new DevnetRpc("witness");
    const rpc = new DevnetRpc("primary", witness);
    for (const p of [rpc, witness]) {
      let reads = 0;
      const is = (name: string) => p === witness && mismatch === name;
      p.call = async <T>(method: string, params: unknown[] = []) => {
        switch (method) {
          case "getGenesisHash":
            return (is("wrongNetwork") ? "different" : GENESIS) as T;
          case "getSignatureStatuses":
            reads++;
            if (is("unavailable")) throw Error("unavailable");
            return {
              context: { slot: reads === 2 && is("history") ? 150 : 160 },
              value: [null],
            } as T;
          case "getEpochInfo":
            assert.deepEqual(params, [{ commitment: "finalized" }]);
            return {
              blockHeight: is("bank") ? 100 : 101,
              absoluteSlot: 151,
            } as T;
          case "getFirstAvailableBlock":
            return (is("truncated") ? 51 : 50) as T;
          case "isBlockhashValid":
            assert.deepEqual(params, [
              SYSTEM,
              { commitment: "finalized", minContextSlot: 151 },
            ]);
            return {
              context: { slot: is("stale") ? 150 : 152 },
              value: is("valid"),
            } as T;
          default:
            throw Error(method);
        }
      };
    }
    const result = rpc.transactionStatus("fixture", 100, {
      slot: 50,
      hash: SYSTEM,
    });
    if (["history", "wrongNetwork", "unavailable"].includes(mismatch))
      await assert.rejects(result);
    else
      assert.equal(await result, mismatch === "none" ? "expired" : "pending");
  }
});

test("new pending records keep the reviewed hash and slot, malformed metadata cannot authorize retry", () => {
  let raw: string | null = null;
  const storage = {
    getItem: () => raw,
    setItem: (_key: string, value: string) => {
      raw = value;
    },
  };
  const record = {
    signature: "1".repeat(64),
    lastValidBlockHeight: 100,
    summary: "Review deposit",
    lifetime: { slot: 55, hash: SYSTEM },
  };
  savePending(storage, record);
  assert.deepEqual(readPending(storage), record);
  for (const lifetime of [
    { slot: 55, hash: "invalid" },
    { slot: -1, hash: SYSTEM },
    null,
  ]) {
    raw = JSON.stringify({ ...record, lifetime });
    assert.throws(() => readPending(storage), /saved transaction/);
    assert(raw);
  }
});

test("hook authentication precedes request body and database access, including duplicate metadata", async () => {
  let touched = false;
  const db = (() => {
    touched = true;
    throw Error("unexpected query");
  }) as unknown as Sql;
  const secret = "fixture".repeat(6);
  const handler = indexHandler(db, { secret, db });
  const url = new URL("https://example.invalid/hooks/helius");
  for (const authorization of [
    undefined,
    ["x".repeat(secret.length)],
    [secret, secret],
  ]) {
    const req = {
      method: "POST",
      headers: {},
      headersDistinct: { authorization },
      iterator() {
        touched = true;
        throw Error("unexpected body read");
      },
    } as unknown as IncomingMessage;
    assert.equal(handler.authorizeHook?.(req, url), false);
    assert.deepEqual(await handler(req, url), [403, {}]);
    assert.equal(touched, false);
  }
});

test("preparation distinguishes a disabled verifier from transport failures and wrong genesis", async (t) => {
  const rpc = new DevnetRpc("/rpc", new DevnetRpc("/witness"));
  let reply: () => Response;
  t.mock.method(globalThis, "fetch", async (url: string) => {
    assert.equal(url, "/witness");
    return reply();
  });
  const marked = { "X-Solo-Verification": "unconfigured" };
  reply = () => new Response("fixture", { status: 503, headers: marked });
  await assert.rejects(
    rpc.prepare(PROGRAM, []),
    /Browsing only.*not configured.*Signing is disabled/,
  );
  for (const response of [
    () => new Response("unconfigured", { status: 503 }),
    () => new Response("fixture", { status: 502, headers: marked }),
    () => new Response("not JSON"),
    () => {
      throw Error("fixture timeout");
    },
  ]) {
    reply = response;
    await assert.rejects(
      rpc.prepare(PROGRAM, []),
      (error: Error) =>
        error.message.includes("unavailable right now") &&
        !/fixture|not configured|Browsing only/.test(error.message),
    );
  }
  reply = () =>
    Response.json(
      { jsonrpc: "2.0", id: 1, result: "wrong" },
      { headers: marked },
    );
  await assert.rejects(rpc.prepare(PROGRAM, []), /not Solana devnet/);
});
