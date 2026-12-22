// Read-only cross-check against one independent finalized bank. No browser or wallet.
import postgres from "postgres";
import { readIndex } from "./read";
import { transport, finalized } from "./evidence";
import { GENESIS } from "../../src/vault";
import { check } from "../../src/loan-wire";
import type { Account } from "../../src/rpc";
const db = postgres({
  connect_timeout: 3,
  connection: { statement_timeout: 2000 },
});
const rpc = transport(process.env.RPC_URL ?? "https://api.devnet.solana.com");
const wallet = process.argv[2];
try {
  const samples = [];
  for (const path of ["vaults?", "loans?view=mine&"]) {
    const start = performance.now();
    const { rows, meta } = await readIndex(
      db,
      new URL("http://localhost/api/index/" + path + "wallet=" + wallet),
    );
    check(rows.length && meta.finality === "finalized" && !meta.stale);
    samples.push(...rows);
    console.log({
      kind: path.split("?")[0],
      rows: rows.length,
      bytes: Buffer.byteLength(JSON.stringify(rows)),
      dbMs: performance.now() - start,
    });
  }
  check((await rpc("getGenesisHash")) === GENESIS);
  const minContextSlot = Math.max(...samples.map((r) => Number(r.slot)));
  const result = await rpc<{ context: { slot: number }; value: Account[] }>(
    "getMultipleAccounts",
    [
      samples.map((r) => r.address),
      { ...finalized, minContextSlot, encoding: "base64" },
    ],
  );
  check(
    result.context.slot >= minContextSlot &&
      result.value.length === samples.length,
  );
  for (const [i, row] of samples.entries()) {
    const direct = result.value[i];
    check(
      direct.owner === row.program &&
        !direct.executable &&
        String(direct.lamports) === row.lamports &&
        direct.data[0] === row.data,
    );
  }
  console.log({
    matched: samples.length,
    slot: result.context.slot,
    comparisonRPC: 2,
  });
} catch {
  console.error(
    "Comparison unavailable or records differ. Reconcile and check again.",
  );
  process.exitCode = 1;
} finally {
  await db.end();
}
