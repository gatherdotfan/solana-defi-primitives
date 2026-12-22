import assert from "node:assert/strict";
import { test } from "node:test";
import { randomVaultId, unusedVaultId } from "../src/vault-id";
import { SYSTEM, MAX_U64, deriveVault } from "../src/vault";

test("generated IDs fit the contract u64 and occupied addresses are skipped", async () => {
  const random = randomVaultId();
  assert.ok(random >= 0n && random <= MAX_U64);
  let next = 0n;
  let checks = 0;
  const result = await unusedVaultId(
    SYSTEM,
    async () => (++checks === 1 ? {} : null),
    () => next++,
  );
  assert.equal(result.id, 1n);
  assert.equal(result.vault, (await deriveVault(SYSTEM, 1n))[0]);
  assert.equal(checks, 2);
});

test("ID selection bounds collisions and propagates RPC failures", async () => {
  let checks = 0;
  await assert.rejects(
    unusedVaultId(
      SYSTEM,
      async () => {
        checks++;
        return {};
      },
      () => 0n,
    ),
    /unused vault/,
  );
  assert.equal(checks, 8);
  await assert.rejects(
    unusedVaultId(
      SYSTEM,
      async () => {
        throw new Error("RPC unavailable");
      },
      () => 0n,
    ),
    /RPC unavailable/,
  );
});
