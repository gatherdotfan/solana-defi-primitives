import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { address, getAddressEncoder } from "@solana/kit";
import { GENESIS, SYSTEM } from "../src/vault";
import { LOAN } from "../src/loan-wire";
import { type Account, type DevnetRpc } from "../src/rpc";
import {
  auditRequest,
  build,
  compare,
  messages,
  observe,
  ttl,
  clock,
} from "../src/loan-evidence";
import { release, recordURL, sourceURL } from "../src/loan-release";

const now = Date.now(),
  slot = release.deployed + 500;
const observed = {
  slot,
  deployment: release.deployed,
  clockMs: now - 1000,
  checkedAt: now,
  hash: release.sha256,
  authority: release.authority,
};
const proof = {
  source: release.source,
  tree: release.programTree,
  bytes: release.bytes,
  sha256: release.sha256,
  tools: release.tools,
  lock: release.lock,
  command: release.command,
  builtAt: new Date(now - 3000).toISOString(),
};

test("pins reflect the deployment evidence, candidate and devnet build, not the local profile", () => {
  const read = (file: string) =>
    readFileSync(new URL("../../solo-loan/" + file, import.meta.url));
  const record = JSON.parse(
    read("deployments/devnet-v3-2026-12-21.json").toString(),
  );
  const hashes = JSON.parse(read("profiles/release-hashes.json").toString());
  assert.equal(record.verifiedBuildCommit, release.source);
  assert.equal(record.cluster, "devnet");
  assert.ok(release.candidate.startsWith(record.candidateCommit));
  assert.equal(record.onchain.program, LOAN);
  assert.equal(record.onchain.programData, release.data);
  assert.equal(record.onchain.sha256, release.sha256);
  assert.equal(record.onchain.upgradeAuthority, release.authority);
  assert.equal(Number(record.onchain.deploymentSlot), release.deployed);
  assert.equal(
    hashes.devnet["program/target/deploy/solo_loan.so"],
    release.sha256,
  );
  assert.notEqual(
    hashes.local["program/target/deploy/solo_loan.so"],
    release.sha256,
  );
  assert.equal(
    createHash("sha256").update(read("program/Cargo.lock")).digest("hex"),
    release.lock,
  );
});
test("source match requires fresh observations and measured, complete build provenance", () => {
  assert.equal(build, null);
  assert.equal(compare(undefined, proof, now), "unavailable");
  assert.equal(compare(observed, null, now), "recorded");
  assert.equal(compare(observed, proof, now), "matched");
  for (const k of Object.keys(proof))
    assert.equal(
      compare(observed, { ...proof, [k]: "wrong" }, now),
      "rebuild",
      k,
    );
  assert.equal(compare(observed, proof, now + ttl), "expired");
  assert.equal(
    compare({ ...observed, clockMs: now - ttl }, proof, now),
    "expired",
  );
  assert.equal(
    compare({ ...observed, clockMs: now + 60000 }, proof, now),
    "expired",
  );
  assert.equal(compare({ ...observed, hash: "00" }, proof, now), "executable");
  assert.equal(
    compare({ ...observed, deployment: slot }, proof, now),
    "deployment",
  );
  for (const authority of [null, SYSTEM])
    assert.equal(compare({ ...observed, authority }, proof, now), "deployment");
});
test("copyable request separates observed values, pins and independent scope", () => {
  const text = auditRequest({ ...observed, authority: null }, proof);
  for (const fact of [
    release.program,
    release.data,
    GENESIS,
    release.authority,
    release.source,
    release.sha256,
    release.command,
    release.lock,
    sourceURL,
    recordURL,
    slot.toString(),
    "authority none",
    "Rust-to-Lean",
    "Never ask",
    "Do not execute",
    "liveness",
    "Squads",
  ])
    assert.ok(text.includes(fact), fact);
  assert.ok(text.includes(messages.deployment));
  assert.ok(!text.includes(messages.matched));
  assert.ok(auditRequest(undefined, null).includes("No usable live snapshot"));
});

function snapshot() {
  const key = (value: string) => getAddressEncoder().encode(address(value));
  const program = Buffer.alloc(36),
    data = Buffer.alloc(45 + release.bytes),
    time = Buffer.alloc(40);
  program.writeUInt32LE(2);
  program.set(key(release.data), 4);
  data.writeUInt32LE(3);
  data.writeBigUInt64LE(BigInt(release.deployed), 4);
  data[12] = 1;
  data.set(key(release.authority), 13);
  data[45] = 127;
  time.writeBigUInt64LE(BigInt(slot));
  time.writeBigInt64LE(BigInt(Math.floor(now / 1000)), 32);
  const row = (
    d: Buffer,
    executable = false,
    owner: string = release.loader,
  ): Account => ({
    owner,
    executable,
    lamports: 1,
    data: [d.toString("base64"), "base64"],
  });
  const bank = {
    context: { slot },
    value: [
      row(program, true),
      row(data),
      row(time, false, "Sysvar1111111111111111111111111111111111111"),
    ],
  };
  const rpc = {
    call: async (method: string, params: unknown[]) => {
      if (method === "getGenesisHash") return GENESIS;
      assert.equal(method, "getMultipleAccounts");
      assert.deepEqual(params, [
        [LOAN, release.data, clock],
        {
          encoding: "base64",
          commitment: "finalized",
          minContextSlot: release.deployed,
        },
      ]);
      return bank;
    },
  } as Pick<DevnetRpc, "call">;
  return { rpc, bank, data, program, time, row };
}
test("loader v3 hashes every byte after 45 including all trailing zeros, independently decodes authority", async () => {
  const { rpc, bank, data, row } = snapshot();
  const o = await observe(rpc);
  assert.equal(
    o.hash,
    createHash("sha256").update(data.subarray(45)).digest("hex"),
  );
  assert.equal(o.authority, release.authority);
  assert.equal(o.slot, slot);
  assert.equal(compare(o, proof), "executable");
  data[12] = 0;
  bank.value[1] = row(data);
  assert.equal((await observe(rpc)).authority, null);
});
test("rejects wrong cluster, program link, executable flags, owners, tags, lengths, option, clock and future upgrade", async () => {
  await assert.rejects(observe({ call: async <T>() => "wrong" as T }));
  const invalid: Array<(s: ReturnType<typeof snapshot>) => void> = [
    (s) => (s.bank.value[0].owner = SYSTEM),
    (s) => (s.bank.value[1].owner = SYSTEM),
    (s) => (s.bank.value[2].owner = SYSTEM),
    (s) => (s.bank.value[0].executable = false),
    (s) => (s.bank.value[1].executable = true),
    (s) => {
      s.program[4] ^= 1;
      s.bank.value[0] = s.row(s.program, true);
    },
    (s) => {
      s.program[0] = 3;
      s.bank.value[0] = s.row(s.program, true);
    },
    (s) => {
      s.data[0] = 2;
      s.bank.value[1] = s.row(s.data);
    },
    (s) => {
      s.data[12] = 2;
      s.bank.value[1] = s.row(s.data);
    },
    (s) => (s.bank.value[1] = s.row(s.data.subarray(1))),
    (s) => (s.bank.value[1] = s.row(Buffer.concat([s.data, Buffer.alloc(1)]))),
    (s) => s.bank.context.slot++,
    (s) => {
      s.data.writeBigUInt64LE(BigInt(slot + 1), 4);
      s.bank.value[1] = s.row(s.data);
    },
    (s) => s.bank.value.pop(),
  ];
  for (const change of invalid) {
    const s = snapshot();
    change(s);
    await assert.rejects(observe(s.rpc));
  }
});
