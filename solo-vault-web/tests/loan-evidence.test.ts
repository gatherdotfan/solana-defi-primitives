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
import {
  release,
  recordURL,
  sourceURL,
  vaultRelease,
  type Release,
} from "../src/loan-release";

const now = Date.now(),
  slot = release.deployed + 500;
const observed = {
  program: release.program,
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

function snapshot(pin: Release = release) {
  const key = (value: string) => getAddressEncoder().encode(address(value));
  const program = Buffer.alloc(36),
    data = Buffer.alloc(45 + pin.allocation),
    time = Buffer.alloc(40);
  program.writeUInt32LE(2);
  program.set(key(pin.data), 4);
  data.writeUInt32LE(3);
  data.writeBigUInt64LE(BigInt(pin.deployed), 4);
  data[12] = 1;
  data.set(key(pin.authority), 13);
  data[45] = 127;
  time.writeBigUInt64LE(BigInt(slot));
  time.writeBigInt64LE(BigInt(Math.floor(now / 1000)), 32);
  const row = (
    d: Buffer,
    executable = false,
    owner: string = pin.loader,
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
        [pin.program, pin.data, clock],
        {
          encoding: "base64",
          commitment: "finalized",
          minContextSlot: pin.deployed,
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
test("Vault observation requires the reviewed allocation and checks padding independently from the ELF", async () => {
  const v = vaultRelease;
  const { rpc, bank, data, row } = snapshot(v);
  const initial = await observe(rpc, 0, v);
  assert.equal(data.length, 20029);
  assert.equal(initial.paddingValid, true);
  assert.equal(
    initial.hash,
    createHash("sha256").update(data.subarray(45, 16605)).digest("hex"),
  );
  assert.equal(
    initial.payloadHash,
    createHash("sha256").update(data.subarray(45)).digest("hex"),
  );
  data[16605] = 1;
  bank.value[1] = row(data);
  const dirty = await observe(rpc, 0, v);
  assert.equal(dirty.paddingValid, false);
  assert.equal(dirty.hash, initial.hash);
  assert.notEqual(dirty.payloadHash, initial.payloadHash);
  data[16605] = 0;
  data[16604] = 1;
  bank.value[1] = row(data);
  const changed = await observe(rpc, 0, v);
  assert.equal(changed.paddingValid, true);
  assert.notEqual(changed.hash, initial.hash);
  for (const wrong of [
    data.subarray(0, 16605),
    data.subarray(0, -1),
    Buffer.concat([data, Buffer.alloc(1)]),
  ]) {
    bank.value[1] = row(wrong);
    await assert.rejects(observe(rpc, 0, v));
  }
});
test("Vault release evidence cannot carry over Loan verification, stale facts, altered build inputs or upgrade changes", () => {
  const v = vaultRelease;
  const review = readFileSync(
    new URL("../audit/ARTIFACT-REVIEW.md", import.meta.url),
    "utf8",
  );
  for (const fact of [
    v.program,
    v.data,
    v.sha256,
    v.payloadHash,
    v.source,
    v.authority,
    v.deployed,
    v.bytes,
    v.allocation,
  ])
    assert.ok(review.includes(String(fact)));
  const o = {
    ...observed,
    program: v.program,
    hash: v.sha256,
    deployment: v.deployed,
    paddingValid: true,
    payloadHash: v.payloadHash,
  };
  const rebuilt = {
    ...proof,
    source: v.source,
    tree: v.programTree,
    bytes: v.bytes,
    sha256: v.sha256,
    tools: v.tools,
    lock: v.lock,
    command: v.command,
  };
  assert.equal(compare(o, rebuilt, now, v), "matched");
  assert.equal(compare(o, null, now, v), "recorded");
  assert.equal(compare(o, proof, now, v), "rebuild");
  assert.equal(compare(o, rebuilt, now), "unavailable");
  assert.equal(compare(observed, rebuilt, now, v), "unavailable");
  for (const field of Object.keys(rebuilt))
    assert.equal(
      compare(o, { ...rebuilt, [field]: "changed" }, now, v),
      "rebuild",
      field,
    );
  for (const edit of [
    { hash: "wrong" },
    { payloadHash: "wrong" },
    { paddingValid: false },
    { paddingValid: undefined },
  ])
    assert.equal(compare({ ...o, ...edit }, rebuilt, now, v), "executable");
  assert.equal(compare(o, rebuilt, now + ttl, v), "expired");
  assert.equal(
    compare({ ...o, authority: null }, rebuilt, now, v),
    "deployment",
  );
  assert.equal(
    compare({ ...o, deployment: slot }, rebuilt, now, v),
    "deployment",
  );
  const text = auditRequest(o, rebuilt, v);
  assert.ok(!text.includes(release.source));
  assert.ok(!text.includes("Solo Loan"));
  for (const fact of [
    v.program,
    v.data,
    v.sha256,
    v.payloadHash,
    v.source,
    v.tools,
    v.command,
    v.authority,
    v.lock,
    "3,424",
    "19,984",
    "16,560",
    "Do not execute",
  ])
    assert.ok(text.includes(fact));
});
