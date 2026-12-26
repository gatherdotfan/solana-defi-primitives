import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { address, getAddressEncoder } from "@solana/kit";
import { GENESIS, SYSTEM } from "../src/solana";
import { LOAN, TREASURY, USDC } from "../src/loan-wire";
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
  loanRecordURL,
  loanSourceURL,
  release,
  type Rebuild,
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
const rebuilt: Rebuild = {
  source: release.source,
  tree: release.programTree,
  bytes: release.bytes,
  sha256: release.sha256,
  tools: release.tools,
  lock: release.lock,
  command: release.command,
  builtAt: new Date(now - 3000).toISOString(),
};

test("Loan pins name the present devnet program and the published source", () => {
  assert.equal(release.program, LOAN);
  assert.equal(release.program, "8aDAy3oHo9E6DEqE2iLKgdVH8eFRd1qfnzZYXYTiHo6K");
  assert.match(release.source, /^[0-9a-f]{40}$/);
  assert.match(release.programTree, /^[0-9a-f]{40}$/);
  assert.equal(release.bytes, 34408);
  // The whole allocation is the ELF, so nothing is trimmed or padded.
  assert.equal(release.allocation, release.bytes);
  assert.match(release.sha256, /^[0-9a-f]{64}$/);
  assert.match(release.command, /--features devnet/);
});
test("Loan pins fit the program source", () => {
  const file = (path: string) =>
    new URL("../../solo-loan/program/" + path, import.meta.url);
  assert.equal(
    createHash("sha256")
      .update(readFileSync(file("Cargo.lock")))
      .digest("hex"),
    release.lock,
  );
  const devnet = readFileSync(file("src/lib.rs"))
    .toString()
    .split('#[cfg(feature = "devnet")]')
    .slice(1)
    .map((part) => /from_str_const\(\s*"(\w+)"/.exec(part)![1]);
  assert.deepEqual(devnet, [USDC, TREASURY]);
});
test("without the right rebuild the loan check is never a match", () => {
  assert.equal(build, null);
  assert.equal(compare(undefined, null, now), "unavailable");
  assert.equal(compare(observed, null, now), "recorded");
  assert.equal(compare(observed, null, now + ttl), "expired");
  assert.equal(
    compare({ ...observed, clockMs: now - ttl }, null, now),
    "expired",
  );
  assert.equal(
    compare({ ...observed, clockMs: now + 60000 }, null, now),
    "expired",
  );
  assert.equal(compare({ ...observed, hash: "00" }, null, now), "executable");
  assert.equal(
    compare({ ...observed, deployment: slot }, null, now),
    "deployment",
  );
  for (const authority of [null, SYSTEM])
    assert.equal(compare({ ...observed, authority }, null, now), "deployment");
});
test("a rebuild matches only with the same source, inputs and bytes, and hides no change on devnet", () => {
  assert.equal(compare(observed, rebuilt, now), "matched");
  for (const field of Object.keys(rebuilt))
    assert.equal(
      compare(observed, { ...rebuilt, [field]: "changed" }, now),
      "rebuild",
      field,
    );
  // A rebuild that is newer than the look at devnet cannot belong to it.
  const later = { ...rebuilt, builtAt: new Date(now + 1000).toISOString() };
  assert.equal(compare(observed, later, now), "rebuild");
  assert.equal(compare(undefined, rebuilt, now), "unavailable");
  assert.equal(
    compare({ ...observed, program: SYSTEM }, rebuilt, now),
    "unavailable",
  );
  assert.equal(
    compare({ ...observed, hash: "00" }, rebuilt, now),
    "executable",
  );
  assert.equal(compare(observed, rebuilt, now + ttl), "expired");
  for (const edit of [{ authority: null }, { deployment: slot }])
    assert.equal(compare({ ...observed, ...edit }, rebuilt, now), "deployment");
});
test("Loan audit request names the pinned source and separates observed values from pins", () => {
  const text = auditRequest({ ...observed, authority: null }, null);
  for (const fact of [
    "Solo Loan v2",
    release.program,
    release.data,
    GENESIS,
    release.authority,
    release.sha256,
    release.command,
    release.lock,
    release.tools,
    slot.toString(),
    "authority none",
    release.source,
    release.programTree,
    loanSourceURL,
    loanRecordURL,
    "Do not review that one instead",
    "Never ask",
    "34,453 bytes",
    "34,408-byte",
    "late repayment",
  ])
    assert.ok(text.includes(fact), fact);
  assert.ok(text.includes(messages.deployment));
  assert.ok(!text.includes(messages.matched));
  assert.ok(!/null|undefined/.test(text));
  assert.ok(text.includes("No source rebuild in this web build"));
  const matched = auditRequest(observed, rebuilt);
  assert.ok(matched.includes(messages.matched));
  assert.ok(matched.includes("Web build reproduction " + rebuilt.builtAt));
  assert.ok(auditRequest(undefined, null).includes("No usable live snapshot"));
  // Facts of another program never reach this request.
  assert.ok(
    auditRequest({ ...observed, program: SYSTEM }, null).includes(
      "No usable live snapshot",
    ),
  );
});

function snapshot(pin = release) {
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
  assert.equal(compare(o, null), "executable");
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
