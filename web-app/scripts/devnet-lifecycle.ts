// Explicit opt-in; keys are read only by this Node script, never imported by the browser app.
import assert from "node:assert/strict";
import { readFile, mkdir, writeFile } from "node:fs/promises";
import { resolve } from "node:path";
import {
  createKeyPairSignerFromBytes,
  getBase64EncodedWireTransaction,
  signTransaction,
  AccountRole,
  type Instruction,
  type KeyPairSigner,
} from "@solana/kit";
import { DevnetRpc, safeLamports } from "../src/rpc";
import {
  PROGRAM,
  SYSTEM,
  createInstruction,
  deriveVault,
  transferInstruction,
  withdrawInstruction,
} from "../src/vault";

if (process.env.SOLO_VAULT_RUN_DEVNET !== "1")
  throw new Error(
    "Set SOLO_VAULT_RUN_DEVNET=1 to authorize devnet transactions and fees.",
  );
const root = resolve(import.meta.dirname, "../..");
const walletRoot = resolve(root, "wallets");
async function key(relative: string) {
  return createKeyPairSignerFromBytes(
    Uint8Array.from(
      JSON.parse(await readFile(resolve(walletRoot, relative), "utf8")),
    ),
  );
}
const payer = await key("devnet-deployer.json");
const primary = await key("solo-vault/devnet-primary.json");
const backup = await key("solo-vault/devnet-backup.json");
const donor = await key("solo-vault/devnet-donor.json");
const recipient = await key("solo-vault/devnet-recipient.json");
const rpc = new DevnetRpc();
await rpc.assertDevnet();
const reserve = await rpc.reserve();
const recipientReserve = await rpc.reserve(0);
const baseId = BigInt(Date.now());
const [vault] = await deriveVault(recipient.address, baseId);
const [solo] = await deriveVault(recipient.address, baseId + 1n);
const results: { name: string; signature: string; result: string }[] = [];
const output = resolve(
  import.meta.dirname,
  "../artifacts/devnet-lifecycle.json",
);
const snapshot = async () => rpc.accounts([vault, solo, recipient.address]);
async function persist() {
  await mkdir(resolve(import.meta.dirname, "../artifacts"), {
    recursive: true,
  });
  await writeFile(
    output,
    JSON.stringify(
      {
        program: PROGRAM,
        cluster: "devnet",
        upgradeAuthority: payer.address,
        baseId: baseId.toString(),
        vault,
        solo,
        recipient: recipient.address,
        primary: primary.address,
        backup: backup.address,
        reserve: reserve.toString(),
        results,
      },
      null,
      2,
    ) + "\n",
  );
}
async function run(
  name: string,
  instructions: Instruction[],
  extra: KeyPairSigner[] = [],
  expected?: number,
  version: 0 | 1 = 0,
) {
  const before = await snapshot();
  const prepared = await rpc.prepare(payer.address, instructions, version);
  const signed = await signTransaction(
    [
      payer.keyPair,
      ...extra.filter((s) => s.address !== payer.address).map((s) => s.keyPair),
    ],
    prepared.transaction,
  );
  let signature: string;
  if (expected !== undefined) {
    const sim = await rpc.simulate(signed);
    assert.deepEqual(
      sim.err,
      { InstructionError: [instructions.length - 1, { Custom: expected }] },
      `${name}: expected exact custom error`,
    );
    signature = await rpc.call<string>("sendTransaction", [
      getBase64EncodedWireTransaction(signed),
      { encoding: "base64", skipPreflight: true, maxRetries: 3 },
    ]);
    let confirmed = false;
    for (let n = 0; n < 60; n++) {
      await new Promise((resolve) => setTimeout(resolve, 1500));
      const {
        value: [status],
      } = await rpc.call<{
        value: ({ err: unknown; confirmationStatus: string } | null)[];
      }>("getSignatureStatuses", [
        [signature],
        { searchTransactionHistory: true },
      ]);
      if (
        status?.confirmationStatus === "confirmed" ||
        status?.confirmationStatus === "finalized"
      ) {
        assert.deepEqual(status.err, sim.err);
        confirmed = true;
        break;
      }
    }
    assert(confirmed, `Timed out confirming expected rejection: ${signature}`);
    assert.deepEqual(
      await snapshot(),
      before,
      `${name}: failed transaction changed vaults or recipient`,
    );
  } else signature = await rpc.send(signed, prepared.lastValidBlockHeight);
  results.push({
    name,
    signature,
    result:
      expected === undefined
        ? "confirmed success"
        : `confirmed rejection Custom(${expected}); state and balances unchanged`,
  });
  await persist();
  console.log(`PASS ${name}: ${signature}`);
  await new Promise((resolve) => setTimeout(resolve, 700));
}
const prefund = reserve + 10_000_000n;
await run("initialize test wallets", [
  ...[primary, backup, donor].map((k) =>
    transferInstruction(payer.address, k.address, 1_000_000n),
  ),
  transferInstruction(payer.address, recipient.address, recipientReserve),
]);
await run(
  "atomic prefund and create with optional backup",
  [
    transferInstruction(payer.address, vault, prefund),
    createInstruction(
      vault,
      recipient.address,
      primary.address,
      baseId,
      backup.address,
    ),
  ],
  [primary, backup],
);
const initialState = await rpc.vault(vault);
assert.equal(initialState.primary, primary.address);
assert.equal(initialState.backup, backup.address);
assert.equal(initialState.recipient, recipient.address);
await run(
  "second vault with same recipient and no backup",
  [
    transferInstruction(payer.address, solo, prefund),
    createInstruction(solo, recipient.address, primary.address, baseId + 1n),
  ],
  [primary],
);
assert.equal((await rpc.vault(solo)).backup, undefined);
const soloInitialState = await rpc.vault(solo);
await run(
  "third party deposit",
  [transferInstruction(donor.address, vault, 100_000n)],
  [donor],
);
async function withdraw(
  name: string,
  target: typeof vault,
  authority: KeyPairSigner,
  amount: bigint,
  version: 0 | 1 = 0,
) {
  const before = await rpc.accounts([target, recipient.address]);
  await run(
    name,
    [withdrawInstruction(target, recipient.address, authority.address, amount)],
    [authority],
    undefined,
    version,
  );
  const after = await rpc.accounts([target, recipient.address]);
  assert.equal(
    safeLamports(before[0]!.lamports) - safeLamports(after[0]!.lamports),
    amount,
  );
  assert.equal(
    safeLamports(after[1]!.lamports) - safeLamports(before[1]!.lamports),
    amount,
  );
  assert.equal(
    safeLamports(before[0]!.lamports) + safeLamports(before[1]!.lamports),
    safeLamports(after[0]!.lamports) + safeLamports(after[1]!.lamports),
  );
  assert.deepEqual(after[0]!.data, before[0]!.data);
  assert(safeLamports(after[0]!.lamports) >= reserve);
}
await withdraw("primary exact withdrawal", vault, primary, 200_000n);
await withdraw(
  "backup exact withdrawal (v1 transaction)",
  vault,
  backup,
  300_000n,
  1,
);
await run(
  "wrong signer",
  [withdrawInstruction(vault, recipient.address, donor.address, 1n)],
  [donor],
  12,
);
await run(
  "disabled backup rejected",
  [withdrawInstruction(solo, recipient.address, backup.address, 1n)],
  [backup],
  12,
);
await run(
  "wrong recipient",
  [withdrawInstruction(vault, donor.address, primary.address, 1n)],
  [primary],
  7,
);
await run(
  "zero withdrawal",
  [withdrawInstruction(vault, recipient.address, primary.address, 0n)],
  [primary],
  13,
);
await run(
  "below reserve",
  [
    withdrawInstruction(
      vault,
      recipient.address,
      primary.address,
      (await rpc.vault(vault)).balance - reserve + 1n,
    ),
  ],
  [primary],
  15,
);
await run(
  "underflow rejected",
  [
    withdrawInstruction(
      vault,
      recipient.address,
      primary.address,
      (1n << 64n) - 1n,
    ),
  ],
  [primary],
  14,
);
await run(
  "reinitialization rejected",
  [
    createInstruction(
      vault,
      recipient.address,
      primary.address,
      baseId,
      backup.address,
    ),
  ],
  [primary, backup],
  8,
);
const missing = withdrawInstruction(
  vault,
  recipient.address,
  primary.address,
  1n,
);
await run(
  "missing authority signature",
  [
    {
      ...missing,
      accounts: missing.accounts!.map((a, i) =>
        i === 2 ? { ...a, role: AccountRole.READONLY } : a,
      ),
    },
  ],
  [],
  5,
);
await run(
  "self transfer rejected",
  [withdrawInstruction(vault, vault, primary.address, 1n)],
  [primary],
  3,
);
await run(
  "trailing instruction data rejected",
  [{ ...missing, data: new Uint8Array([...missing.data!, 0]) }],
  [primary],
  1,
);
const [unused] = await deriveVault(recipient.address, baseId + 2n);
const beforeUnused = await rpc.account(unused);
await run(
  "failed creation rolls back atomic prefund",
  [
    transferInstruction(payer.address, unused, prefund),
    createInstruction(unused, recipient.address, primary.address, baseId + 3n),
  ],
  [primary],
  11,
);
assert.deepEqual(await rpc.account(unused), beforeUnused);
await withdraw(
  "backup sweeps spendable balance leaving exact reserve",
  vault,
  backup,
  (await rpc.vault(vault)).balance - reserve,
);
await withdraw(
  "primary sweeps no-backup vault leaving exact reserve",
  solo,
  primary,
  (await rpc.vault(solo)).balance - reserve,
);
assert.equal((await rpc.vault(vault)).balance, reserve);
assert.equal((await rpc.vault(solo)).balance, reserve);
assert.deepEqual((await rpc.vault(vault)).bytes, initialState.bytes);
assert.deepEqual((await rpc.vault(solo)).bytes, soloInitialState.bytes);
await run(
  "recipient can spend received SOL",
  [transferInstruction(recipient.address, payer.address, 100_000n)],
  [recipient],
);
// Reclaim test funds; immutable vault rent stays locked by design. Payer covers all fees.
const balances = await rpc.accounts([
  primary.address,
  backup.address,
  donor.address,
  recipient.address,
]);
await run(
  "reclaim temporary test-wallet funds",
  [primary, backup, donor, recipient].flatMap((key, index) => {
    const balance = safeLamports(balances[index]?.lamports ?? 0);
    return balance
      ? [transferInstruction(key.address, payer.address, balance)]
      : [];
  }),
  [primary, backup, donor, recipient],
);
await persist();
console.log(
  `Completed ${results.length} devnet lifecycle checks. Upgrade authority retained. Report: ${output}`,
);
