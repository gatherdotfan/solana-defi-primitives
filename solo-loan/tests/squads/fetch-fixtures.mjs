import { Connection, PublicKey } from "@solana/web3.js";
import * as sq from "@sqds/multisig";
import { readFileSync, writeFileSync, mkdirSync } from "node:fs";
import { createHash } from "node:crypto";
import assert from "node:assert/strict";
const rpc = new Connection("https://api.devnet.solana.com", "finalized");
const sha = (b) => createHash("sha256").update(b).digest("hex");
const program = sq.PROGRAM_ID;
const info = await rpc.getAccountInfoAndContext(program);
assert(info.value.executable);
assert.equal(
  info.value.owner.toBase58(),
  "BPFLoaderUpgradeab1e11111111111111111111111",
);
assert.equal(info.value.data.readUInt32LE(0), 2);
const address = new PublicKey(info.value.data.subarray(4, 36));
const data = await rpc.getAccountInfo(address);
assert(data.owner.equals(info.value.owner));
assert.equal(data.data.readUInt32LE(0), 3);
const elf = data.data.subarray(45);
const config = sq.getProgramConfigPda({})[0];
const account = await rpc.getAccountInfo(config);
assert(account.owner.equals(program));
const mint = new PublicKey("4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU");
const usdc = await rpc.getAccountInfo(mint);
assert.equal(
  usdc.owner.toBase58(),
  "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA",
);
assert.equal(usdc.data.length, 82);
assert.equal(usdc.data[44], 6);
assert.equal(usdc.data[45], 1);
const genesis = await rpc.getGenesisHash();
assert.equal(genesis, "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG");
const record = {
  cluster: "devnet",
  genesis,
  program: program.toBase58(),
  programdata: address.toBase58(),
  deploymentSlot: data.data.readBigUInt64LE(4).toString(),
  elfSha256: sha(elf),
  config: config.toBase58(),
  configSha256: sha(account.data),
  mint: mint.toBase58(),
  mintDecimals: 6,
  source: "https://api.devnet.solana.com",
  sdk: "@sqds/multisig@2.1.4",
};
const pin = "../../fixtures/squads-devnet.json";
const expected = JSON.parse(readFileSync(pin));
for (const key of [
  "genesis",
  "program",
  "programdata",
  "deploymentSlot",
  "elfSha256",
  "config",
  "configSha256",
  "mint",
  "mintDecimals",
  "sdk",
])
  assert.equal(
    record[key],
    expected[key],
    `Squads fixture changed: ${key}; review required`,
  );
mkdirSync("../../artifacts/squads", { recursive: true });
writeFileSync("../../artifacts/squads/squads-v4.so", elf);
writeFileSync(
  "../../artifacts/squads/config.json",
  JSON.stringify({
    pubkey: config.toBase58(),
    account: {
      ...account,
      rentEpoch: 0,
      owner: account.owner.toBase58(),
      data: [account.data.toString("base64"), "base64"],
    },
  }),
);
console.log(JSON.stringify(record, null, 2));
