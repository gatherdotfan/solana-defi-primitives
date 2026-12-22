import assert from "node:assert/strict";
import { test } from "node:test";
import {
  AccountRole,
  address,
  generateKeyPairSigner,
  getAddressEncoder,
  getTransactionDecoder,
  getTransactionEncoder,
  appendTransactionMessageInstructions,
  createTransactionMessage,
  setTransactionMessageFeePayer,
  setTransactionMessageLifetimeUsingBlockhash,
  blockhash,
  compileTransaction,
  partiallySignTransaction,
} from "@solana/kit";
import {
  PROGRAM,
  SYSTEM,
  MAX_U64,
  createInstruction,
  decodeState,
  deriveVault,
  formatSol,
  parseId,
  parseSol,
  transferInstruction,
  u64,
  withdrawInstruction,
} from "../src/vault";
import { DevnetRpc, safeLamports, type Account } from "../src/rpc";
import { mergeWalletSignature } from "../src/wallet";

const primary = address("7WUn1YVXkBmsG1wBg2zpbVRCEqKfLVQXqvKRgtNA7oqq");
const recipient = address("9MeEoMizQJytAftynTfpQCg3vueBagN3PPHaVapoS6Kf");
test("SOL parsing preserves lamport precision and rejects malformed/overflow values", () => {
  assert.equal(parseSol("0.000000001"), 1n);
  assert.equal(parseSol("18446744073.709551615"), MAX_U64);
  assert.equal(formatSol(parseSol("123.000000007")), "123.000000007");
  for (const invalid of [
    "0",
    "-1",
    "1e9",
    ".5",
    "0.0000000001",
    "NaN",
    " 1",
    "1.",
    "18446744073.709551616",
  ])
    assert.throws(() => parseSol(invalid));
  assert.equal(parseId(MAX_U64.toString()), MAX_U64);
  assert.throws(() => parseId((MAX_U64 + 1n).toString()));
});
test("instructions match exact contract ABI and account privileges", async () => {
  const [vault] = await deriveVault(recipient, 7n);
  const ix = createInstruction(vault, recipient, primary, 7n);
  assert.equal(ix.programAddress, PROGRAM);
  assert.deepEqual([...ix.data!], [0, 7, 0, 0, 0, 0, 0, 0, 0, 0]);
  assert.deepEqual(
    ix.accounts!.map((a) => a.role),
    [
      AccountRole.WRITABLE,
      AccountRole.READONLY,
      AccountRole.READONLY_SIGNER,
      AccountRole.READONLY,
    ],
  );
  assert.equal(
    createInstruction(vault, recipient, primary, 7n, PROGRAM).accounts!.length,
    5,
  );
  assert.throws(() => createInstruction(vault, primary, primary, 7n));
  assert.throws(() =>
    createInstruction(vault, recipient, primary, 7n, primary),
  );
  assert.deepEqual(
    [...withdrawInstruction(vault, recipient, primary, 256n).data!],
    [1, 0, 1, 0, 0, 0, 0, 0, 0],
  );
  assert.deepEqual(
    [...transferInstruction(primary, vault, 1n).data!],
    [2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  );
});
test("canonical PDA varies with vault ID and state layout validates exact encoding", async () => {
  const [vault, bump] = await deriveVault(recipient, 7n);
  assert.notEqual((await deriveVault(recipient, 8n))[0], vault);
  const bytes = new Uint8Array(115);
  bytes.set(new TextEncoder().encode("SOLOVLT1"));
  bytes[8] = 1;
  bytes.set(getAddressEncoder().encode(recipient), 10);
  bytes.set(getAddressEncoder().encode(primary), 42);
  bytes.set(u64(7n), 106);
  bytes[114] = bump;
  assert.deepEqual(decodeState(bytes), {
    recipient,
    primary,
    backup: undefined,
    id: 7n,
    bump,
  });
  assert.throws(() => decodeState(bytes.slice(0, 114)));
  const disabled = bytes.slice();
  disabled[74] = 1;
  assert.throws(() => decodeState(disabled));
  const flag = bytes.slice();
  flag[9] = 2;
  assert.throws(() => decodeState(flag));
  const duplicate = bytes.slice();
  duplicate.set(getAddressEncoder().encode(primary), 10);
  assert.throws(() => decodeState(duplicate));
});
test("wallet signature merge preserves earlier signatures and rejects altered messages", async () => {
  const first = await generateKeyPairSigner(),
    second = await generateKeyPairSigner();
  const message = appendTransactionMessageInstructions(
    [
      createInstruction(
        (await deriveVault(recipient, 7n))[0],
        recipient,
        first.address,
        7n,
        second.address,
      ),
    ],
    setTransactionMessageLifetimeUsingBlockhash(
      { blockhash: blockhash(SYSTEM), lastValidBlockHeight: 1n },
      setTransactionMessageFeePayer(
        first.address,
        createTransactionMessage({ version: 0 }),
      ),
    ),
  );
  const tx = compileTransaction(message);
  const a = await partiallySignTransaction([first.keyPair], tx);
  const b = await partiallySignTransaction([second.keyPair], tx);
  const merged = mergeWalletSignature(
    a,
    getTransactionDecoder().decode(getTransactionEncoder().encode(b)),
    second.address,
  );
  assert.deepEqual(
    merged.signatures[first.address],
    a.signatures[first.address],
  );
  assert.deepEqual(
    merged.signatures[second.address],
    b.signatures[second.address],
  );
  const changed = new Uint8Array(b.messageBytes);
  changed[changed.length - 1] ^= 1;
  assert.throws(() =>
    mergeWalletSignature(
      a,
      { ...b, messageBytes: changed as unknown as typeof b.messageBytes },
      second.address,
    ),
  );
  assert.throws(() => mergeWalletSignature(a, tx, second.address));
});
test("RPC precision guard rejects unsafe JSON balances", () => {
  assert.equal(safeLamports(123), 123n);
  for (const invalid of [-1, 0.1, NaN, Number.MAX_SAFE_INTEGER + 1])
    assert.throws(() => safeLamports(invalid));
});
test("wrong genesis prevents transaction preparation", async () => {
  const rpc = new DevnetRpc();
  rpc.call = async <T>() => "wrong-genesis" as T;
  await assert.rejects(() => rpc.prepare(primary, []), /not Solana devnet/);
});

test("vault discovery filters wallet roles, validates state and rejects unrelated results", async () => {
  const [key, bump] = await deriveVault(recipient, 7n);
  const bytes = new Uint8Array(115);
  bytes.set(new TextEncoder().encode("SOLOVLT1"));
  bytes[8] = 1;
  bytes.set(getAddressEncoder().encode(recipient), 10);
  bytes.set(getAddressEncoder().encode(primary), 42);
  bytes.set(u64(7n), 106);
  bytes[114] = bump;
  const account: Account = {
    owner: PROGRAM,
    executable: false,
    lamports: 1000000,
    data: [Buffer.from(bytes).toString("base64"), "base64"] as [string, string],
  };
  const rpc = new DevnetRpc("unused");
  rpc.assertDevnet = async () => {};
  const offsets: number[] = [];
  rpc.call = async <T>(method: string, params: unknown[]) => {
    assert.equal(method, "getProgramAccounts");
    const options = params[1] as {
      filters: [
        { dataSize: number },
        { memcmp: { offset: number; bytes: string } },
      ];
    };
    assert.equal(params[0], PROGRAM);
    assert.equal(options.filters[0].dataSize, 115);
    offsets.push(options.filters[1].memcmp.offset);
    return [{ pubkey: key, account }] as T;
  };
  assert.equal((await rpc.myVaults(primary)).length, 1);
  assert.deepEqual(offsets, [42, 74, 10]);
  await assert.rejects(rpc.myVaults(SYSTEM), /unrelated/);
  account.owner = SYSTEM;
  await assert.rejects(rpc.myVaults(primary), /No valid/);
});
