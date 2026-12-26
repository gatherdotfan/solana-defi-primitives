import assert from "node:assert/strict";
import { test } from "node:test";
import {
  address,
  generateKeyPairSigner,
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
import { MAX_U64, SYSTEM, u64 } from "../src/solana";
import { LOAN, cancelOffer, loanPda, type Target } from "../src/loan-wire";
import { DevnetRpc, safeLamports } from "../src/rpc";
import { mergeWalletSignature } from "../src/wallet";

const wallet = address("7WUn1YVXkBmsG1wBg2zpbVRCEqKfLVQXqvKRgtNA7oqq");
test("u64 writes little-endian bytes and rejects values outside its range", () => {
  assert.deepEqual([...u64(256n)], [0, 1, 0, 0, 0, 0, 0, 0]);
  assert.deepEqual([...u64(MAX_U64)], Array(8).fill(255));
  for (const invalid of [-1n, MAX_U64 + 1n]) assert.throws(() => u64(invalid));
});
test("wallet signature merge preserves earlier signatures and rejects altered messages", async () => {
  const first = await generateKeyPairSigner(),
    second = await generateKeyPairSigner();
  const loan = {
    maker: second.address,
    address: (await loanPda(second.address, 7n))[0],
  } as Target;
  const message = appendTransactionMessageInstructions(
    [cancelOffer(loan)],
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
  await assert.rejects(
    () => rpc.prepare(wallet, [], 0, LOAN),
    /not Solana devnet/,
  );
});
