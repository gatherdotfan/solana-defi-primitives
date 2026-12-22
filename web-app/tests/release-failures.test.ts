import { test } from "node:test";
import assert from "node:assert/strict";
import { withTransactionLock } from "../src/coordination";
import {
  availableWallets,
  ambiguousWalletNames,
  connect,
  registry,
  signWithWallets,
} from "../src/wallet";
import { checkWritable, savePending, readPending } from "../src/pending";
import { DevnetRpc } from "../src/rpc";
import type { Wallet } from "@wallet-standard/base";
import {
  generateKeyPairSigner,
  getTransactionDecoder,
  getTransactionEncoder,
  partiallySignTransaction,
  compileTransaction,
  createTransactionMessage,
  setTransactionMessageFeePayer,
  setTransactionMessageLifetimeUsingBlockhash,
  appendTransactionMessageInstructions,
  blockhash,
} from "@solana/kit";
import { SYSTEM, PROGRAM, transferInstruction } from "../src/vault";

// Model the Web Locks manager shared by two tabs. Real browser use is checked separately.
function lockManager() {
  let held = false;
  return {
    request: async (
      _name: string,
      _options: unknown,
      callback: (lock: unknown) => Promise<unknown>,
    ) => {
      if (held) return callback(null);
      held = true;
      try {
        return await callback({ name: "transaction" });
      } finally {
        held = false;
      }
    },
  } as Pick<LockManager, "request">;
}
test("two tabs cannot enter the signing flow concurrently; lock releases on rejection", async () => {
  const locks = lockManager();
  let release!: () => void;
  let entered = 0;
  const first = withTransactionLock(locks, async () => {
    entered++;
    await new Promise<void>((resolve) => {
      release = resolve;
    });
  });
  await assert.rejects(
    () =>
      withTransactionLock(locks, async () => {
        entered++;
      }),
    /Another tab/,
  );
  assert.equal(entered, 1);
  release();
  await first;
  await assert.rejects(
    () =>
      withTransactionLock(locks, async () => {
        throw new Error("Rejected by wallet");
      }),
    /Rejected by wallet/,
  );
  assert.equal(await withTransactionLock(locks, async () => 42), 42);
});
test("unsupported lock coordination fails closed", async () => {
  let entered = false;
  await assert.rejects(
    () =>
      withTransactionLock(undefined, async () => {
        entered = true;
      }),
    /cannot safely coordinate/,
  );
  assert.equal(entered, false);
});
test("duplicate provider names are excluded and cannot connect", async () => {
  const make = (name: string) =>
    ({
      version: "1.0.0",
      name,
      icon: "data:image/svg+xml;base64,PHN2Zy8+",
      accounts: [],
      chains: ["solana:devnet"],
      features: {
        "standard:connect": { connect: async () => ({ accounts: [] }) },
        "solana:signTransaction": {},
      },
    }) as unknown as Wallet;
  const first = make("Phantom"),
    second = make(" phantom ");
  const unregister = registry.register(first, second);
  try {
    assert(ambiguousWalletNames().has("phantom"));
    assert(!availableWallets().includes(first));
    await assert.rejects(() => connect(first), /Conflicting wallet providers/);
  } finally {
    unregister();
  }
});
test("rejected connection propagates without exposing an account", async () => {
  const wallet = {
    name: "Rejected wallet",
    features: {
      "standard:connect": {
        connect: async () => {
          throw new Error("User rejected connection PROVIDER_DETAIL");
        },
      },
    },
  } as unknown as Wallet;
  await assert.rejects(() => connect(wallet), {
    message: "Wallet rejected the connection. Try again when ready.",
  });
});
test("expired review and second-wallet signature rejection never return a complete transaction", async () => {
  const payer = await generateKeyPairSigner(),
    other = await generateKeyPairSigner();
  const tx = compileTransaction(
    appendTransactionMessageInstructions(
      [
        transferInstruction(payer.address, PROGRAM, 1n),
        transferInstruction(other.address, PROGRAM, 1n),
      ],
      setTransactionMessageLifetimeUsingBlockhash(
        { blockhash: blockhash(SYSTEM), lastValidBlockHeight: 1n },
        setTransactionMessageFeePayer(
          payer.address,
          createTransactionMessage({ version: 0 }),
        ),
      ),
    ),
  );
  let signed = 0;
  const wallet = (signer: typeof payer, reject = false) =>
    ({
      name: signer.address,
      accounts: [
        {
          address: signer.address,
          chains: ["solana:devnet"],
          features: ["solana:signTransaction"],
        },
      ],
      features: {
        "solana:signTransaction": {
          signTransaction: async (input: { transaction: Uint8Array }) => {
            signed++;
            if (reject)
              throw new Error("User rejected signature PROVIDER_DETAIL");
            const tx = await partiallySignTransaction(
              [signer.keyPair],
              getTransactionDecoder().decode(input.transaction),
            );
            return [
              {
                signedTransaction: new Uint8Array(
                  getTransactionEncoder().encode(tx),
                ),
              },
            ];
          },
        },
      },
    }) as unknown as Wallet;
  const a = wallet(payer),
    b = wallet(other, true);
  const connections = [
    { wallet: a, account: a.accounts[0], address: payer.address },
    { wallet: b, account: b.accounts[0], address: other.address },
  ];
  await assert.rejects(
    () =>
      signWithWallets(tx, connections, async () => {
        throw new Error("Review expired");
      }),
    /Review expired/,
  );
  assert.equal(signed, 0);
  await assert.rejects(() => signWithWallets(tx, connections), {
    message: "Wallet rejected the signature request. Nothing was sent.",
  });
  assert.equal(signed, 2);
});
test("RPC transport timeout remains an error; no implicit new transaction or fallback endpoint", async (t) => {
  let calls = 0;
  t.mock.method(globalThis, "fetch", async () => {
    calls++;
    throw new Error("timeout");
  });
  const rpc = new DevnetRpc();
  await assert.rejects(() => rpc.call("getLatestBlockhash"), /timeout/);
  assert.equal(calls, 1);
});

test("RPC errors, invalid JSON and provider text stay out of user messages", async (t) => {
  const hidden = "INTERNAL_PROVIDER_DETAIL";
  for (const body of [
    hidden,
    JSON.stringify({ error: { message: hidden } }),
    JSON.stringify({ jsonrpc: "2.0", id: 2, result: hidden }),
  ]) {
    const mock = t.mock.method(
      globalThis,
      "fetch",
      async () => new Response(body),
    );
    await assert.rejects(
      new DevnetRpc().call("getGenesisHash"),
      (e: Error) => /devnet/i.test(e.message) && !e.message.includes(hidden),
    );
    mock.mock.restore();
  }
});

test("incomplete or inconsistent signature history never resolves a pending transaction", async () => {
  const witness = new DevnetRpc("witness");
  const rpc = new DevnetRpc("primary", witness);
  rpc.assertNetwork = witness.assertNetwork = async () => {};
  for (const replies of [
    [{ value: [] }],
    [{ value: [null, null] }],
    [{ value: [{ confirmationStatus: "confirmed" }] }],
    [{ value: [{ confirmationStatus: "confirmed", err: false }] }],
    [{ value: [{ confirmationStatus: "finalized", slot: -1, err: null }] }],
    [{ value: [null] }, "101"],
    [
      { value: [null] },
      { absoluteSlot: 118, blockHeight: 101 },
      0,
      { context: { slot: 119 }, value: false },
      { value: [] },
    ],
  ]) {
    for (const provider of [rpc, witness]) {
      const queue = [...replies];
      provider.call = async <T>(method: string) => {
        const value = queue.shift();
        return (
          method === "getSignatureStatuses"
            ? { context: { slot: 120 }, ...Object(value) }
            : value
        ) as T;
      };
    }
    await assert.rejects(
      rpc.transactionStatus("fixture", 100, { slot: 90, hash: "1".repeat(32) }),
      /could not verify/,
    );
  }
});

test("unreadable pending records and silent storage failures block a new send", () => {
  const record = {
    signature: "1".repeat(64),
    lastValidBlockHeight: 99,
    summary: "Review deposit",
  };
  for (const raw of [
    "",
    "{",
    JSON.stringify({ ...record, lastValidBlockHeight: -1 }),
  ])
    assert.throws(
      () => readPending({ getItem: () => raw }),
      /could not be read/,
    );
  const ignored = {
    getItem: () => null,
    setItem: () => {},
    removeItem: () => {},
  };
  assert.throws(() => checkWritable(ignored), /Allow site storage/);
  assert.throws(() => savePending(ignored, record), /Allow site storage/);
});

test("public RPC rate limits are retried with a fixed maximum", async (t) => {
  let calls = 0;
  t.mock.method(globalThis, "setTimeout", ((callback: () => void) => {
    queueMicrotask(callback);
    return 0;
  }) as unknown as typeof setTimeout);
  t.mock.method(globalThis, "fetch", async () => {
    calls++;
    return new Response("", { status: 429 });
  });
  await assert.rejects(
    () => new DevnetRpc().call("getGenesisHash"),
    /HTTP 429/,
  );
  assert.equal(calls, 4);
});
