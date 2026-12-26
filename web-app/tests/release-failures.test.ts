import { test } from "node:test";
import assert from "node:assert/strict";
import { withTransactionLock } from "../src/coordination";
import {
  availableWallets,
  ambiguousWalletNames,
  connect,
  registry,
  signWithWallet,
} from "../src/wallet";
import { checkWritable, savePending, readPending } from "../src/pending";
import { DevnetRpc } from "../src/rpc";
import type { Wallet } from "@wallet-standard/base";
import {
  generateKeyPairSigner,
  compileTransaction,
  createTransactionMessage,
  setTransactionMessageFeePayer,
  setTransactionMessageLifetimeUsingBlockhash,
  appendTransactionMessageInstructions,
  blockhash,
} from "@solana/kit";
import { SYSTEM } from "../src/solana";
import { createAta } from "../src/loan-wire";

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
test("expired review and a rejected signature never return a transaction", async () => {
  const { address } = await generateKeyPairSigner();
  const tx = compileTransaction(
    appendTransactionMessageInstructions(
      [await createAta(address, address)],
      setTransactionMessageLifetimeUsingBlockhash(
        { blockhash: blockhash(SYSTEM), lastValidBlockHeight: 1n },
        setTransactionMessageFeePayer(
          address,
          createTransactionMessage({ version: 0 }),
        ),
      ),
    ),
  );
  let asked = 0;
  const account = {
    address,
    publicKey: new Uint8Array(32),
    chains: ["solana:devnet"] as const,
    features: ["solana:signTransaction"] as const,
  };
  const wallet = {
    name: "Rejecting wallet",
    accounts: [account],
    features: {
      "solana:signTransaction": {
        signTransaction: async () => {
          asked++;
          throw new Error("User rejected signature PROVIDER_DETAIL");
        },
      },
    },
  } as unknown as Wallet;
  const connection = { wallet, account, address };
  await assert.rejects(
    signWithWallet(tx, connection, async () => {
      throw new Error("Review expired");
    }),
    /Review expired/,
  );
  assert.equal(asked, 0);
  await assert.rejects(signWithWallet(tx, connection), {
    message: "Wallet rejected the signature request. Nothing was sent.",
  });
  assert.equal(asked, 1);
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
    summary: "Accept offer",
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
  // An unresolved transaction is never replaced by another one.
  const kept = JSON.stringify(record);
  assert.throws(
    () =>
      savePending(
        { getItem: () => kept, setItem: () => assert.fail("overwritten") },
        { ...record, summary: "Repay" },
      ),
    /Resolve the previous transaction/,
  );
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
