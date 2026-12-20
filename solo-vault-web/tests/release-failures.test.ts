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
          throw new Error("User rejected connection");
        },
      },
    },
  } as unknown as Wallet;
  await assert.rejects(() => connect(wallet), /User rejected connection/);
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
      accounts: [{ address: signer.address }],
      features: {
        "solana:signTransaction": {
          signTransaction: async (input: { transaction: Uint8Array }) => {
            signed++;
            if (reject) throw new Error("User rejected signature");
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
  await assert.rejects(
    () => signWithWallets(tx, connections),
    /User rejected signature/,
  );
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
