import assert from "node:assert/strict";
import { test } from "node:test";
import type { Wallet, WalletAccount } from "@wallet-standard/base";
import {
  generateKeyPairSigner,
  getAddressEncoder,
  getTransactionDecoder,
  getTransactionEncoder,
  partiallySignTransaction,
  assertIsFullySignedTransaction,
  appendTransactionMessageInstructions,
  createTransactionMessage,
  setTransactionMessageFeePayer,
  setTransactionMessageLifetimeUsingBlockhash,
  blockhash,
  compileTransaction,
  type Address,
} from "@solana/kit";
import {
  connect,
  signWithWallet,
  transactionVersion,
  watchAccounts,
} from "../src/wallet";
import { SYSTEM } from "../src/solana";
import { createAta, createOffer, loanPda, type Target } from "../src/loan-wire";

// Wallet Standard test doubles, not tests of installed vendor extensions.
async function mockWallet(name: string, change = (wire: Uint8Array) => wire) {
  const signer = await generateKeyPairSigner();
  const account: WalletAccount = {
    address: signer.address,
    publicKey: new Uint8Array(getAddressEncoder().encode(signer.address)),
    chains: ["solana:devnet"],
    features: ["solana:signTransaction"],
  };
  let accounts: readonly WalletAccount[] = [account];
  let listener:
    | ((properties: { accounts?: readonly WalletAccount[] }) => void)
    | undefined;
  const calls: string[] = [];
  const wallet: Wallet = {
    name,
    version: "1.0.0",
    icon: "data:image/svg+xml;base64,PHN2Zy8+",
    chains: ["solana:devnet"],
    get accounts() {
      return accounts;
    },
    features: {
      "standard:connect": {
        version: "1.0.0",
        async connect() {
          calls.push("connect");
          return { accounts };
        },
      },
      "standard:events": {
        version: "1.0.0",
        on(_event: string, callback: typeof listener) {
          listener = callback;
          return () => {
            listener = undefined;
          };
        },
      },
      "solana:signTransaction": {
        version: "1.0.0",
        supportedTransactionVersions: [0],
        async signTransaction(input: {
          account: WalletAccount;
          chain: string;
          transaction: Uint8Array;
        }) {
          assert.equal(input.account, account);
          assert.equal(input.chain, "solana:devnet");
          calls.push("signTransaction");
          const signed = await partiallySignTransaction(
            [signer.keyPair],
            getTransactionDecoder().decode(input.transaction),
          );
          return [
            {
              signedTransaction: change(
                new Uint8Array(getTransactionEncoder().encode(signed)),
              ),
            },
          ];
        },
      },
    },
  };
  return {
    wallet,
    calls,
    disconnect() {
      accounts = [];
      listener?.({ accounts });
    },
  };
}
// A real offer to borrow: the maker opens the USDC account of the loan and locks its side.
async function offer(maker: Address, payer = maker) {
  const target: Target = {
    address: (await loanPda(maker, 10n))[0],
    id: 10n,
    maker,
    terms: {
      side: "borrower",
      coin: 1,
      principal: 1_000_000n,
      collateral: 10_000_000n,
      repayment: 1_010_000n,
      duration: 86400n,
    },
  };
  return compileTransaction(
    appendTransactionMessageInstructions(
      [await createAta(maker, target.address), await createOffer(target)],
      setTransactionMessageLifetimeUsingBlockhash(
        { blockhash: blockhash(SYSTEM), lastValidBlockHeight: 1n },
        setTransactionMessageFeePayer(
          payer,
          createTransactionMessage({ version: 0 }),
        ),
      ),
    ),
  );
}
for (const name of ["Phantom", "Solflare", "Backpack"]) {
  test(`${name} Wallet Standard flow connects and signs a loan offer`, async () => {
    const mock = await mockWallet(name);
    const connections = await connect(mock.wallet);
    assert.equal(connections.length, 1);
    assert.equal(transactionVersion(connections[0]), 0);
    const original = await offer(connections[0].address);
    const signed = await signWithWallet(original, connections[0]);
    assertIsFullySignedTransaction(signed);
    assert.deepEqual(signed.messageBytes, original.messageBytes);
    assert.deepEqual(mock.calls, ["connect", "signTransaction"]);
  });
}
test("a wallet cannot change the message or anything else next to its signature", async () => {
  const { address: payer } = await generateKeyPairSigner();
  // The first byte counts the signatures, then come the one of the payer and the own one.
  for (const [at, error] of [
    [1, /changed another signature/],
    [65, /Could not verify the wallet signature/],
    [200, /changed the transaction message/],
  ] as const) {
    const mock = await mockWallet("Phantom", (wire) => {
      wire[at] ^= 1;
      return wire;
    });
    const [connection] = await connect(mock.wallet);
    const tx = await offer(connection.address, payer);
    await assert.rejects(signWithWallet(tx, connection), error);
    assert.deepEqual(mock.calls, ["connect", "signTransaction"]);
  }
});
test("devnet approval cannot outlive an account's network change", async () => {
  const mock = await mockWallet("Phantom");
  const [connection] = await connect(mock.wallet);
  const tx = await offer(connection.address);
  await assert.rejects(
    signWithWallet(tx, connection, async () => {
      Object.assign(connection.account, { chains: ["solana:mainnet"] });
    }),
    /no longer supports devnet/,
  );
  assert.deepEqual(mock.calls, ["connect"]);
});

test("a signature is not used when the wallet disconnects while signing", async () => {
  const mock = await mockWallet("Phantom", (wire) => {
    mock.disconnect();
    return wire;
  });
  const [connection] = await connect(mock.wallet);
  const tx = await offer(connection.address);
  await assert.rejects(signWithWallet(tx, connection), /disconnected/);
  assert.deepEqual(mock.calls, ["connect", "signTransaction"]);
});

test("wallet disconnect notifies the app and blocks stale signing", async () => {
  const mock = await mockWallet("Solflare");
  const [connected] = await connect(mock.wallet);
  const transaction = await offer(connected.address);
  let notified = false;
  const stop = watchAccounts(mock.wallet, (updated) => {
    assert.equal(updated.length, 0);
    notified = true;
  });
  mock.disconnect();
  assert(notified);
  await assert.rejects(
    () => signWithWallet(transaction, connected),
    /disconnected/,
  );
  assert.deepEqual(mock.calls, ["connect"]);
  stop();
});
