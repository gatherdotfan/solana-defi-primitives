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
  address,
} from "@solana/kit";
import {
  connect,
  signWithWallets,
  transactionVersion,
  watchAccounts,
} from "../src/wallet";
import {
  SYSTEM,
  createInstruction,
  deriveVault,
  transferInstruction,
} from "../src/vault";

// Wallet Standard test doubles, not tests of installed vendor extensions.
async function mockWallet(name: string) {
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
              signedTransaction: new Uint8Array(
                getTransactionEncoder().encode(signed),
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
const recipient = address("9MeEoMizQJytAftynTfpQCg3vueBagN3PPHaVapoS6Kf");
async function creation(
  primary: Awaited<ReturnType<typeof connect>>[number],
  backup?: Awaited<ReturnType<typeof connect>>[number],
) {
  const [vault] = await deriveVault(recipient, 10n);
  return compileTransaction(
    appendTransactionMessageInstructions(
      [
        transferInstruction(primary.address, vault, 1_000_000n),
        createInstruction(
          vault,
          recipient,
          primary.address,
          10n,
          backup?.address,
        ),
      ],
      setTransactionMessageLifetimeUsingBlockhash(
        { blockhash: blockhash(SYSTEM), lastValidBlockHeight: 1n },
        setTransactionMessageFeePayer(
          primary.address,
          createTransactionMessage({ version: 0 }),
        ),
      ),
    ),
  );
}
for (const name of ["Phantom", "Solflare", "Backpack"]) {
  test(`${name} Wallet Standard flow connects and signs atomic vault creation`, async () => {
    const mock = await mockWallet(name);
    const connections = await connect(mock.wallet);
    assert.equal(connections.length, 1);
    assert.equal(transactionVersion(connections), 0);
    const original = await creation(connections[0]);
    const signed = await signWithWallets(original, connections);
    assertIsFullySignedTransaction(signed);
    assert.deepEqual(signed.messageBytes, original.messageBytes);
    assert.deepEqual(mock.calls, ["connect", "signTransaction"]);
  });
}
test("primary and backup wallets both sign the same creation transaction", async () => {
  const primary = await mockWallet("Phantom"),
    backup = await mockWallet("Backpack");
  const a = (await connect(primary.wallet))[0],
    b = (await connect(backup.wallet))[0];
  const signed = await signWithWallets(await creation(a, b), [a, b]);
  assertIsFullySignedTransaction(signed);
  assert(signed.signatures[a.address]);
  assert(signed.signatures[b.address]);
});
test("devnet approval cannot outlive an account's network change", async () => {
  const mock = await mockWallet("Phantom");
  const [connection] = await connect(mock.wallet);
  const tx = await creation(connection);
  await assert.rejects(
    signWithWallets(tx, [connection], async () => {
      Object.assign(connection.account, { chains: ["solana:mainnet"] });
    }),
    /no longer supports devnet/,
  );
  assert.deepEqual(mock.calls, ["connect"]);
});

test("wallet disconnect notifies the app and blocks stale signing", async () => {
  const mock = await mockWallet("Solflare");
  const connected = await connect(mock.wallet);
  const transaction = await creation(connected[0]);
  let notified = false;
  const stop = watchAccounts(mock.wallet, (updated) => {
    assert.equal(updated.length, 0);
    notified = true;
  });
  mock.disconnect();
  assert(notified);
  await assert.rejects(
    () => signWithWallets(transaction, connected),
    /disconnected/,
  );
  assert.deepEqual(mock.calls, ["connect"]);
  stop();
});
