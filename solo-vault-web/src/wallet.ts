import { getWallets } from "@wallet-standard/app";
import type { Wallet, WalletAccount } from "@wallet-standard/base";
import {
  getTransactionDecoder,
  getTransactionEncoder,
  type Transaction,
  type Address,
  address,
} from "@solana/kit";

type ConnectFeature = {
  connect(input?: {
    silent?: boolean;
  }): Promise<{ accounts: readonly WalletAccount[] }>;
};
type SignFeature = {
  supportedTransactionVersions: readonly ("legacy" | 0 | 1)[];
  signTransaction(input: {
    account: WalletAccount;
    chain: "solana:devnet";
    transaction: Uint8Array;
  }): Promise<readonly { signedTransaction: Uint8Array }[]>;
};
export type Connection = {
  wallet: Wallet;
  account: WalletAccount;
  address: Address;
};
export const registry = getWallets();
const candidates = () =>
  registry
    .get()
    .filter(
      (w) =>
        w.features["standard:connect"] && w.features["solana:signTransaction"],
    );
export const ambiguousWalletNames = () => {
  const counts = new Map<string, number>();
  for (const wallet of candidates()) {
    const name = wallet.name.trim().toLowerCase();
    counts.set(name, (counts.get(name) ?? 0) + 1);
  }
  return new Set(
    [...counts].filter(([, count]) => count > 1).map(([name]) => name),
  );
};
export const availableWallets = () => {
  const ambiguous = ambiguousWalletNames();
  return candidates().filter(
    (w) => !ambiguous.has(w.name.trim().toLowerCase()),
  );
};
function assertUnambiguous(wallet: Wallet) {
  if (ambiguousWalletNames().has(wallet.name.trim().toLowerCase()))
    throw new Error(
      "Conflicting wallet providers use the same name. Disable the conflicting provider before connecting or signing.",
    );
}
export const walletChoices = [
  { name: "Phantom", website: "https://phantom.com/" },
  { name: "Solflare", website: "https://solflare.com/" },
  { name: "Backpack", website: "https://backpack.exchange/about/wallet" },
] as const;
export function devnetConnections(
  wallet: Wallet,
  accounts: readonly WalletAccount[],
): Connection[] {
  return accounts
    .filter(
      (a) =>
        a.chains.includes("solana:devnet") &&
        a.features.includes("solana:signTransaction"),
    )
    .map((account) => ({ wallet, account, address: address(account.address) }));
}
export function watchAccounts(
  wallet: Wallet,
  changed: (connections: Connection[]) => void,
): () => void {
  const events = wallet.features["standard:events"] as
    | {
        on(
          event: "change",
          listener: (properties: {
            accounts?: readonly WalletAccount[];
          }) => void,
        ): () => void;
      }
    | undefined;
  return (
    events?.on("change", (properties) => {
      if (properties.accounts)
        changed(devnetConnections(wallet, properties.accounts));
    }) ?? (() => {})
  );
}
export async function connect(
  wallet: Wallet,
  input?: { silent?: boolean },
): Promise<Connection[]> {
  assertUnambiguous(wallet);
  const { accounts } = await (
    wallet.features["standard:connect"] as ConnectFeature
  ).connect(input);
  return devnetConnections(wallet, accounts);
}
export function transactionVersion(connections: Connection[]): 0 | 1 {
  const features = connections.map(
    (c) => c.wallet.features["solana:signTransaction"] as SignFeature,
  );
  if (features.every((f) => f.supportedTransactionVersions.includes(1)))
    return 1;
  if (features.every((f) => f.supportedTransactionVersions.includes(0)))
    return 0;
  throw new Error("All selected wallets must support v0 or v1 transactions.");
}
export function mergeWalletSignature(
  original: Transaction,
  returned: Transaction,
  signer: Address,
): Transaction {
  if (
    original.messageBytes.length !== returned.messageBytes.length ||
    original.messageBytes.some((v, i) => v !== returned.messageBytes[i])
  )
    throw new Error(
      "Wallet changed the transaction message. Nothing was sent.",
    );
  if (!(signer in original.signatures))
    throw new Error("Unexpected wallet signer.");
  const signature = returned.signatures[signer];
  if (!signature || signature.every((v) => v === 0))
    throw new Error("Wallet did not sign with the requested account.");
  return {
    ...original,
    signatures: { ...original.signatures, [signer]: signature },
  };
}
export async function signWithWallets(
  transaction: Transaction,
  connections: Connection[],
  beforeEachSignature?: () => Promise<void>,
): Promise<Transaction> {
  let signed = transaction;
  for (const connection of connections) {
    assertUnambiguous(connection.wallet);
    await beforeEachSignature?.();
    if (
      !connection.wallet.accounts.some((a) => a.address === connection.address)
    )
      throw new Error(
        "Selected wallet account is disconnected. Reconnect and retry.",
      );
    const outputs = await (
      connection.wallet.features["solana:signTransaction"] as SignFeature
    ).signTransaction({
      account: connection.account,
      chain: "solana:devnet",
      transaction: new Uint8Array(getTransactionEncoder().encode(signed)),
    });
    if (outputs.length !== 1) throw new Error("Unexpected wallet response.");
    signed = mergeWalletSignature(
      signed,
      getTransactionDecoder().decode(outputs[0].signedTransaction),
      connection.address,
    );
  }
  return signed;
}
