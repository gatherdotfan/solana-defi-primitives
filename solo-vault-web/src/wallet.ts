import { getWallets } from "@wallet-standard/app";
import type { Wallet, WalletAccount } from "@wallet-standard/base";
import {
  getPublicKeyFromAddress,
  verifySignature,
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
  if (wallet.chains && !wallet.chains.includes("solana:devnet")) return [];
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
            chains?: readonly string[];
          }) => void,
        ): () => void;
      }
    | undefined;
  return (
    events?.on("change", (properties) => {
      if (properties.chains && !properties.chains.includes("solana:devnet"))
        changed([]);
      else if (properties.accounts || properties.chains)
        changed(
          devnetConnections(wallet, properties.accounts ?? wallet.accounts),
        );
    }) ?? (() => {})
  );
}
export async function connect(
  wallet: Wallet,
  input?: { silent?: boolean },
): Promise<Connection[]> {
  assertUnambiguous(wallet);
  try {
    const { accounts } = await (
      wallet.features["standard:connect"] as ConnectFeature
    ).connect(input);
    return devnetConnections(wallet, accounts);
  } catch (error) {
    throw walletError(error, "connection");
  }
}
// Provider messages can contain wallet internals, URLs or transaction bytes.
function walletError(error: unknown, step: "connection" | "signature") {
  const rejected =
    (error as { code?: unknown } | null)?.code === 4001 ||
    (error instanceof Error && /reject|denied|cancel/i.test(error.message));
  return new Error(
    rejected
      ? step === "connection"
        ? "Wallet rejected the connection. Try again when ready."
        : "Wallet rejected the signature request. Nothing was sent."
      : step === "connection"
        ? "Could not connect. Unlock the wallet and check its devnet account."
        : "The wallet could not sign. Nothing was sent. Check the selected account and review again.",
  );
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
export function assertSigner(connection: Connection) {
  const { wallet, address } = connection;
  assertUnambiguous(wallet);
  const account = wallet.accounts.find((a) => a.address === address);
  if (
    !account?.chains.includes("solana:devnet") ||
    !account.features.includes("solana:signTransaction") ||
    !wallet.features["solana:signTransaction"]
  )
    throw new Error(
      "Selected account is disconnected or no longer supports devnet. Reconnect and review again.",
    );
  return account;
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
  if (!Object.hasOwn(original.signatures, signer))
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
  const encoder = getTransactionEncoder();
  for (const connection of connections) {
    await beforeEachSignature?.();
    const account = assertSigner(connection);
    const wire = new Uint8Array(encoder.encode(signed));
    let response: Uint8Array;
    let returned: Transaction;
    try {
      const outputs = await (
        connection.wallet.features["solana:signTransaction"] as SignFeature
      ).signTransaction({
        account,
        chain: "solana:devnet",
        transaction: wire,
      });
      if (outputs.length !== 1) throw new Error();
      // Detach from provider-owned memory before checking or awaiting anything.
      response = new Uint8Array(outputs[0].signedTransaction);
      returned = getTransactionDecoder().decode(response);
    } catch (error) {
      throw walletError(error, "signature");
    }
    signed = mergeWalletSignature(signed, returned, connection.address);
    // Re-encode our original transaction with only the requested signature
    // inserted. This also covers signer ordering and prior approvals.
    const expected = encoder.encode(signed);
    if (
      expected.length !== response.length ||
      expected.some((b, i) => b !== response[i])
    )
      throw new Error(
        "Wallet changed another signature or transaction data. Nothing was sent.",
      );
    const verified = await getPublicKeyFromAddress(connection.address)
      .then((key) =>
        verifySignature(
          key,
          signed.signatures[connection.address]!,
          signed.messageBytes,
        ),
      )
      .catch(() => false);
    if (!verified)
      throw new Error(
        "Could not verify the wallet signature for the reviewed transaction. Nothing was sent.",
      );
    assertSigner(connection);
  }
  return signed;
}
