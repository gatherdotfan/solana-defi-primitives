import type { VerifiedLifetime } from "./rpc";
import { blockhash, signature as validateSignature } from "@solana/kit";
import { PROGRAM } from "./vault";

export const PENDING_KEY = `solo-vault:devnet:${PROGRAM}:pending`;
export type PendingTransaction = {
  signature: string;
  lastValidBlockHeight: number;
  lifetime?: VerifiedLifetime;
  summary: string;
};
export function storageError() {
  return new Error(
    "Transaction recovery needs browser storage. Allow site storage and check your wallet activity before trying again.",
  );
}

// Under the cross-tab lock, check access before asking for a signature.
// A second, verified write still has to succeed before broadcast.
export function checkWritable(
  storage: Pick<Storage, "getItem" | "setItem" | "removeItem">,
) {
  const key = PENDING_KEY + ":check";
  try {
    storage.setItem(key, "1");
    if (storage.getItem(key) !== "1") throw storageError();
    storage.removeItem(key);
  } catch {
    throw storageError();
  }
}

export function readPending(
  storage: Pick<Storage, "getItem">,
): PendingTransaction | undefined {
  let raw;
  try {
    raw = storage.getItem(PENDING_KEY);
  } catch {
    throw storageError();
  }
  if (raw === null) return;
  try {
    if (raw.length > 65536) throw new Error();
    const data = JSON.parse(raw);
    validateSignature(data.signature);
    if (data.lifetime !== undefined) blockhash(data.lifetime.hash);
    if (
      !Number.isSafeInteger(data.lastValidBlockHeight) ||
      data.lastValidBlockHeight < 0 ||
      (data.lifetime !== undefined &&
        (!Number.isSafeInteger(data.lifetime.slot) ||
          data.lifetime.slot < 0)) ||
      typeof data.summary !== "string"
    )
      throw new Error();
    return data;
  } catch {
    throw new Error(
      "The saved transaction could not be read. Check your wallet activity and contact support before trying again.",
    );
  }
}
export function savePending(
  storage: Pick<Storage, "getItem" | "setItem">,
  record: PendingTransaction,
) {
  if (readPending(storage))
    throw new Error(
      "Resolve the previous transaction before submitting another.",
    );
  const raw = JSON.stringify(record);
  try {
    storage.setItem(PENDING_KEY, raw);
    if (storage.getItem(PENDING_KEY) !== raw) throw storageError();
  } catch {
    throw storageError();
  }
}
export function clearPending(
  storage: Pick<Storage, "getItem" | "removeItem">,
  expectedSignature: string,
) {
  if (readPending(storage)?.signature !== expectedSignature) return;
  try {
    storage.removeItem(PENDING_KEY);
    if (storage.getItem(PENDING_KEY) !== null) throw storageError();
  } catch {
    throw storageError();
  }
}
