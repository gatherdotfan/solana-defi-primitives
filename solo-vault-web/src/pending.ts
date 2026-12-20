import { signature as validateSignature } from "@solana/kit";
import { PROGRAM } from "./vault";

export const PENDING_KEY = `solo-vault:devnet:${PROGRAM}:pending`;
export type PendingTransaction = {
  signature: string;
  lastValidBlockHeight: number;
  summary: string;
};
export function readPending(
  storage: Pick<Storage, "getItem">,
): PendingTransaction | undefined {
  const raw = storage.getItem(PENDING_KEY);
  if (!raw) return;
  try {
    const data = JSON.parse(raw);
    validateSignature(data.signature);
    if (
      !Number.isSafeInteger(data.lastValidBlockHeight) ||
      data.lastValidBlockHeight < 0 ||
      typeof data.summary !== "string"
    )
      throw new Error();
    return data;
  } catch {
    throw new Error(
      "Saved transaction record is invalid. Resolve it before submitting another transaction.",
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
  storage.setItem(PENDING_KEY, JSON.stringify(record));
}
export function clearPending(
  storage: Pick<Storage, "getItem" | "removeItem">,
  expectedSignature: string,
) {
  if (readPending(storage)?.signature === expectedSignature)
    storage.removeItem(PENDING_KEY);
}
