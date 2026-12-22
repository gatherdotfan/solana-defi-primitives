import type { Address } from "@solana/kit";
import { deriveVault } from "./vault";

export function randomVaultId(): bigint {
  const bytes = crypto.getRandomValues(new Uint8Array(8));
  return new DataView(bytes.buffer).getBigUint64(0, true);
}

/** Avoid existing accounts, including prefunded addresses. RPC errors fail closed.
 * This is a preflight check, not a reservation; creation still runs atomically.
 */
export async function unusedVaultId(
  recipient: Address,
  account: (key: Address) => Promise<unknown | null>,
  generate = randomVaultId,
) {
  for (let attempt = 0; attempt < 8; attempt++) {
    const id = generate();
    const [vault] = await deriveVault(recipient, id);
    if ((await account(vault)) === null) return { id, vault };
  }
  throw new Error("Could not find an unused vault address. Please retry.");
}
