import { formatSol, type VaultState } from "./vault";

export const decimal = (n: bigint) => formatSol(n).replace(/\.?0+$/, "");
export const sol = (n: bigint) => decimal(n) + " SOL";
export const short = (key: string) => key.slice(0, 5) + "…" + key.slice(-5);
export const available = (balance: bigint, reserve: bigint) =>
  balance > reserve ? balance - reserve : 0n;
export function roleOf(vault: VaultState, wallet: string) {
  if (wallet === vault.primary) return "Primary";
  if (wallet === vault.backup) return "Backup";
  if (wallet === vault.recipient) return "Recipient";
  return "Other";
}
export type Rows = [string, string][];
export function reviewCosts(transfer: bigint, fee?: number | null): Rows {
  if (fee == null) return [["Network fee", "Unavailable · check in wallet"]];
  if (!Number.isSafeInteger(fee) || fee < 0)
    throw new Error("Invalid fee returned by devnet.");
  const rows: Rows = [["Estimated network fee", sol(BigInt(fee))]];
  if (transfer)
    rows.push(["Estimated wallet total", sol(transfer + BigInt(fee))]);
  return rows;
}
