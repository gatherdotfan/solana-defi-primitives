import { money, SOL_COIN } from "./loan-wire";

export const sol = (n: bigint) => money(n, SOL_COIN);
export const short = (key: string) => key.slice(0, 5) + "…" + key.slice(-5);
export type Rows = [string, string][];
export function reviewCosts(transfer: bigint, fee?: number | null): Rows {
  if (fee == null) return [["Network fee", "Unavailable · check in wallet"]];
  if (!Number.isSafeInteger(fee) || fee < 0)
    throw new Error("Invalid fee returned by devnet.");
  const rows: Rows = [["Estimated network fee", sol(BigInt(fee))]];
  if (transfer) rows.push(["Estimated SOL debit", sol(transfer + BigInt(fee))]);
  return rows;
}
