import { address } from "@solana/kit";

export const SYSTEM = address("11111111111111111111111111111111");
export const GENESIS = "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG";
export const MAX_U64 = (1n << 64n) - 1n;
export const explorer = (value: string, kind: "address" | "tx" = "address") =>
  `https://explorer.solana.com/${kind}/${encodeURIComponent(value)}?cluster=devnet`;
export function u64(value: bigint): Uint8Array {
  if (value < 0n || value > MAX_U64)
    throw new Error("Value must fit an unsigned 64-bit integer.");
  const bytes = new Uint8Array(8);
  new DataView(bytes.buffer).setBigUint64(0, value, true);
  return bytes;
}
