import {
  address,
  AccountRole,
  getAddressDecoder,
  getAddressEncoder,
  getProgramDerivedAddress,
  type Address,
  type Instruction,
} from "@solana/kit";

export const PROGRAM = address("GfwsbvZxLU4Jyyw7StcFBzTAvMh7ztPdn9VkYZE4xLgw");
export const SYSTEM = address("11111111111111111111111111111111");
export const GENESIS = "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG";
export const STATE_SIZE = 115;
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
export function parseId(value: string): bigint {
  if (!/^\d+$/.test(value))
    throw new Error("Vault ID must be a nonnegative whole number.");
  const result = BigInt(value);
  u64(result);
  return result;
}
export function parseSol(value: string): bigint {
  if (!/^\d+(?:\.\d{1,9})?$/.test(value))
    throw new Error("Enter SOL with at most 9 decimal places.");
  const [whole, fraction = ""] = value.split(".");
  const result =
    BigInt(whole) * 1_000_000_000n + BigInt(fraction.padEnd(9, "0"));
  u64(result);
  if (result === 0n) throw new Error("Amount must be greater than zero.");
  return result;
}
export function formatSol(value: bigint): string {
  return `${value / 1_000_000_000n}.${(value % 1_000_000_000n).toString().padStart(9, "0")}`;
}
export async function deriveVault(recipient: Address, id: bigint) {
  return getProgramDerivedAddress({
    programAddress: PROGRAM,
    seeds: [
      new TextEncoder().encode("solo-vault"),
      getAddressEncoder().encode(recipient),
      u64(id),
    ],
  });
}
export function distinct(keys: Address[]) {
  if (new Set(keys).size !== keys.length)
    throw new Error(
      "Vault, recipient, authorities and System Program must all be distinct.",
    );
}
export function createInstruction(
  vault: Address,
  recipient: Address,
  primary: Address,
  id: bigint,
  backup?: Address,
): Instruction {
  distinct([vault, recipient, primary, SYSTEM, ...(backup ? [backup] : [])]);
  return {
    programAddress: PROGRAM,
    accounts: [
      { address: vault, role: AccountRole.WRITABLE },
      { address: recipient, role: AccountRole.READONLY },
      { address: primary, role: AccountRole.READONLY_SIGNER },
      { address: SYSTEM, role: AccountRole.READONLY },
      ...(backup
        ? [{ address: backup, role: AccountRole.READONLY_SIGNER }]
        : []),
    ],
    data: new Uint8Array([0, ...u64(id), backup ? 1 : 0]),
  };
}
export function withdrawInstruction(
  vault: Address,
  recipient: Address,
  signer: Address,
  amount: bigint,
): Instruction {
  return {
    programAddress: PROGRAM,
    accounts: [
      { address: vault, role: AccountRole.WRITABLE },
      { address: recipient, role: AccountRole.WRITABLE },
      { address: signer, role: AccountRole.READONLY_SIGNER },
    ],
    data: new Uint8Array([1, ...u64(amount)]),
  };
}
export function transferInstruction(
  from: Address,
  to: Address,
  amount: bigint,
): Instruction {
  return {
    programAddress: SYSTEM,
    accounts: [
      { address: from, role: AccountRole.WRITABLE_SIGNER },
      { address: to, role: AccountRole.WRITABLE },
    ],
    data: new Uint8Array([2, 0, 0, 0, ...u64(amount)]),
  };
}
export type VaultState = {
  recipient: Address;
  primary: Address;
  backup?: Address;
  id: bigint;
  bump: number;
};
export function decodeState(data: Uint8Array): VaultState {
  if (
    data.length !== STATE_SIZE ||
    new TextDecoder().decode(data.slice(0, 8)) !== "SOLOVLT1" ||
    data[8] !== 1 ||
    data[9] > 1
  )
    throw new Error("Invalid Solo Vault state.");
  const decode = (offset: number) =>
    getAddressDecoder().decode(data.slice(offset, offset + 32));
  const backup = data[9] === 1 ? decode(74) : undefined;
  if (!backup && data.slice(74, 106).some(Boolean))
    throw new Error("Invalid disabled backup encoding.");
  const state = {
    recipient: decode(10),
    primary: decode(42),
    backup,
    id: new DataView(
      data.buffer,
      data.byteOffset,
      data.byteLength,
    ).getBigUint64(106, true),
    bump: data[114],
  };
  distinct([
    state.recipient,
    state.primary,
    SYSTEM,
    ...(backup ? [backup] : []),
  ]);
  return state;
}
