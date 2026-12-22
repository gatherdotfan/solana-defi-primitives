import {
  address,
  getAddressEncoder,
  getBase58Decoder,
  type Address,
} from "@solana/kit";
import { LOAN, loanPda, termBytes } from "../../src/loan-wire";
import { PROGRAM, SYSTEM, deriveVault, GENESIS } from "../../src/vault";
import { DevnetRpc, type Account } from "../../src/rpc";
import { clock, type Call, type Evidence } from "./evidence";
export const borrower = address("3n8sBwM63yBwUeoq1yTgiCg1ihsLtpmMeDryZW3E1bmq"),
  lender = address("83mWTManrJ9VY7uk53oSgVcCYudSY3keFcjA8iyK1JeU"),
  recipient = address("7WUn1YVXkBmsG1wBg2zpbVRCEqKfLVQXqvKRgtNA7oqq");
const key = (a: Address) => getAddressEncoder().encode(a);
export function raw(owner: string, data: Buffer): Account {
  return {
    owner,
    data: [data.toString("base64"), "base64"],
    executable: false,
    lamports: 625825,
  };
}
export const encode = (data: Uint8Array) => getBase58Decoder().decode(data);
export const sig = (n: number) => encode(Buffer.alloc(64, n));
export async function offer(id: bigint, phase = 0, allowed: Address = SYSTEM) {
  const [pubkey, bump] = await loanPda(borrower, id);
  const bytes = Buffer.alloc(phase < 2 ? 224 : 144);
  bytes.write(phase < 2 ? "SOLOLOAN" : "SOLOEND1");
  bytes[8] = bump;
  bytes[9] = phase;
  bytes[10] = Number(id % 2n);
  bytes[11] = 1;
  bytes.set(key(borrower), 16);
  if ([1, 4, 5].includes(phase)) bytes.set(key(lender), 48);
  bytes.writeBigUInt64LE(id, 80);
  bytes.set(key(borrower), phase < 2 ? 192 : 96);
  const terms = {
    id,
    principalAsset: id % 2n ? (1 as const) : (0 as const),
    collateralAsset: 1 as const,
    principal: 101n,
    collateral: 200n,
    repayment: 99n,
    deadline: 300n,
    duration: 60n,
    allowed,
  };
  if (phase < 2) {
    [101n, 200n, 99n, 300n, 60n, phase ? 240n : 0n, phase ? 300n : 0n].forEach(
      (n, i) => bytes.writeBigUInt64LE(n, 88 + i * 8),
    );
    bytes.set(key(allowed), 160);
  } else {
    bytes.writeBigUInt64LE(299n, 88);
    bytes.writeBigUInt64LE(12n, 128);
  }
  const tx = (n: number, op = 0, slot = 75): Evidence => ({
    slot,
    blockTime: 230,
    transaction: {
      signatures: [sig(n)],
      message: {
        accountKeys: [LOAN, pubkey, borrower, SYSTEM],
        instructions: [
          {
            programIdIndex: 0,
            accounts: [1, 2, 2, 3],
            data: encode(
              op
                ? Uint8Array.of(op)
                : Uint8Array.of(0, ...termBytes(terms), 0, 0),
            ),
          },
        ],
      },
    },
    meta: { err: null },
  });
  return { pubkey, account: raw(LOAN, bytes), tx };
}
export async function makeVault(id = 1n) {
  const [pubkey, bump] = await deriveVault(recipient, id);
  const bytes = Buffer.alloc(115);
  bytes.write("SOLOVLT1");
  bytes[8] = 1;
  bytes[9] = 1;
  bytes[114] = bump;
  bytes.writeBigUInt64LE(id, 106);
  bytes.set(key(borrower), 42);
  bytes.set(key(lender), 74);
  bytes.set(key(recipient), 10);
  return { pubkey, account: raw(PROGRAM, bytes) };
}
export class Bank extends DevnetRpc {
  slot = 100;
  time = 250n;
  genesis = GENESIS;
  fail = false;
  calls: string[] = [];
  entries = new Map<string, Account>();
  transactions = new Map<string, Evidence>();
  history = new Map<string, string[]>();
  add({ pubkey, account }: { pubkey: string; account: Account }) {
    this.entries.set(pubkey, account);
  }
  override call: Call = async <T>(method: string, params: unknown[] = []) => {
    this.calls.push(method);
    if (this.fail) throw new Error("offline");
    const [k, opts] = params as [
      string,
      {
        before?: string;
        limit: number;
        withContext?: boolean;
        filters: {
          memcmp?: { offset: number; bytes: string };
          dataSize?: number;
        }[];
      },
    ];
    const snapshot = (value: unknown) => ({
      context: { slot: this.slot },
      value,
    });
    const get = (id: string) => {
      if (id === LOAN || id === PROGRAM) return { executable: true };
      if (id === clock) {
        const data = Buffer.alloc(40);
        data.writeBigInt64LE(this.time, 32);
        return raw("Sysvar1111111111111111111111111111111111111", data);
      }
      return this.entries.get(id) ?? null;
    };
    let value: unknown;
    switch (method) {
      case "getGenesisHash":
        value = this.genesis;
        break;
      case "getAccountInfo":
        value = snapshot(get(k));
        break;
      case "getMinimumBalanceForRentExemption":
        value = 625725;
        break;
      case "getMultipleAccounts":
        value = snapshot((params[0] as string[]).map(get));
        break;
      case "getProgramAccounts": {
        const items = [...this.entries]
          .filter(
            ([, a]) =>
              a.owner === k &&
              opts.filters.every((f) => {
                const d = Buffer.from(a.data[0], "base64");
                return f.memcmp
                  ? encode(
                      d.subarray(
                        f.memcmp.offset,
                        f.memcmp.offset + (f.memcmp.offset === 9 ? 1 : 32),
                      ),
                    ) === f.memcmp.bytes
                  : d.length === f.dataSize;
              }),
          )
          .map(([pubkey, account]) => ({ pubkey, account }));
        value = opts.withContext ? snapshot(items) : items;
        break;
      }
      case "getTransaction":
        value = this.transactions.get(k) ?? null;
        break;
      case "getSignaturesForAddress": {
        const all = this.history.get(k) ?? [],
          start = opts.before ? all.indexOf(opts.before) + 1 : 0;
        value = all
          .slice(start, start + opts.limit)
          .map((signature) => ({ signature, slot: 75, err: null }));
        break;
      }
      default:
        throw new Error("Unexpected RPC");
    }
    return value as T;
  };
}
