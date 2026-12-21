import {
  AccountRole,
  address,
  getAddressDecoder,
  getAddressEncoder,
  getProgramDerivedAddress,
  type Address,
  type Instruction,
} from "@solana/kit";
import { SYSTEM, MAX_U64, u64 } from "./vault";
import { base64Bytes, safeLamports, type Account } from "./rpc";

export const LOAN = address("62DQiA9GMgbBFTztCxdq82szSbdyUzy8skaaABa4fqFV");
export const USDC = address("4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU");
export const REVENUE = address("BDk5QyqqhvhJXiKT1TLso6GcbR2GkAvs3QrAqdwquBE8");
export const RECOVERY = address("8mW43yiChJHuK8EUvMpxDiayR8FhGdnGWKFV3DZMpyVA");
export const TOKEN = address("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
const ATA = address("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL");
const bytes = (a: Address) => getAddressEncoder().encode(a);
const utf8 = new TextEncoder();
const key = (d: Uint8Array, i: number) =>
  getAddressDecoder().decode(d.slice(i, i + 32));
const view = (d: Uint8Array) =>
  new DataView(d.buffer, d.byteOffset, d.byteLength);
export const loanPda = (b: Address, id: bigint) =>
  getProgramDerivedAddress({
    programAddress: LOAN,
    seeds: [utf8.encode("solo-loan"), bytes(b), u64(id)],
  });
export const repaymentPda = async (l: Address) =>
  (
    await getProgramDerivedAddress({
      programAddress: LOAN,
      seeds: [utf8.encode("repayment"), bytes(l)],
    })
  )[0];
export const ata = async (a: Address) =>
  (
    await getProgramDerivedAddress({
      programAddress: ATA,
      seeds: [bytes(a), bytes(TOKEN), bytes(USDC)],
    })
  )[0];

export type Asset = 0 | 1;
export const symbols = ["SOL", "USDC"] as const;
export type Terms = {
  id: bigint;
  principalAsset: Asset;
  collateralAsset: Asset;
  principal: bigint;
  collateral: bigint;
  repayment: bigint;
  deadline: bigint;
  duration: bigint;
  allowed: Address;
};
export const phases = [
  "Open",
  "Active",
  "Cancelled",
  "Expired",
  "Repaid",
  "Defaulted",
] as const;
export type Loan = Pick<Terms, "id" | "principalAsset" | "collateralAsset"> & {
  address: Address;
  bump: number;
  phase: (typeof phases)[number];
  borrower: Address;
  lender: Address;
  rentPayer: Address;
  balance: bigint;
  terms?: Terms;
  activation: bigint;
  maturity: bigint;
  ended: bigint;
  refund: bigint;
  pending: bigint;
  topUp: bigint;
};
export function check(
  ok: unknown,
  reason = "Invalid Solo Loan account.",
): asserts ok {
  if (!ok) throw Error(reason);
}
export function units(value: string, asset: Asset) {
  const digits = asset ? 6 : 9;
  const [whole, fraction = ""] = value.split(".");
  check(
    /^\d+(\.\d+)?$/.test(value) &&
      fraction.length <= digits &&
      whole.length <= 20,
    "Enter " + symbols[asset] + " with at most " + digits + " decimal places.",
  );
  const n = BigInt(whole + fraction.padEnd(digits, "0"));
  check(
    n > 0n && n <= MAX_U64,
    "Enter a positive amount within the supported range.",
  );
  return n;
}
export function money(value: bigint, asset: Asset) {
  const digits = asset ? 6 : 9;
  const s = value.toString().padStart(digits + 1, "0");
  const f = s.slice(-digits).replace(/0+$/, "");
  return s.slice(0, -digits) + (f ? "." + f : "") + " " + symbols[asset];
}
export function fee(n: bigint) {
  const f = (n + 99n) / 100n;
  check(
    n > 0n && n + f <= MAX_U64,
    "Principal plus the lender fee must fit in 64 bits.",
  );
  return f;
}
export const party = (a: Address) =>
  a !== SYSTEM && a !== REVENUE && a !== RECOVERY;
export const maxTime = (1n << 63n) - 1n;
function asset(n: number): Asset {
  check(n === 0 || n === 1, "Unsupported loan asset.");
  return n;
}
export function validateTerms(t: Terms, b: Address) {
  fee(t.principal);
  asset(t.principalAsset);
  asset(t.collateralAsset);
  check(
    t.collateral > 0n &&
      t.repayment > 0n &&
      t.duration > 0n &&
      t.duration <= maxTime &&
      t.deadline > 0n &&
      t.deadline <= maxTime,
    "Invalid loan amounts or dates.",
  );
  check(
    party(b) && (t.allowed === SYSTEM || (party(t.allowed) && t.allowed !== b)),
    "Check the borrower and lender. They must be distinct and cannot be treasuries.",
  );
}
export function termBytes(t: Terms) {
  return Uint8Array.of(
    ...u64(t.id),
    t.principalAsset,
    t.collateralAsset,
    ...u64(t.principal),
    ...u64(t.collateral),
    ...u64(t.repayment),
    ...u64(t.deadline),
    ...u64(t.duration),
    ...bytes(t.allowed),
  );
}
export function creationTerms(d: Uint8Array, b: Address) {
  check(
    d.length === 85 &&
      d[0] === 0 &&
      ((d[83] === 0 && d[84] === 0) || d[83] === 1),
  );
  const v = view(d);
  const t = {
    id: v.getBigUint64(1, true),
    principalAsset: asset(d[9]),
    collateralAsset: asset(d[10]),
    principal: v.getBigUint64(11, true),
    collateral: v.getBigUint64(19, true),
    repayment: v.getBigUint64(27, true),
    deadline: v.getBigInt64(35, true),
    duration: v.getBigInt64(43, true),
    allowed: key(d, 51),
  };
  validateTerms(t, b);
  return t;
}
export function dataOf(
  a: Account | null,
  owner: Address,
  length: number,
  reason: string,
) {
  check(
    a && a.owner === owner && a.executable === false && a.data[1] === "base64",
    reason,
  );
  const d = base64Bytes(a.data[0]);
  check(d.length === length, reason);
  return d;
}
export async function decodeLoan(
  address: Address,
  a: Account | null,
): Promise<Loan> {
  check(
    a && a.owner === LOAN && a.executable === false && a.data[1] === "base64",
    "No valid devnet loan at this address.",
  );
  const d = base64Bytes(a.data[0]),
    live = d.length === 224;
  check(
    (live || d.length === 144) &&
      new TextDecoder().decode(d.slice(0, 8)) ===
        (live ? "SOLOLOAN" : "SOLOEND1") &&
      d[9] <= 5 &&
      d[9] < 2 === live &&
      !d.slice(12, 16).some(Boolean),
  );
  const v = view(d),
    u = (i: number) => v.getBigUint64(i, true),
    time = (i: number) => v.getBigInt64(i, true);
  const borrower = key(d, 16),
    lender = key(d, 48),
    id = u(80),
    rentPayer = key(d, live ? 192 : 96);
  const [pda, bump] = await loanPda(borrower, id);
  check(address === pda && bump === d[8], "Loan address or bump mismatch.");
  check(
    party(borrower) &&
      borrower !== address &&
      lender !== address &&
      rentPayer !== SYSTEM &&
      rentPayer !== address,
  );
  check(
    [1, 4, 5].includes(d[9])
      ? party(lender) && lender !== borrower
      : lender === SYSTEM,
  );
  const l: Loan = {
    address,
    borrower,
    lender,
    rentPayer,
    id,
    bump,
    principalAsset: asset(d[10]),
    collateralAsset: asset(d[11]),
    phase: phases[d[9]],
    balance: safeLamports(a.lamports),
    activation: 0n,
    maturity: 0n,
    ended: 0n,
    refund: 0n,
    pending: 0n,
    topUp: 0n,
  };
  if (live) {
    check(u(152) === 0n);
    const t = {
      id,
      principalAsset: l.principalAsset,
      collateralAsset: l.collateralAsset,
      principal: u(88),
      collateral: u(96),
      repayment: u(104),
      deadline: time(112),
      duration: time(120),
      allowed: key(d, 160),
    };
    validateTerms(t, borrower);
    l.terms = t;
    l.topUp = u(144);
    l.activation = time(128);
    l.maturity = time(136);
    check(
      d[9] === 0
        ? l.activation === 0n && l.maturity === 0n
        : (t.allowed === SYSTEM || t.allowed === lender) &&
            l.activation < t.deadline &&
            l.activation + t.duration === l.maturity,
    );
  } else {
    l.ended = time(88);
    l.refund = u(128);
    l.pending = u(136);
    check(!l.pending || (l.phase === "Repaid" && l.principalAsset === 1));
  }
  return l;
}
export function tokenAccount(
  a: Account,
  owner: Address,
  custody = false,
  allowWrong = false,
) {
  const reason =
    "Invalid, frozen or unavailable canonical USDC account. Restore it before retrying.";
  const d = dataOf(a, TOKEN, 165, reason),
    v = view(d);
  check(
    key(d, 0) === USDC &&
      d[108] === 1 &&
      v.getUint32(109, true) === 0 &&
      v.getUint32(72, true) <= 1 &&
      v.getUint32(129, true) <= 1,
    reason,
  );
  if (custody)
    check(
      !v.getUint32(72, true) &&
        !v.getBigUint64(121, true) &&
        !v.getUint32(129, true),
      reason,
    );
  const wrong = key(d, 32) !== owner;
  check(!wrong || allowWrong, reason);
  return { amount: v.getBigUint64(64, true), wrong };
}
const ro = (address: Address) => ({ address, role: AccountRole.READONLY });
const w = (address: Address) => ({ address, role: AccountRole.WRITABLE });
const ws = (address: Address) => ({
  address,
  role: AccountRole.WRITABLE_SIGNER,
});
export function idempotent(
  payer: Address,
  owner: Address,
  canonical: Address,
): Instruction {
  return {
    programAddress: ATA,
    accounts: [
      ws(payer),
      w(canonical),
      ro(owner),
      ro(USDC),
      ro(SYSTEM),
      ro(TOKEN),
    ],
    data: Uint8Array.of(1),
  };
}
export type Op =
  | "create"
  | "cancel"
  | "expire"
  | "fund"
  | "repay"
  | "claim"
  | "sweepSol"
  | "sweepCollateral"
  | "sweepPayment"
  | "refund"
  | "closeCollateral"
  | "closePayment"
  | "deliver";
export type Target = Pick<
  Loan,
  | "address"
  | "borrower"
  | "lender"
  | "rentPayer"
  | "terms"
  | "principalAsset"
  | "collateralAsset"
>;
// Each token role occupies its own slot even when the borrower repays in USDC.
export async function buildLoan(
  op: Op,
  l: Target,
  payer: Address,
  fallback = false,
) {
  const {
    address: L,
    borrower: B,
    lender: N,
    rentPayer: F,
    terms: t,
    principalAsset: pt,
    collateralAsset: ct,
  } = l;
  const H = await repaymentPda(L),
    accounts = [w(L)],
    owners = new Map<Address, Address>();
  const leg = async (...keys: Address[]) => {
    for (const k of keys) {
      const a = await ata(k);
      owners.set(k, a);
      accounts.push(w(a));
    }
  };
  const mint = () => accounts.push(ro(USDC), ro(TOKEN));
  let data: Uint8Array;
  check(!fallback || (op === "repay" && pt === 1));
  switch (op) {
    case "create":
    case "fund": {
      check(t && t.principalAsset === pt && t.collateralAsset === ct);
      validateTerms(t, B);
      check((await loanPda(B, t.id))[0] === L);
      const create = op === "create";
      check(
        create
          ? B === payer && F === payer
          : party(payer) &&
              payer !== B &&
              (t.allowed === SYSTEM || t.allowed === payer),
        "This wallet cannot sign these terms.",
      );
      data = Uint8Array.of(create ? 0 : 3, ...termBytes(t), 0, 0);
      if (create) {
        accounts.push(ws(B), ws(F), ro(SYSTEM));
        if (ct) {
          await leg(B, L);
          mint();
        }
      } else {
        accounts.push(ws(payer), w(B), w(REVENUE), ro(SYSTEM));
        if (pt) {
          await leg(payer, B, REVENUE);
          mint();
        }
      }
      break;
    }
    case "cancel":
    case "expire":
    case "claim": {
      const who = op === "claim" ? N : B;
      check(op !== "cancel" || payer === B, "Only the borrower can cancel.");
      data = Uint8Array.of(op === "claim" ? 5 : op === "cancel" ? 1 : 2);
      accounts.push(op === "cancel" ? ws(B) : w(who));
      if (ct) {
        await leg(L, who);
        mint();
      }
      break;
    }
    case "repay":
      check(payer !== N, "The lender cannot repay this loan.");
      data = Uint8Array.of(4, Number(fallback));
      accounts.push(ws(payer), w(N), w(B), ro(SYSTEM));
      if (pt) {
        await leg(payer);
        if (fallback) {
          accounts.push(w(await ata(N)), ro(H));
          await leg(H);
        } else await leg(N);
      }
      if (ct) await leg(L, B);
      if (pt || ct) mint();
      break;
    case "sweepSol":
      data = Uint8Array.of(6, 0);
      accounts.push(w(RECOVERY));
      break;
    case "sweepCollateral":
    case "sweepPayment": {
      const payment = op === "sweepPayment";
      data = Uint8Array.of(6, payment ? 2 : 1);
      if (payment) accounts.push(ro(H));
      await leg(payment ? H : L, RECOVERY);
      mint();
      break;
    }
    case "refund":
      data = Uint8Array.of(7);
      accounts.push(w(F));
      break;
    case "closeCollateral":
    case "closePayment": {
      const payment = op === "closePayment";
      data = Uint8Array.of(8, payment ? 2 : 1);
      accounts.push(w(F));
      if (payment) accounts.push(ro(H));
      accounts.push(w(await ata(payment ? H : L)), ro(TOKEN));
      break;
    }
    case "deliver":
      data = Uint8Array.of(9);
      accounts.push(ro(H));
      await leg(H, N);
      mint();
      break;
  }
  const instruction: Instruction = { programAddress: LOAN, accounts, data };
  return { instruction, owners, H };
}
