import {
  AccountRole,
  address,
  getAddressDecoder,
  getAddressEncoder,
  getProgramDerivedAddress,
  type Address,
  type Instruction,
} from "@solana/kit";
import { SYSTEM, MAX_U64, u64 } from "./solana";
import { base64Bytes, safeLamports, type Account } from "./rpc";

// Fixed devnet addresses. Never take them from a loan or a transaction.
export const LOAN = address("8aDAy3oHo9E6DEqE2iLKgdVH8eFRd1qfnzZYXYTiHo6K");
export const TREASURY = address("7UYjvyr5D4yK1Lsbwbee8mDFymchmQpifoWpDJjSFzE5");
export const USDC = address("4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU");
export const TOKEN = address("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
const ATA = address("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL");
export const LOAN_SIZE = 129;
export const TOKEN_SIZE = 165;

const bytes = (a: Address) => getAddressEncoder().encode(a);
const key = (d: Uint8Array, i: number) =>
  getAddressDecoder().decode(d.slice(i, i + 32));
const view = (d: Uint8Array) =>
  new DataView(d.buffer, d.byteOffset, d.byteLength);

export const loanPda = (maker: Address, id: bigint) =>
  getProgramDerivedAddress({
    programAddress: LOAN,
    seeds: [new TextEncoder().encode("loan"), bytes(maker), u64(id)],
  });
export const ata = async (owner: Address) =>
  (
    await getProgramDerivedAddress({
      programAddress: ATA,
      seeds: [bytes(owner), bytes(TOKEN), bytes(USDC)],
    })
  )[0];

export type Asset = 0 | 1;
export const SOL_COIN: Asset = 0;
export const USDC_COIN: Asset = 1;
export const symbols = ["SOL", "USDC"] as const;
export const opposite = (a: Asset): Asset => (a ? 0 : 1);

// side: who made the offer. coin: what is borrowed; the collateral is the other one.
export type Terms = {
  side: "borrower" | "lender";
  coin: Asset;
  principal: bigint;
  collateral: bigint;
  repayment: bigint;
  duration: bigint;
};
export const phases = [
  "Open",
  "Active",
  "Repaid",
  "Defaulted",
  "Cancelled",
] as const;
export type Phase = (typeof phases)[number];
export type Target = {
  address: Address;
  id: bigint;
  maker: Address;
  terms: Terms;
  // Unknown while nobody has accepted, and after a cancel.
  borrower?: Address;
  lender?: Address;
};
export type Loan = Target & {
  bump: number;
  phase: Phase;
  deadline: bigint;
  ended: bigint;
  solOwed: bigint;
  usdcPaid: boolean;
  balance: bigint;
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
export function fee(principal: bigint) {
  const f = (principal + 99n) / 100n;
  check(
    principal >= 0n && principal + f <= MAX_U64,
    "The borrowed amount plus the lender fee must fit in 64 bits.",
  );
  return f;
}

export type Amount = { coin: Asset; amount: bigint };
const lenderLocks = (t: Terms): Amount => ({
  coin: t.coin,
  amount: t.principal + fee(t.principal),
});
const borrowerLocks = (t: Terms): Amount => ({
  coin: opposite(t.coin),
  amount: t.collateral,
});
export const makerLocks = (t: Terms) =>
  t.side === "borrower" ? borrowerLocks(t) : lenderLocks(t);
export const takerLocks = (t: Terms) =>
  t.side === "borrower" ? lenderLocks(t) : borrowerLocks(t);

// Own limits of this app for a new offer. The program itself does not judge terms.
export const MAX_DURATION = 365n * 86400n;
export function validateNewTerms(t: Terms) {
  fee(t.principal);
  check(
    t.principal > 0n &&
      t.collateral > 0n &&
      t.collateral <= MAX_U64 &&
      t.repayment >= t.principal &&
      t.repayment <= MAX_U64,
    "Invalid loan amounts.",
  );
  check(
    t.duration > 0n && t.duration <= MAX_DURATION,
    "Choose a time to repay between 1 second and 365 days.",
  );
}

export function termBytes(t: Terms) {
  const duration = new Uint8Array(4);
  check(t.duration >= 0n && t.duration <= 0xffffffffn, "Invalid duration.");
  view(duration).setUint32(0, Number(t.duration), true);
  return Uint8Array.of(
    t.side === "borrower" ? 0 : 1,
    t.coin,
    ...u64(t.principal),
    ...u64(t.collateral),
    ...u64(t.repayment),
    ...duration,
  );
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
  const d = dataOf(
    a,
    LOAN,
    LOAN_SIZE,
    "No loan of Solo Loan v2 was found at this address. Loans of the earlier test program are not shown here.",
  );
  // Anybody can create an account of zeros that belongs to the program.
  check(d[0] >= 1 && d[0] <= 5 && d[1] <= 1 && d[2] <= 1 && d[128] <= 1);
  const v = view(d);
  const u = (i: number) => v.getBigUint64(i, true);
  const phase = phases[d[0] - 1];
  const first = key(d, 47),
    second = key(d, 79);
  const side = d[1] ? "lender" : "borrower";
  const maker = side === "borrower" ? first : second;
  const id = u(111);
  const [pda, bump] = await loanPda(maker, id);
  check(address === pda && bump === d[119], "Loan address or bump mismatch.");
  const matched =
    phase === "Active" || phase === "Repaid" || phase === "Defaulted";
  // Without a second party both fields hold the maker.
  check(matched || first === second);
  return {
    address,
    id,
    bump: d[119],
    maker,
    phase,
    terms: {
      side,
      coin: d[2] as Asset,
      principal: u(3),
      collateral: u(11),
      repayment: u(19),
      duration: BigInt(v.getUint32(27, true)),
    },
    borrower: matched || side === "borrower" ? first : undefined,
    lender: matched || side === "lender" ? second : undefined,
    deadline: v.getBigInt64(31, true),
    ended: v.getBigInt64(39, true),
    solOwed: u(120),
    usdcPaid: d[128] === 1,
    balance: safeLamports(a!.lamports),
  };
}
export const ended = (l: Loan) => l.phase !== "Open" && l.phase !== "Active";

// Who receives a coin when the loan is over, and how much of it is owed.
export function endOf(l: Loan, coin: Asset) {
  check(ended(l), "This loan has not ended.");
  const { terms: t } = l;
  const principalCoin = coin === t.coin;
  if (l.phase === "Cancelled") {
    const own = makerLocks(t);
    return { to: l.maker, amount: own.coin === coin ? own.amount : 0n };
  }
  check(l.borrower && l.lender);
  if (l.phase === "Repaid")
    return principalCoin
      ? { to: l.lender, amount: t.repayment }
      : { to: l.borrower, amount: t.collateral };
  return principalCoin
    ? { to: l.borrower, amount: 0n }
    : { to: l.lender, amount: t.collateral };
}

export type TokenState = {
  status: "missing" | "ok" | "frozen" | "foreign" | "invalid";
  amount: bigint;
};
const vacant = (a: Account | null) =>
  !a || (a.owner === SYSTEM && !a.executable && a.data[0] === "");
export function tokenState(a: Account | null, owner: Address): TokenState {
  if (vacant(a)) return { status: "missing", amount: 0n };
  try {
    const d = dataOf(a, TOKEN, TOKEN_SIZE, "");
    check(key(d, 0) === USDC && (d[108] === 1 || d[108] === 2));
    const amount = view(d).getBigUint64(64, true);
    return {
      amount,
      status: key(d, 32) !== owner ? "foreign" : d[108] === 2 ? "frozen" : "ok",
    };
  } catch {
    return { status: "invalid", amount: 0n };
  }
}

const ro = (address: Address) => ({ address, role: AccountRole.READONLY });
const w = (address: Address) => ({ address, role: AccountRole.WRITABLE });
const ws = (address: Address) => ({
  address,
  role: AccountRole.WRITABLE_SIGNER,
});
const rs = (address: Address) => ({
  address,
  role: AccountRole.READONLY_SIGNER,
});
type Metas = NonNullable<Instruction["accounts"]>;
const loanInstruction = (
  accounts: Metas,
  data: Uint8Array<ArrayBuffer>,
): Instruction => ({ programAddress: LOAN, accounts, data });

export async function createAta(
  payer: Address,
  owner: Address,
): Promise<Instruction> {
  return {
    programAddress: ATA,
    accounts: [
      ws(payer),
      w(await ata(owner)),
      ro(owner),
      ro(USDC),
      ro(SYSTEM),
      ro(TOKEN),
    ],
    data: Uint8Array.of(1),
  };
}
export async function createOffer(l: Target) {
  check((await loanPda(l.maker, l.id))[0] === l.address);
  return loanInstruction(
    [
      ws(l.maker),
      w(l.address),
      w(await ata(l.address)),
      w(await ata(l.maker)),
      ro(SYSTEM),
      ro(TOKEN),
    ],
    Uint8Array.of(0, ...u64(l.id), ...termBytes(l.terms)),
  );
}
export const cancelOffer = (l: Target) =>
  loanInstruction([rs(l.maker), w(l.address)], Uint8Array.of(1));
export async function acceptOffer(l: Target, taker: Address) {
  const borrower = l.terms.side === "borrower" ? l.maker : taker;
  const receives = async (owner: Address) =>
    w(l.terms.coin === SOL_COIN ? owner : await ata(owner));
  return loanInstruction(
    [
      ws(taker),
      w(l.address),
      w(await ata(l.address)),
      w(await ata(taker)),
      await receives(borrower),
      await receives(TREASURY),
      ro(SYSTEM),
      ro(TOKEN),
    ],
    Uint8Array.of(2, ...termBytes(l.terms)),
  );
}
export async function repayLoan(l: Target, payer: Address) {
  check(l.borrower, "This loan has no borrower yet.");
  return loanInstruction(
    [
      ws(payer),
      w(l.address),
      w(await ata(l.address)),
      w(await ata(payer)),
      ro(SYSTEM),
      ro(TOKEN),
    ],
    Uint8Array.of(3, ...termBytes(l.terms), ...bytes(l.borrower)),
  );
}
export function claimLoan(l: Target) {
  check(l.lender, "This loan has no lender yet.");
  return loanInstruction([rs(l.lender), w(l.address)], Uint8Array.of(4));
}
export async function payOut(l: Target, coin: Asset, to: Address) {
  return loanInstruction(
    coin === SOL_COIN
      ? [w(l.address), w(to)]
      : [w(l.address), w(await ata(to)), w(await ata(l.address)), ro(TOKEN)],
    Uint8Array.of(5, coin),
  );
}
export const refundDeposit = (l: Target) =>
  loanInstruction([w(l.address), w(l.maker)], Uint8Array.of(6));

export const programErrors: Record<number, string> = {
  101: "The loan program did not accept the request data.",
  102: "The loan program did not accept one of the accounts.",
  103: "A signature is missing.",
  104: "There is no loan at this address.",
  105: "The loan changed in the meantime. Refresh and look at its new state.",
  106: "The terms on the network differ from the ones shown. Refresh the loan.",
  107: "It is too early by the network’s clock. Wait a few seconds and try again.",
  108: "The amount is too large.",
  109: "A USDC account that this step needs is missing or belongs to somebody else.",
};
