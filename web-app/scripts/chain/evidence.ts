import { address, getBase58Encoder, signature } from "@solana/kit";
import { DevnetRpc, type Account } from "../../src/rpc";
import { GENESIS, PROGRAM, SYSTEM } from "../../src/vault";
import {
  check,
  creationTerms,
  decodeLoan,
  LOAN,
  symbols,
  termBytes,
} from "../../src/loan-wire";

export const scope = [GENESIS, PROGRAM, LOAN, "v1"].join("/");
export const clock = "SysvarC1ock11111111111111111111111111111111";
export type Call = <T>(method: string, params?: unknown[]) => Promise<T>;
export const finalized = { commitment: "finalized" };
export function transport(url: string): Call {
  check(URL.canParse(url), "Invalid RPC endpoint");
  const endpoint = new URL(url);
  check(
    !endpoint.username &&
      !endpoint.password &&
      !endpoint.hash &&
      (endpoint.protocol === "https:" ||
        (endpoint.protocol === "http:" && endpoint.hostname === "127.0.0.1")),
  );
  let id = 0;
  return async (method, params = []) => {
    const request = ++id;
    // Keep this single serial worker below five requests/second including retries.
    await new Promise((resolve) => setTimeout(resolve, 220));
    const response = await fetch(endpoint, {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ jsonrpc: "2.0", method, params, id: request }),
      signal: AbortSignal.timeout(12000),
      redirect: "error",
    });
    check(response.ok && response.body);
    const reader = response.body.getReader(),
      chunks: Uint8Array[] = [];
    let size = 0;
    try {
      for (;;) {
        const { value, done } = await reader.read();
        if (done) break;
        size += value.length;
        check(size <= 8_000_000);
        chunks.push(value);
      }
    } finally {
      await reader.cancel();
    }
    const msg = JSON.parse(Buffer.concat(chunks).toString());
    check(msg.id === request && !msg.error && "result" in msg);
    return msg.result;
  };
}
export function validSlot(slot: number, min = 0) {
  check(Number.isSafeInteger(slot) && slot >= min);
  return slot;
}
export async function project(
  key: string,
  program: string,
  a: Account,
  slot: number,
) {
  check(
    a &&
      a.data[1] === "base64" &&
      a.executable === false &&
      a.owner === program,
  );
  const loan = program === LOAN ? await decodeLoan(address(key), a) : null;
  const vault =
    program === PROGRAM
      ? await new DevnetRpc().validateVault(address(key), a)
      : null;
  check(loan || vault);
  const t = loan?.terms;
  return {
    program,
    address: key,
    slot: validSlot(slot),
    data: a.data[0],
    lamports: String(a.lamports),
    borrower: loan?.borrower ?? null,
    lender: loan && loan.lender !== SYSTEM ? loan.lender : null,
    payer: loan?.rentPayer ?? null,
    invited: t?.allowed ?? null,
    authority: vault?.primary ?? null,
    backup: vault?.backup ?? null,
    recipient: vault?.recipient ?? null,
    phase: loan?.phase ?? null,
    principal: loan ? symbols[loan.principalAsset] : null,
    collateral: loan ? symbols[loan.collateralAsset] : null,
    deadline: t?.deadline.toString() ?? null,
    maturity: loan?.maturity.toString() ?? null,
    ended: loan?.ended.toString() ?? null,
    refund: loan?.refund.toString() ?? null,
    pending: loan?.pending.toString() ?? null,
    terms: t
      ? Buffer.from([0, ...termBytes(t), 0, 0]).toString("base64")
      : null,
    terms_slot: t ? slot : null,
  };
}
export type Projection = Awaited<ReturnType<typeof project>>;
type Instruction = { programIdIndex: number; accounts: number[]; data: string };
export type Evidence = {
  slot: number;
  blockTime: number | null;
  transaction: {
    signatures: string[];
    message: { accountKeys: string[]; instructions: Instruction[] };
  };
  meta: {
    err: unknown;
    loadedAddresses?: { writable: string[]; readonly: string[] };
    innerInstructions?: { index: number; instructions: Instruction[] }[];
  };
};
const actions = [
  "Offer created",
  "Cancelled",
  "Expired",
  "Funded",
  "Repaid",
  "Defaulted",
  "Surplus recovered",
  "Rent refunded",
  "Custody closed",
  "Payment delivered",
];
export function instructions(sig: string, tx: Evidence) {
  check(
    tx.transaction.signatures[0] === signature(sig) &&
      tx.meta &&
      "err" in tx.meta,
  );
  validSlot(tx.slot);
  if (tx.meta.err !== null) return [];
  const { message } = tx.transaction,
    loaded = tx.meta.loadedAddresses;
  const keys = [
    ...message.accountKeys,
    ...(loaded?.writable ?? []),
    ...(loaded?.readonly ?? []),
  ];
  const decode = (i: Instruction, ix: number) => {
    const program = keys[i.programIdIndex];
    if (program !== LOAN && program !== PROGRAM && program !== SYSTEM)
      return [];
    const accounts = i.accounts.map((n) => address(keys[n]));
    const bytes = Buffer.from(getBase58Encoder().encode(i.data));
    const transfer = program === SYSTEM;
    if (transfer && (bytes.length !== 12 || bytes.readUInt32LE() !== 2))
      return [];
    const kind = transfer
      ? "Deposit"
      : program === LOAN
        ? actions[bytes[0]]
        : ["Vault created", "Withdrawal"][bytes[0]];
    const key = accounts[transfer ? 1 : 0];
    if (!kind || !key) return [];
    const amount = transfer
      ? bytes.readBigUInt64LE(4)
      : program === PROGRAM && bytes[0] === 1 && bytes.length === 9
        ? bytes.readBigUInt64LE(1)
        : null;
    return [
      {
        address: key,
        program: transfer ? PROGRAM : program,
        signature: sig,
        ix,
        slot: tx.slot,
        occurred: tx.blockTime,
        kind,
        amount: amount?.toString() ?? null,
        bytes,
        accounts,
        transfer,
      },
    ];
  };
  // A failed inner CPI can be caught by its caller. Do not treat it as successful evidence.
  return message.instructions.flatMap(decode);
}
export type Event = ReturnType<typeof instructions>[number];
export function creation(e: Event, row: Projection) {
  if (e.transfer || e.bytes[0] !== 0) return null;
  const data = Buffer.from(row.data, "base64");
  check(e.accounts[3] === SYSTEM);
  if (row.program === PROGRAM) {
    check(
      e.accounts[1] === row.recipient &&
        e.accounts[2] === row.authority &&
        (e.accounts[4] ?? null) === row.backup &&
        e.bytes.length === 10 &&
        e.bytes[9] === data[9] &&
        e.bytes.readBigUInt64LE(1) === data.readBigUInt64LE(106),
    );
    return { terms: null };
  }
  check(e.accounts[1] === row.borrower && e.accounts[2] === row.payer);
  const t = creationTerms(e.bytes, e.accounts[1]);
  check(
    t.id === data.readBigUInt64LE(80) &&
      (!row.pending ||
        row.pending === "0" ||
        t.repayment === BigInt(row.pending)) &&
      t.principalAsset === data[10] &&
      t.collateralAsset === data[11] &&
      (!row.lender || t.allowed === SYSTEM || t.allowed === row.lender),
  );
  const terms = Buffer.from([0, ...termBytes(t), 0, 0]).toString("base64");
  check(!row.terms || row.terms === terms);
  return { terms };
}
