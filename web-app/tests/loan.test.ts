import { test, type TestContext } from "node:test";
import assert from "node:assert/strict";
import { createServer, request as httpRequest } from "node:http";
import type { AddressInfo } from "node:net";
import {
  address,
  getAddressEncoder,
  getBase58Encoder,
  getCompiledTransactionMessageDecoder,
  getTransactionDecoder,
  type Address,
  type Instruction,
} from "@solana/kit";
import { GENESIS, MAX_U64, SYSTEM } from "../src/solana";
import { atLeastFee, BrowsingOnly, DevnetRpc, type Account } from "../src/rpc";
import {
  LOAN,
  TREASURY,
  USDC,
  acceptOffer,
  ata,
  cancelOffer,
  claimLoan,
  createOffer,
  decodeLoan,
  endOf,
  fee,
  loanPda,
  makerLocks,
  money,
  payOut,
  programErrors,
  refundDeposit,
  repayLoan,
  takerLocks,
  termBytes,
  tokenState,
  units,
  validateNewTerms,
  type Asset,
  type Loan,
  type Phase,
  type Target,
  type Terms,
} from "../src/loan-wire";
import {
  discover,
  eligible,
  newLoan,
  outstanding,
  pays,
  confirmLoan,
  confirmUsdc,
  doubt,
  planLoan,
  planSafely,
  programError,
  readLoan,
  revalidatePlan,
  roleOf,
  simulateLoan,
  unchanged,
  type Op,
  type Plan,
} from "../src/loan-data";
import {
  formatRate,
  impliedRate,
  parseRate,
  repaymentFor,
} from "../src/loan-interest";
import { loanSummary, solCosts } from "../src/review";
import {
  matchesFilter,
  phaseLabel,
  sortLoans,
  type LoanOrder,
} from "../src/loan-sort";
import {
  breakEven,
  date,
  duration,
  termsRows,
  termsWarnings,
} from "../src/loan-text";
import { countdown } from "../src/loan-clock";
import {
  debit,
  loanConfirmation,
  loanMessage,
  loanRow,
  refreshLoanDetail,
  reviewRows,
  type Screen,
} from "../src/loan-screen";

// ------------------------------------------------------------ fixed values
// Everything in this block comes from solo-loan/docs/INTEGRATION.md. The
// addresses, bumps and bytes were computed with a separate Python script (SHA-256
// and curve arithmetic only), never with the functions under test.
const MAKER = address("3n8sBwM63yBwUeoq1yTgiCg1ihsLtpmMeDryZW3E1bmq");
const TAKER = address("83mWTManrJ9VY7uk53oSgVcCYudSY3keFcjA8iyK1JeU");
const OTHER = address("7WUn1YVXkBmsG1wBg2zpbVRCEqKfLVQXqvKRgtNA7oqq");
const FEES = address("7UYjvyr5D4yK1Lsbwbee8mDFymchmQpifoWpDJjSFzE5");
const LOAN_PROGRAM = address("8aDAy3oHo9E6DEqE2iLKgdVH8eFRd1qfnzZYXYTiHo6K");
const MINT = address("4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU");
const TOKEN = address("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
const ATA = address("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL");
const CLOCK = address("SysvarC1ock11111111111111111111111111111111");
const SYSVARS = address("Sysvar1111111111111111111111111111111111111");
const MAKER_USDC = address("5Mgy962zSniEvjLxQeqQD6A7vQuaNop9n9gE4sVWf2WQ");
const TAKER_USDC = address("GbkMXXmeZERm4KuTtacQCEa8J2sKZoZ6PebCSk4hgn3q");
const OTHER_USDC = address("8mFTxiw46pMZQgcsook2JrEhqyfv4V6V1HDVY9QVDaWu");
const FEES_USDC = address("CEj9u6Cf8JFuFJbUtANNrCrxrkaA3SoLUTfoKQe8zgFH");
const LOAN_RENT = 1788720n; // 129 bytes
const USDC_RENT = 2039280n; // 165 bytes
const NOW = 1_800_000_000n;

type Kind = {
  name: string;
  terms: Terms;
  id: bigint;
  L: Address;
  U: Address;
  bump: number;
  fee: bigint;
  create: string;
  accept: string;
  repay: string;
  receiving: string;
};
const KINDS: Kind[] = [
  {
    name: "borrower offers, SOL borrowed",
    terms: {
      side: "borrower",
      coin: 0,
      principal: 2000000001n,
      collateral: 300500000n,
      repayment: 2100000002n,
      duration: 604800n,
    },
    id: 0x0102030405060708n,
    L: address("8cXdGn4Uze27QTj3E2KKYYAkGcFTnW2kRgBgR53MjPvV"),
    U: address("6qQEC6Yiyov58cUVLHpUuBfyJzBmR7bA9RnsoeUtaFtr"),
    bump: 255,
    fee: 20000001n,
    create:
      "000807060504030201000001943577000000002044e9110000000002752b7d00000000803a0900",
    accept: "02000001943577000000002044e9110000000002752b7d00000000803a0900",
    repay:
      "03000001943577000000002044e9110000000002752b7d00000000803a090029476752c8b91f8289d3ead89f20a43fc57ab6fbb2572a9f714daeaaba2cad40",
    receiving: "w maker, w treasury",
  },
  {
    name: "borrower offers, USDC borrowed",
    terms: {
      side: "borrower",
      coin: 1,
      principal: 123456789n,
      collateral: 4000000000n,
      repayment: 130000000n,
      duration: 3600n,
    },
    id: 0xffffffffffffffffn,
    L: address("9gFPjap2d7JjwbkFmXaj3zSTzp3oGCqq1rRoeSxK5YHH"),
    U: address("EHXzVzfzZHuA7WQ5QmnZAztYQo9Vp5aDPcqhG5NAnwm1"),
    bump: 254,
    fee: 1234568n,
    create:
      "00ffffffffffffffff000115cd5b070000000000286bee0000000080a4bf0700000000100e0000",
    accept: "02000115cd5b070000000000286bee0000000080a4bf0700000000100e0000",
    repay:
      "03000115cd5b070000000000286bee0000000080a4bf0700000000100e000029476752c8b91f8289d3ead89f20a43fc57ab6fbb2572a9f714daeaaba2cad40",
    receiving: "w maker.usdc, w treasury.usdc",
  },
  {
    name: "lender offers, SOL borrowed",
    terms: {
      side: "lender",
      coin: 0,
      principal: 5000000000n,
      collateral: 900000001n,
      repayment: 5000000000n,
      duration: 86399n,
    },
    id: 7n,
    L: address("BKZghoZ123tBZnJgc2vGoe5NEQr7YoVtmA3zsfkiibWB"),
    U: address("EaeEBCDgqBtigQXgTkGEh7ACWDZH15jCJy82UZVkNNz4"),
    bump: 255,
    fee: 50000000n,
    create:
      "000700000000000000010000f2052a0100000001e9a4350000000000f2052a010000007f510100",
    accept: "02010000f2052a0100000001e9a4350000000000f2052a010000007f510100",
    repay:
      "03010000f2052a0100000001e9a4350000000000f2052a010000007f51010068b74b96e7fb1a0a4183e8ca6df5ff5b8b8dfef729f28b572d0de27a0e7310c1",
    receiving: "w taker, w treasury",
  },
  {
    // The example of section 1: 1,000 USDC for 30 days against 10 SOL.
    name: "lender offers, USDC borrowed",
    terms: {
      side: "lender",
      coin: 1,
      principal: 1000000000n,
      collateral: 10000000000n,
      repayment: 1050000000n,
      duration: 2592000n,
    },
    id: 179785401113300n,
    L: address("6pfhLbLtPPF6QVo3s9dQSixTJPncoyrSH71uBzwS8BGk"),
    U: address("GHcpvZtF9oByePNRmhRCzKCMLa4Ti82qHtxdZnzkCuap"),
    bump: 255,
    fee: 10000000n,
    create:
      "00d41af88c83a30000010100ca9a3b0000000000e40b540200000080ba953e00000000008d2700",
    accept: "02010100ca9a3b0000000000e40b540200000080ba953e00000000008d2700",
    repay:
      "03010100ca9a3b0000000000e40b540200000080ba953e00000000008d270068b74b96e7fb1a0a4183e8ca6df5ff5b8b8dfef729f28b572d0de27a0e7310c1",
    receiving: "w taker.usdc, w treasury.usdc",
  },
];
const [BORROW_SOL, BORROW_USDC, LEND_SOL, LEND_USDC] = KINDS;

// Section 6 of the guide, for the four offers above: [receiver, amount].
type End = [Address, bigint];
const ENDS: Record<
  "Repaid" | "Defaulted" | "Cancelled",
  { sol: End; usdc: End }[]
> = {
  Repaid: [
    { sol: [TAKER, 2100000002n], usdc: [MAKER, 300500000n] },
    { sol: [MAKER, 4000000000n], usdc: [TAKER, 130000000n] },
    { sol: [MAKER, 5000000000n], usdc: [TAKER, 900000001n] },
    { sol: [TAKER, 10000000000n], usdc: [MAKER, 1050000000n] },
  ],
  Defaulted: [
    { sol: [MAKER, 0n], usdc: [TAKER, 300500000n] },
    { sol: [TAKER, 4000000000n], usdc: [MAKER, 0n] },
    { sol: [TAKER, 0n], usdc: [MAKER, 900000001n] },
    { sol: [MAKER, 10000000000n], usdc: [TAKER, 0n] },
  ],
  Cancelled: [
    { sol: [MAKER, 0n], usdc: [MAKER, 300500000n] },
    { sol: [MAKER, 4000000000n], usdc: [MAKER, 0n] },
    { sol: [MAKER, 5050000000n], usdc: [MAKER, 0n] },
    { sol: [MAKER, 0n], usdc: [MAKER, 1010000000n] },
  ],
};
const FINAL = ["Repaid", "Defaulted", "Cancelled"] as const;

// ------------------------------------------------------------ fake devnet
const keyBytes = (a: Address) => Buffer.from(getAddressEncoder().encode(a));
const raw = (
  d: Uint8Array,
  owner: Address = LOAN_PROGRAM,
  lamports = 0n,
): Account => ({
  owner,
  executable: false,
  lamports: Number(lamports),
  data: [Buffer.from(d).toString("base64"), "base64"],
});
function usdc(owner: Address, amount = 0n, state = 1, mint: Address = MINT) {
  const d = Buffer.alloc(165);
  keyBytes(mint).copy(d, 0);
  keyBytes(owner).copy(d, 32);
  d.writeBigUInt64LE(amount, 64);
  d[108] = state;
  return raw(d, TOKEN, USDC_RENT);
}

class Devnet {
  time = NOW;
  calls: { method: string; params: any[] }[] = [];
  search?: (params: any[]) => unknown;
  // Receives the number of instructions. Returns the error of the simulation.
  simulation: (instructions: number) => unknown = () => null;
  readonly accounts = new Map<string, Account>();
  constructor() {
    const mint = Buffer.alloc(82);
    mint[44] = 6;
    mint[45] = 1;
    this.accounts.set(MINT, raw(mint, TOKEN, 1n));
    this.accounts.set(LOAN_PROGRAM, {
      ...raw(Buffer.alloc(36), SYSVARS, 1n),
      executable: true,
    });
  }
  account(key: string) {
    if (key !== CLOCK) return this.accounts.get(key) ?? null;
    const d = Buffer.alloc(40);
    d.writeBigInt64LE(this.time, 32);
    return raw(d, SYSVARS, 1n);
  }
  answer(method: string, params: any[] = []): unknown {
    this.calls.push({ method, params });
    const context = { slot: 50 };
    switch (method) {
      case "getGenesisHash":
        return GENESIS;
      case "getAccountInfo":
        return { context, value: this.account(params[0]) };
      case "getMultipleAccounts":
        assert(params[0].length <= 20, "too many accounts in one request");
        return {
          context,
          value: params[0].map((k: string) => this.account(k)),
        };
      case "getMinimumBalanceForRentExemption":
        return (params[0] + 128) * 6960;
      case "getProgramAccounts":
        return this.search ? this.search(params) : this.find(params);
      case "getProgramAccountsV2": {
        const { limit, paginationKey, ...options } = params[1];
        assert.equal(limit, 2000);
        const all = this.find([params[0], options]);
        const at = Number(paginationKey ?? 0);
        return {
          accounts: all.slice(at, at + 10),
          paginationKey: at + 10 < all.length ? String(at + 10) : null,
          count: 10,
        };
      }
      case "getLatestBlockhash":
        return {
          context,
          value: { blockhash: SYSTEM, lastValidBlockHeight: 180 },
        };
      case "simulateTransaction": {
        const { messageBytes } = getTransactionDecoder().decode(
          Buffer.from(params[0], "base64"),
        );
        const message =
          getCompiledTransactionMessageDecoder().decode(messageBytes);
        const count =
          "instructions" in message
            ? message.instructions.length
            : message.instructionHeaders.length;
        return {
          context,
          value: {
            err: this.simulation(count),
            logs: [],
            unitsConsumed: 1000,
            loadedAccountsDataSize: 1000,
          },
        };
      }
    }
    throw Error("Unexpected request " + method);
  }
  // Really applies the filters, as the network does.
  find([program, options]: any[]) {
    return [...this.accounts]
      .filter(([, a]) => {
        const d = Buffer.from(a.data[0], "base64");
        return (
          a.owner === program &&
          options.filters.every((f: any) => {
            if (f.dataSize !== undefined) return d.length === f.dataSize;
            const wanted = getBase58Encoder().encode(f.memcmp.bytes);
            return Buffer.from(wanted).equals(
              d.subarray(f.memcmp.offset, f.memcmp.offset + wanted.length),
            );
          })
        );
      })
      .map(([pubkey, account]) => ({ pubkey, account }));
  }
  rpc(witness?: Devnet): DevnetRpc {
    const rpc = new DevnetRpc("primary", witness?.rpc());
    rpc.call = async <T>(method: string, params: unknown[] = []) =>
      this.answer(method, params) as T;
    return rpc;
  }
}

type Fields = {
  phase: number;
  deadline: bigint;
  ended: bigint;
  borrower: Address;
  lender: Address;
  maker: Address;
  id: bigint;
  bump: number;
  solOwed: bigint;
  usdcPaid: number;
};
// The 129 bytes of section 5, written field by field.
function record(k: Kind, f: Fields) {
  const d = Buffer.alloc(129);
  const t = k.terms;
  d[0] = f.phase;
  d[1] = t.side === "borrower" ? 0 : 1;
  d[2] = t.coin;
  d.writeBigUInt64LE(t.principal, 3);
  d.writeBigUInt64LE(t.collateral, 11);
  d.writeBigUInt64LE(t.repayment, 19);
  d.writeUInt32LE(Number(t.duration), 27);
  d.writeBigInt64LE(f.deadline, 31);
  d.writeBigInt64LE(f.ended, 39);
  keyBytes(f.borrower).copy(d, 47);
  keyBytes(f.lender).copy(d, 79);
  d.writeBigUInt64LE(f.id, 111);
  d[119] = f.bump;
  d.writeBigUInt64LE(f.solOwed, 120);
  d[128] = f.usdcPaid;
  return d;
}
const PHASES: Phase[] = ["Open", "Active", "Repaid", "Defaulted", "Cancelled"];
const borrowerOf = (k: Kind) => (k.terms.side === "borrower" ? MAKER : TAKER);
const lenderOf = (k: Kind) => (k.terms.side === "borrower" ? TAKER : MAKER);
function put(net: Devnet, k: Kind, phase: Phase, change: Partial<Fields> = {}) {
  const { terms: t } = k;
  const alone = phase === "Open" || phase === "Cancelled";
  const stake = t.side === "borrower" ? t.collateral : t.principal + k.fee;
  const stakeCoin = t.side === "borrower" ? 1 - t.coin : t.coin;
  const inside = [0n, 0n]; // SOL, USDC
  if (alone) inside[stakeCoin] = stake;
  else inside[1 - t.coin] = t.collateral;
  if (phase === "Repaid") inside[t.coin] = t.repayment;
  const fields: Fields = {
    phase: PHASES.indexOf(phase) + 1,
    deadline: alone ? 0n : NOW + 1000n,
    ended: phase === "Open" || phase === "Active" ? 0n : NOW - 5n,
    maker: MAKER,
    borrower: alone ? MAKER : borrowerOf(k),
    lender: alone ? MAKER : lenderOf(k),
    id: k.id,
    bump: k.bump,
    solOwed: inside[0],
    usdcPaid: 0,
    ...change,
  };
  net.accounts.set(
    k.L,
    raw(record(k, fields), LOAN_PROGRAM, LOAN_RENT + fields.solOwed),
  );
  if (!fields.usdcPaid) net.accounts.set(k.U, usdc(k.L, inside[1]));
}
async function world(k: Kind, phase: Phase, change: Partial<Fields> = {}) {
  const net = new Devnet();
  for (const [key, owner] of [
    [MAKER_USDC, MAKER],
    [TAKER_USDC, TAKER],
    [OTHER_USDC, OTHER],
    [FEES_USDC, FEES],
  ])
    net.accounts.set(key, usdc(owner, 10n ** 12n));
  put(net, k, phase, change);
  const loan = () => decodeLoan(k.L, net.account(k.L));
  return { net, rpc: net.rpc(), loan: await loan(), read: loan };
}
const target = (k: Kind): Target => ({
  address: k.L,
  id: k.id,
  maker: MAKER,
  terms: k.terms,
  [k.terms.side]: MAKER,
});

// ------------------------------------------------------------ readable instructions
function namer(k: Kind) {
  const names = new Map<string, string>([
    [MAKER, "maker"],
    [TAKER, "taker"],
    [OTHER, "other"],
    [FEES, "treasury"],
    [MAKER_USDC, "maker.usdc"],
    [TAKER_USDC, "taker.usdc"],
    [OTHER_USDC, "other.usdc"],
    [FEES_USDC, "treasury.usdc"],
    [k.L, "L"],
    [k.U, "L.usdc"],
    [MINT, "mint"],
    [SYSTEM, "system"],
    [TOKEN, "token"],
  ]);
  return (a: string) => names.get(a) ?? a;
}
const MARKS = ["", "w ", "s ", "sw "];
const metas = (k: Kind, ix: Instruction) =>
  ix.accounts!.map((a) => MARKS[a.role] + namer(k)(a.address)).join(", ");
const hex = (ix: Instruction) => Buffer.from(ix.data!).toString("hex");
const ACTIONS = ["create", "cancel", "accept", "repay", "claim", "pay"];
function steps(k: Kind, plan: { instructions: Instruction[] }) {
  return plan.instructions.map((ix) => {
    const list = metas(k, ix).split(", ");
    if (ix.programAddress === ATA) {
      const payer = list[0].slice(3),
        owner = list[2];
      assert.equal(hex(ix), "01");
      assert.deepEqual(list, [
        "sw " + payer,
        "w " + owner + ".usdc",
        owner,
        "mint",
        "system",
        "token",
      ]);
      return "open " + owner + " by " + payer;
    }
    assert.equal(ix.programAddress, LOAN_PROGRAM);
    const [tag, coin] = ix.data!;
    if (tag === 6) return "refund " + list[1].slice(2);
    if (tag === 5) return "pay " + (coin ? "USDC " : "SOL ") + list[1].slice(2);
    return ACTIONS[tag];
  });
}

// ------------------------------------------------------------ addresses and bytes
test("fixed addresses, loan addresses, bumps and USDC accounts equal the guide", async () => {
  assert.deepEqual([LOAN, TREASURY, USDC], [LOAN_PROGRAM, FEES, MINT]);
  for (const k of KINDS) {
    assert.deepEqual([...(await loanPda(MAKER, k.id))], [k.L, k.bump], k.name);
    assert.equal(await ata(k.L), k.U);
  }
  assert.deepEqual(await Promise.all([MAKER, TAKER, OTHER, FEES].map(ata)), [
    MAKER_USDC,
    TAKER_USDC,
    OTHER_USDC,
    FEES_USDC,
  ]);
});

test("the terms block of the guide is reproduced byte for byte", () => {
  assert.equal(
    Buffer.from(termBytes(LEND_USDC.terms)).toString("hex"),
    "01 01 00ca9a3b00000000 00e40b5402000000 80ba953e00000000 008d2700".replaceAll(
      " ",
      "",
    ),
  );
  for (const bad of [-1n, 1n << 32n])
    assert.throws(() => termBytes({ ...LEND_USDC.terms, duration: bad }));
  assert.throws(() => termBytes({ ...LEND_USDC.terms, principal: 1n << 64n }));
});

for (const k of KINDS)
  test(
    "exact call data and account lists of all 7 actions: " + k.name,
    async () => {
      const l: Target = {
        ...target(k),
        borrower: borrowerOf(k),
        lender: lenderOf(k),
      };
      const same = (ix: Instruction, data: string, accounts: string) => {
        assert.equal(ix.programAddress, LOAN_PROGRAM);
        assert.equal(hex(ix), data);
        assert.equal(metas(k, ix), accounts);
      };
      const lender = lenderOf(k) === MAKER ? "maker" : "taker";
      same(
        await createOffer(l),
        k.create,
        "sw maker, w L, w L.usdc, w maker.usdc, system, token",
      );
      same(cancelOffer(l), "01", "s maker, w L");
      same(
        await acceptOffer(l, TAKER),
        k.accept,
        "sw taker, w L, w L.usdc, w taker.usdc, " +
          k.receiving +
          ", system, token",
      );
      // Whoever pays, the data names the borrower.
      for (const [payer, name] of [
        [OTHER, "other"],
        [borrowerOf(k), borrowerOf(k) === MAKER ? "maker" : "taker"],
      ])
        same(
          await repayLoan(l, address(payer)),
          k.repay,
          `sw ${name}, w L, w L.usdc, w ${name}.usdc, system, token`,
        );
      same(claimLoan(l), "04", `s ${lender}, w L`);
      same(await payOut(l, 0, TAKER), "0500", "w L, w taker");
      same(
        await payOut(l, 1, TAKER),
        "0501",
        "w L, w taker.usdc, w L.usdc, token",
      );
      same(refundDeposit(l), "06", "w L, w maker");
      assert.equal(fee(k.terms.principal), k.fee);
      await assert.rejects(createOffer({ ...l, id: l.id ^ 1n }));
      await assert.rejects(repayLoan({ ...l, borrower: undefined }, OTHER));
      assert.throws(() => claimLoan({ ...l, lender: undefined }));
    },
  );

// ------------------------------------------------------------ reading
test("decodeLoan reads every field in every phase of every kind of offer", async () => {
  for (const k of KINDS)
    for (const phase of PHASES) {
      const { loan } = await world(k, phase, { usdcPaid: 1, solOwed: 77n });
      const matched = !["Open", "Cancelled"].includes(phase);
      const over = !["Open", "Active"].includes(phase);
      const maker = { [k.terms.side]: MAKER } as Partial<Loan>;
      assert.deepEqual(loan, {
        address: k.L,
        id: k.id,
        bump: k.bump,
        maker: MAKER,
        phase,
        terms: k.terms,
        // Without a second party the copy of the maker is not a party.
        borrower: matched ? borrowerOf(k) : maker.borrower,
        lender: matched ? lenderOf(k) : maker.lender,
        deadline: matched ? NOW + 1000n : 0n,
        ended: over ? NOW - 5n : 0n,
        solOwed: 77n,
        usdcPaid: true,
        balance: LOAN_RENT + 77n,
      });
    }
});

test("decodeLoan rejects wrong size, owner, phase, flags, bump and address", async () => {
  for (const k of [BORROW_SOL, LEND_USDC]) {
    const { net } = await world(k, "Active");
    const account = net.account(k.L)!;
    const d = Buffer.from(account.data[0], "base64");
    await decodeLoan(k.L, account);
    const refuse = (a: Account | null, at: Address = k.L) =>
      assert.rejects(decodeLoan(at, a));
    await refuse(null);
    for (let size = 0; size < 300; size++)
      if (size !== 129)
        await refuse(raw(Buffer.concat([d, Buffer.alloc(171)], size)));
    for (const owner of [SYSTEM, TOKEN, ATA, MAKER])
      await refuse(raw(d, owner));
    await refuse({ ...account, executable: true });
    await refuse({ ...account, data: [account.data[0], "base58"] });
    // Anybody can make an account of zeros that belongs to the program.
    await refuse(raw(Buffer.alloc(129)));
    for (const [offset, values] of [
      [0, [0, 6, 7, 255]],
      [1, [2, 255]],
      [2, [2, 255]],
      [119, [k.bump - 1, 0]],
      [128, [2, 255]],
    ] as [number, number[]][])
      for (const value of values) {
        const bad = Buffer.from(d);
        bad[offset] = value;
        await refuse(raw(bad));
      }
    // The other side, another maker or another id belong to another address.
    for (const offset of [1, k.terms.side === "borrower" ? 47 : 79, 111]) {
      const bad = Buffer.from(d);
      bad[offset] ^= 1;
      await refuse(raw(bad));
    }
    for (const at of [k.U, LEND_SOL.L, MAKER]) await refuse(account, at);
    await assert.rejects(
      decodeLoan(k.L, { ...account, lamports: Number.MAX_SAFE_INTEGER + 1 }),
    );
  }
  // The phase alone decides, also when both parties are equal.
  for (const phase of [0, 6, 255])
    await assert.rejects(world(LEND_USDC, "Open", { phase }));
  // Open and Cancelled have no second party.
  for (const phase of ["Open", "Cancelled"] as const) {
    await assert.rejects(world(BORROW_SOL, phase, { lender: TAKER }));
    await assert.rejects(world(LEND_SOL, phase, { borrower: TAKER }));
  }
});

test("endOf follows the table of the guide for every phase, side and coin", async () => {
  for (const phase of FINAL)
    for (const [i, k] of KINDS.entries()) {
      const { loan } = await world(k, phase);
      const { sol, usdc } = ENDS[phase][i];
      const at = phase + ", " + k.name;
      assert.deepEqual(endOf(loan, 0), { to: sol[0], amount: sol[1] }, at);
      assert.deepEqual(endOf(loan, 1), { to: usdc[0], amount: usdc[1] }, at);
    }
  for (const phase of ["Open", "Active"] as const)
    for (const k of KINDS)
      for (const coin of [0, 1] as const) {
        const { loan } = await world(k, phase);
        assert.throws(() => endOf(loan, coin), /has not ended/);
      }
});

test("USDC accounts are classified by mint, owner and freeze state", () => {
  const state = (a: Account | null) => tokenState(a, TAKER);
  assert.deepEqual(state(null), { status: "missing", amount: 0n });
  // Somebody sent SOL to the address before the account was created.
  assert.equal(state(raw(Buffer.alloc(0), SYSTEM, 5n)).status, "missing");
  assert.deepEqual(state(usdc(TAKER, 5n)), { status: "ok", amount: 5n });
  assert.deepEqual(state(usdc(TAKER, 5n, 2)), { status: "frozen", amount: 5n });
  assert.equal(state(usdc(OTHER, 5n)).status, "foreign");
  for (const bad of [
    usdc(TAKER, 5n, 0),
    usdc(TAKER, 5n, 3),
    usdc(TAKER, 5n, 1, OTHER),
    { ...usdc(TAKER, 5n), owner: LOAN_PROGRAM },
    { ...usdc(TAKER, 5n), executable: true },
    raw(Buffer.alloc(164), TOKEN),
    raw(Buffer.alloc(0), LOAN_PROGRAM),
  ])
    assert.deepEqual(state(bad), { status: "invalid", amount: 0n });
});

// ------------------------------------------------------------ who may do what
test("roles and actions for every wallet before, at and after the deadline", async () => {
  for (const k of KINDS) {
    const { loan: open } = await world(k, "Open");
    const { loan: active } = await world(k, "Active");
    const [borrower, lender] = [borrowerOf(k), lenderOf(k)];
    const at = active.deadline;
    for (const time of [at - 1n, at, at + 1n]) {
      const late = time >= at;
      assert.deepEqual(eligible(open, MAKER, time), ["cancel"]);
      for (const wallet of [TAKER, OTHER])
        assert.deepEqual(eligible(open, wallet, time), ["accept"]);
      // A late repayment works until the lender claims.
      assert.deepEqual(eligible(active, borrower, time), ["repay"]);
      assert.deepEqual(eligible(active, OTHER, time), ["repay"]);
      assert.deepEqual(eligible(active, lender, time), late ? ["claim"] : []);
      const { loan: self } = await world(k, "Active", {
        borrower: MAKER,
        lender: MAKER,
      });
      assert.deepEqual(roleOf(self, MAKER), ["Borrower", "Lender"]);
      assert.deepEqual(
        eligible(self, MAKER, time),
        late ? ["repay", "claim"] : ["repay"],
      );
      for (const phase of FINAL)
        for (const wallet of [MAKER, TAKER, OTHER])
          assert.deepEqual(
            eligible((await world(k, phase)).loan, wallet, time),
            [],
          );
    }
    assert.deepEqual(roleOf(active, borrower), ["Borrower"]);
    assert.deepEqual(roleOf(active, lender), ["Lender"]);
    assert.deepEqual(roleOf(active, OTHER), []);
    assert.deepEqual(roleOf(active, ""), []);
    // Nobody has borrowed or lent anything in an open or cancelled offer.
    assert.deepEqual(roleOf(open, MAKER), []);
    assert.deepEqual(roleOf((await world(k, "Cancelled")).loan, MAKER), []);
  }
});

test("the exact on-chain deadline decides about a claim, also between review and signature", async () => {
  const { net, rpc, loan } = await world(LEND_USDC, "Active");
  net.time = loan.deadline - 1n;
  await assert.rejects(
    planLoan(rpc, "claim", MAKER, loan),
    /no longer available/,
  );
  net.time = loan.deadline;
  const plan = await planLoan(rpc, "claim", MAKER, loan);
  await revalidatePlan(rpc, plan, MAKER);
  net.time = loan.deadline - 1n;
  await assert.rejects(revalidatePlan(rpc, plan, MAKER), /no longer available/);
});

// ------------------------------------------------------------ plans
const broken: [string, (owner: Address) => Account, RegExp][] = [
  ["frozen", (o) => usdc(o, 10n ** 12n, 2), /frozen/],
  ["given away", () => usdc(OTHER, 10n ** 12n), /belongs to somebody else/],
  ["invalid", (o) => usdc(o, 5n, 1, OTHER), /cannot be read/],
];
const ALL_OPS: Op[] = [
  "create",
  "cancel",
  "accept",
  "repay",
  "claim",
  "finish",
  "payUsdc",
  "paySol",
  "refund",
];

test("create opens the loan's USDC account, then locks exactly the maker's side", async () => {
  for (const k of KINDS) {
    const { net, rpc } = await world(k, "Open");
    net.accounts.delete(k.L);
    net.accounts.delete(k.U);
    const plan = await planLoan(rpc, "create", MAKER, target(k));
    assert.deepEqual(steps(k, plan), ["open L by maker", "create"]);
    assert.equal(plan.stateRent, LOAN_RENT);
    assert.equal(plan.rent, LOAN_RENT + USDC_RENT);
    const { side, coin, collateral, principal } = k.terms;
    const lock =
      side === "borrower"
        ? { coin: (1 - coin) as Asset, amount: collateral }
        : { coin, amount: principal + k.fee };
    assert.deepEqual(makerLocks(k.terms), lock);
    assert.deepEqual(pays("create", k.terms), lock);
    assert.equal(debit(plan), plan.rent + (lock.coin ? 0n : lock.amount));
    await revalidatePlan(rpc, plan, MAKER);

    // SOL that is already there counts towards the deposits.
    net.accounts.set(k.L, raw(Buffer.alloc(0), SYSTEM, 700000n));
    net.accounts.set(k.U, raw(Buffer.alloc(0), SYSTEM, 1000n));
    const funded = await planLoan(rpc, "create", MAKER, target(k));
    assert.equal(funded.stateRent, LOAN_RENT - 700000n);
    assert.equal(funded.rent, LOAN_RENT - 700000n + USDC_RENT - 1000n);
    // Somebody else opened the USDC account before. The step stays, it is idempotent.
    net.accounts.set(k.U, usdc(k.L, 3n));
    const opened = await planLoan(rpc, "create", MAKER, target(k));
    assert.deepEqual(steps(k, opened), ["open L by maker", "create"]);
    assert.equal(opened.rent, LOAN_RENT - 700000n);
    net.accounts.set(k.U, usdc(k.L, 3n, 2));
    await assert.rejects(planLoan(rpc, "create", MAKER, target(k)), /unusable/);
    net.accounts.delete(k.U);

    // The end of the loan can pay USDC to the maker, so its account must work.
    net.accounts.delete(MAKER_USDC);
    assert.equal(
      (await planLoan(rpc, "create", MAKER, target(k))).instructions.length,
      2,
    );
    for (const [name, make, reason] of broken) {
      net.accounts.set(MAKER_USDC, make(MAKER));
      await assert.rejects(
        planLoan(rpc, "create", MAKER, target(k)),
        reason,
        name,
      );
    }
  }
});

test("create refuses another wallet, a used address, wrong terms and a wrong mint", async () => {
  const k = LEND_USDC;
  const { net, rpc } = await world(k, "Cancelled");
  const create = (t = target(k), payer: Address = MAKER) =>
    planLoan(rpc, "create", payer, t);
  await assert.rejects(create(), /occupied/); // an old receipt
  net.accounts.set(k.L, raw(Buffer.alloc(0), TOKEN, 1n));
  await assert.rejects(create(), /occupied/);
  net.accounts.delete(k.L);
  await create();
  await assert.rejects(
    create(target(k), TAKER),
    /wallet that makes this offer/,
  );
  await assert.rejects(create({ ...target(k), id: 8n }));
  for (const change of [
    { principal: 0n },
    { collateral: 0n },
    { repayment: k.terms.principal - 1n },
    { duration: 0n },
    { duration: 365n * 86400n + 1n },
  ])
    await assert.rejects(
      create({ ...target(k), terms: { ...k.terms, ...change } }),
    );
  const mint = Buffer.alloc(82);
  mint[44] = 9;
  mint[45] = 1;
  for (const bad of [
    raw(mint, TOKEN),
    raw(Buffer.alloc(82), TOKEN),
    raw(Buffer.alloc(82), SYSTEM),
  ]) {
    net.accounts.set(MINT, bad);
    await assert.rejects(create(), /USDC mint/);
  }
});

test("cancel is always sent alone, whatever happened to the USDC accounts", async () => {
  for (const k of KINDS)
    for (const damage of [undefined, ...broken]) {
      const { net, rpc, loan } = await world(k, "Open");
      if (damage) {
        net.accounts.set(MAKER_USDC, damage[1](MAKER));
        net.accounts.set(k.U, damage[1](k.L));
      } else net.accounts.delete(MAKER_USDC);
      const plan = await planSafely(rpc, "cancel", MAKER, loan);
      assert.deepEqual(steps(k, plan), ["cancel"]);
      assert.deepEqual(
        [plan.rent, plan.warnings, plan.comfort, plan.payouts, debit(plan)],
        [0n, [], undefined, [], 0n],
      );
      for (const wallet of [TAKER, OTHER])
        await assert.rejects(
          planLoan(rpc, "cancel", wallet, loan),
          /no longer available/,
        );
    }
});

test("accept creates a missing USDC account only for a borrower who receives USDC", async () => {
  for (const k of KINDS) {
    const { net, rpc, loan } = await world(k, "Open");
    const { side, coin, collateral, principal } = k.terms;
    const plan = await planLoan(rpc, "accept", TAKER, loan);
    assert.deepEqual(steps(k, plan), ["accept"]);
    assert.equal(hex(plan.instructions[0]), k.accept);
    const cost =
      side === "borrower"
        ? { coin, amount: principal + k.fee }
        : { coin: (1 - coin) as Asset, amount: collateral };
    assert.deepEqual(takerLocks(k.terms), cost);
    assert.deepEqual(pays("accept", k.terms), cost);
    assert.equal(plan.rent, 0n);
    assert.equal(debit(plan), cost.coin ? 0n : cost.amount);

    const borrower = borrowerOf(k) === MAKER ? "maker" : "taker";
    net.accounts.delete(MAKER_USDC);
    net.accounts.delete(TAKER_USDC);
    const fresh = await planLoan(rpc, "accept", TAKER, loan);
    assert.deepEqual(
      steps(k, fresh),
      coin ? ["open " + borrower + " by taker", "accept"] : ["accept"],
    );
    assert.equal(fresh.rent, coin ? USDC_RENT : 0n);
    await assert.rejects(
      planLoan(rpc, "accept", MAKER, loan),
      /no longer available/,
    );
  }
});

test("accept stops for every broken USDC account that the loan will need", async () => {
  for (const k of KINDS)
    for (const [name, make, reason] of broken) {
      const attempt = async (key: Address, owner: Address) => {
        const { net, rpc, loan } = await world(k, "Open");
        net.accounts.set(key, make(owner));
        return planLoan(rpc, "accept", TAKER, loan);
      };
      const at = name + ", " + k.name;
      await assert.rejects(attempt(TAKER_USDC, TAKER), reason, at);
      await assert.rejects(attempt(k.U, k.L), reason, at);
      if (k.terms.coin) {
        if (borrowerOf(k) === MAKER)
          await assert.rejects(attempt(MAKER_USDC, MAKER), reason, at);
        await assert.rejects(attempt(FEES_USDC, FEES), /fee account/, at);
      } else {
        // SOL goes to the wallets themselves.
        await attempt(FEES_USDC, FEES);
        await attempt(MAKER_USDC, MAKER);
      }
    }
  for (const k of KINDS) {
    const { net, rpc, loan } = await world(k, "Open");
    net.accounts.delete(FEES_USDC);
    if (k.terms.coin)
      await assert.rejects(planLoan(rpc, "accept", TAKER, loan), /fee account/);
    else await planLoan(rpc, "accept", TAKER, loan);
    net.accounts.set(FEES_USDC, usdc(FEES));
    net.accounts.delete(k.U);
    await assert.rejects(planLoan(rpc, "accept", TAKER, loan), /is missing/);
  }
});

test("repay returns the collateral to the borrower and never pays the lender", async () => {
  for (const k of KINDS) {
    const borrower = borrowerOf(k) === MAKER ? "maker" : "taker";
    for (const payer of [borrowerOf(k), OTHER]) {
      const { net, rpc, loan } = await world(k, "Active");
      // Also after the deadline.
      net.time = loan.deadline + 5n;
      const plan = await planLoan(rpc, "repay", payer, loan);
      const pay = k.terms.coin
        ? "pay SOL " + borrower
        : "pay USDC " + borrower + ".usdc";
      assert.deepEqual(steps(k, plan), ["repay", pay]);
      assert.equal(hex(plan.instructions[0]), k.repay);
      assert.deepEqual(pays("repay", k.terms), {
        coin: k.terms.coin,
        amount: k.terms.repayment,
      });
      assert.equal(debit(plan), k.terms.coin ? 0n : k.terms.repayment);
      assert.deepEqual(plan.comfort, {
        coin: 1 - k.terms.coin,
        to: borrowerOf(k),
      });
      const alone = await planLoan(rpc, "repay", payer, loan, true);
      assert.deepEqual(steps(k, alone), ["repay"]);
      assert.equal(alone.comfort, undefined);
      // The lender's own account cannot stop a repayment.
      const lenderUsdc = lenderOf(k) === MAKER ? MAKER_USDC : TAKER_USDC;
      for (const [, make] of broken) {
        net.accounts.set(lenderUsdc, make(lenderOf(k)));
        const again = await planLoan(rpc, "repay", payer, loan);
        assert.deepEqual(steps(k, again), ["repay", pay]);
        assert.deepEqual(again.warnings, []);
      }
    }
    const { rpc, loan } = await world(k, "Active");
    await assert.rejects(
      planLoan(rpc, "repay", lenderOf(k), loan),
      /no longer available/,
    );
  }
});

test("a repayment with USDC collateral opens a missing account and warns about a broken one", async () => {
  for (const k of [BORROW_SOL, LEND_SOL]) {
    const { net, rpc, loan } = await world(k, "Active");
    const borrower = borrowerOf(k) === MAKER ? "maker" : "taker";
    const borrowerUsdc = borrowerOf(k) === MAKER ? MAKER_USDC : TAKER_USDC;
    net.accounts.delete(borrowerUsdc);
    const plan = await planLoan(rpc, "repay", OTHER, loan);
    assert.deepEqual(steps(k, plan), [
      "repay",
      "open " + borrower + " by other",
      "pay USDC " + borrower + ".usdc",
    ]);
    assert.equal(plan.rent, USDC_RENT);
    assert.equal(debit(plan), USDC_RENT + k.terms.repayment);
    const warned = async (reason: RegExp) => {
      const p = await planLoan(rpc, "repay", OTHER, loan);
      assert.deepEqual(steps(k, p), ["repay"]);
      assert.equal(p.rent, 0n);
      assert.equal(p.warnings.length, 1);
      assert.match(p.warnings[0], reason);
      assert.match(p.warnings[0], /You can still repay.*possibly for ever/);
      assert(loanSummary(p).note.startsWith(p.warnings[0]));
    };
    for (const [, make, reason] of broken) {
      net.accounts.set(borrowerUsdc, make(borrowerOf(k)));
      await warned(reason);
    }
    net.accounts.set(borrowerUsdc, usdc(borrowerOf(k)));
    for (const [, make, reason] of broken) {
      net.accounts.set(k.U, make(k.L));
      await warned(reason);
    }
    net.accounts.delete(k.U);
    await warned(/is missing/);
  }
});

test("a USDC repayment is refused while the loan's own USDC account does not work", async () => {
  for (const k of [BORROW_USDC, LEND_USDC]) {
    const { net, rpc, loan } = await world(k, "Active");
    for (const [, make, reason] of broken) {
      net.accounts.set(k.U, make(k.L));
      await assert.rejects(planLoan(rpc, "repay", OTHER, loan), reason);
    }
    net.accounts.delete(k.U);
    await assert.rejects(planLoan(rpc, "repay", OTHER, loan), /is missing/);
    put(net, k, "Active");
    // The borrower's USDC account does not matter: its collateral is SOL.
    net.accounts.set(
      borrowerOf(k) === MAKER ? MAKER_USDC : TAKER_USDC,
      usdc(OTHER),
    );
    const plan = await planLoan(rpc, "repay", OTHER, loan);
    assert.equal(plan.instructions.length, 2);
    assert.deepEqual(plan.warnings, []);
  }
});

test("claim pays the lender only, and works alone when the USDC cannot move", async () => {
  for (const k of KINDS) {
    const { net, rpc, loan } = await world(k, "Active");
    net.time = loan.deadline;
    const lender = lenderOf(k) === MAKER ? "maker" : "taker";
    const lenderUsdc = lenderOf(k) === MAKER ? MAKER_USDC : TAKER_USDC;
    const borrowerUsdc = borrowerOf(k) === MAKER ? MAKER_USDC : TAKER_USDC;
    const claim = (alone = false) =>
      planLoan(rpc, "claim", lenderOf(k), loan, alone);
    const pay = k.terms.coin
      ? "pay SOL " + lender
      : "pay USDC " + lender + ".usdc";
    net.accounts.set(borrowerUsdc, usdc(OTHER, 0n, 2)); // does not matter
    assert.deepEqual(steps(k, await claim()), ["claim", pay]);
    assert.deepEqual(steps(k, await claim(true)), ["claim"]);
    for (const wallet of [borrowerOf(k), OTHER])
      await assert.rejects(
        planLoan(rpc, "claim", wallet, loan),
        /no longer available/,
      );
    net.accounts.delete(lenderUsdc);
    const fresh = await claim();
    assert.deepEqual(
      steps(k, fresh),
      k.terms.coin
        ? ["claim", pay]
        : ["claim", `open ${lender} by ${lender}`, pay],
    );
    assert.equal(fresh.rent, k.terms.coin ? 0n : USDC_RENT);
    for (const [, make] of broken)
      for (const [key, owner] of [
        [lenderUsdc, lenderOf(k)],
        [k.U, k.L],
      ]) {
        const before = net.accounts.get(key);
        net.accounts.set(key, make(address(owner)));
        const plan = await claim();
        assert.deepEqual(
          steps(k, plan),
          k.terms.coin ? ["claim", pay] : ["claim"],
        );
        assert.equal(plan.warnings.length, k.terms.coin ? 0 : 1);
        if (before) net.accounts.set(key, before);
        else net.accounts.delete(key);
      }
  }
});

test("repay and claim fall back to the action alone when the payout does not work", async () => {
  for (const k of KINDS)
    for (const op of ["repay", "claim"] as const) {
      const { net, rpc, loan } = await world(k, "Active");
      if (op === "claim") net.time = loan.deadline;
      const payer = op === "claim" ? lenderOf(k) : borrowerOf(k);
      const both = await planSafely(rpc, op, payer, loan);
      assert.equal(both.instructions.length, 2);
      assert.equal(both.alone, false);
      net.simulation = (n) =>
        n > 1 ? { InstructionError: [1, { Custom: 17 }] } : null;
      const plan = await planSafely(rpc, op, payer, loan);
      assert.deepEqual(steps(k, plan), [op]);
      assert.equal(plan.alone, true);
      // The reviewed plan stays the short one until the signature.
      await revalidatePlan(rpc, plan, payer);
      await simulateLoan(rpc, plan, 0);
      net.simulation = () => null;
      // The caller knows that the payout failed before.
      assert.deepEqual(steps(k, await planSafely(rpc, op, payer, loan, true)), [
        op,
      ]);
    }
});

test("finish sends USDC, SOL and refund in this order, to the owners in the table", async () => {
  for (const phase of FINAL)
    for (const [i, k] of KINDS.entries()) {
      const { net, rpc, loan } = await world(k, phase);
      const { sol, usdc: coins } = ENDS[phase][i];
      const name = namer(k);
      const expected = [
        `pay USDC ${name(coins[0])}.usdc`,
        ...(sol[1] ? [`pay SOL ${name(sol[0])}`] : []),
        "refund maker",
      ];
      const plan = await planLoan(rpc, "finish", OTHER, loan);
      assert.deepEqual(steps(k, plan), expected, phase + ", " + k.name);
      assert.deepEqual(
        plan.payouts.map((p) => [p.op, p.coin, p.amount, p.to]),
        [
          ["payUsdc", 1, coins[1], coins[0]],
          ...(sol[1] ? [["paySol", 0, sol[1], sol[0]]] : []),
          // The deposit of the USDC account. The receipt keeps its own.
          ["refund", 0, USDC_RENT, MAKER],
        ],
      );
      assert.equal(debit(plan), 0n);
      // Only a receiver who really gets USDC needs an account.
      net.accounts.delete(MAKER_USDC);
      net.accounts.delete(TAKER_USDC);
      const fresh = await planLoan(rpc, "finish", OTHER, loan);
      assert.deepEqual(steps(k, fresh), [
        ...(coins[1] ? [`open ${name(coins[0])} by other`] : []),
        ...expected,
      ]);
      assert.equal(fresh.rent, coins[1] ? USDC_RENT : 0n);
    }
});

test("each payout can be sent alone and the refund only after both", async () => {
  const k = LEND_USDC;
  const { net, rpc, loan, read } = await world(k, "Repaid");
  const one = async (op: Op) =>
    steps(k, await planLoan(rpc, op, OTHER, await read()));
  assert.deepEqual(await one("payUsdc"), ["pay USDC maker.usdc"]);
  assert.deepEqual(await one("paySol"), ["pay SOL taker"]);
  await assert.rejects(
    one("refund"),
    /after everything else has left the loan/,
  );
  put(net, k, "Repaid", { usdcPaid: 1 });
  net.accounts.delete(k.U);
  await assert.rejects(one("payUsdc"), /Nothing is left/);
  await assert.rejects(
    one("refund"),
    /after everything else has left the loan/,
  );
  put(net, k, "Repaid", { solOwed: 0n });
  await assert.rejects(one("paySol"), /Nothing is left/);
  await assert.rejects(
    one("refund"),
    /after everything else has left the loan/,
  );
  // Everything is paid. The closed USDC account left its deposit in the loan.
  put(net, k, "Repaid", { solOwed: 0n, usdcPaid: 1 });
  net.accounts.delete(k.U);
  net.accounts.get(k.L)!.lamports += Number(USDC_RENT);
  assert.deepEqual(await one("refund"), ["refund maker"]);
  assert.deepEqual(await one("finish"), ["refund maker"]);
  net.accounts.get(k.L)!.lamports = Number(LOAN_RENT);
  for (const op of ["finish", "refund", "payUsdc", "paySol"] as const)
    await assert.rejects(one(op), /Nothing is left/);
  assert.deepEqual(
    await outstanding(rpc, await read(), (await readLoan(rpc, k.L)).custody),
    {
      items: [],
      blocked: {},
      createFor: undefined,
      createCost: 0n,
      receiver: undefined,
    },
  );
  for (const phase of ["Open", "Active"] as const) {
    put(net, k, phase);
    for (const op of ["finish", "refund", "payUsdc", "paySol"] as const)
      await assert.rejects(one(op), /has not ended/);
  }
  assert.equal(loan.phase, "Repaid");
});

test("a broken USDC account holds up only its own payout and the refund", async () => {
  for (const [i, k] of KINDS.entries()) {
    const { sol, usdc: coins } = ENDS.Repaid[i];
    const receiverUsdc = coins[0] === MAKER ? MAKER_USDC : TAKER_USDC;
    for (const [, make, reason] of broken)
      for (const [key, owner] of [
        [receiverUsdc, coins[0]],
        [k.U, k.L],
      ]) {
        const { net, rpc, loan } = await world(k, "Repaid");
        net.accounts.set(key, make(address(owner)));
        const plan = await planLoan(rpc, "finish", OTHER, loan);
        assert.deepEqual(steps(k, plan), ["pay SOL " + namer(k)(sol[0])]);
        const { blocked } = await outstanding(
          rpc,
          loan,
          (await readLoan(rpc, k.L)).custody,
        );
        assert.match(blocked.payUsdc!, reason);
        assert(blocked.refund && !blocked.paySol);
        await assert.rejects(planLoan(rpc, "payUsdc", OTHER, loan));
      }
  }
});

test("dust in a loan that owes no USDC goes to the named receiver, an empty account needs none", async () => {
  // USDC borrowed and not repaid: nothing is owed to the borrower.
  const k = LEND_USDC;
  const { net, rpc, loan } = await world(k, "Defaulted");
  const finish = async () =>
    steps(k, await planLoan(rpc, "finish", OTHER, loan));
  const rest = ["pay SOL maker", "refund maker"];
  for (const account of [undefined, ...broken.map(([, make]) => make(TAKER))]) {
    if (account) net.accounts.set(TAKER_USDC, account);
    else net.accounts.delete(TAKER_USDC);
    // An empty account can be closed without any working receiver.
    net.accounts.set(k.U, usdc(k.L));
    assert.deepEqual(await finish(), ["pay USDC taker.usdc", ...rest]);
    net.accounts.set(k.U, usdc(k.L, 1n));
    assert.deepEqual(
      await finish(),
      account
        ? ["pay SOL maker"]
        : ["open taker by other", "pay USDC taker.usdc", ...rest],
    );
  }
});

test("USDC that arrives after the payout is paid again, to the same person", async () => {
  for (const [i, k] of KINDS.entries()) {
    const to = ENDS.Repaid[i].usdc[0];
    const { net, rpc, loan } = await world(k, "Repaid", {
      usdcPaid: 1,
      solOwed: 0n,
    });
    const state = async () =>
      outstanding(rpc, loan, (await readLoan(rpc, k.L)).custody);
    assert.deepEqual((await state()).items, []);
    net.accounts.set(k.U, usdc(k.L, 9n));
    assert.deepEqual((await state()).items, [
      { op: "payUsdc", coin: 1, amount: 9n, to },
      { op: "refund", coin: 0, amount: USDC_RENT, to: MAKER },
    ]);
    assert.deepEqual(steps(k, await planLoan(rpc, "finish", OTHER, loan)), [
      `pay USDC ${namer(k)(to)}.usdc`,
      "refund maker",
    ]);
  }
});

test("a refund that the program already allows does not wait for late USDC", async () => {
  // usdc_paid stays 1. Late USDC for a frozen receiver cannot hold up the maker's deposit.
  const k = LEND_USDC;
  const { net, rpc, loan, read } = await world(k, "Defaulted", {
    usdcPaid: 1,
    solOwed: 0n,
  });
  assert.equal(loan.usdcPaid, true);
  net.accounts.get(k.L)!.lamports += Number(USDC_RENT);
  net.accounts.set(k.U, usdc(k.L, 1n));
  net.accounts.set(TAKER_USDC, usdc(TAKER, 0n, 2));
  const plan = await planLoan(rpc, "finish", OTHER, await read());
  assert.deepEqual(steps(k, plan), ["refund maker"]);
  assert.deepEqual(
    plan.payouts.map((p) => p.amount),
    [USDC_RENT],
  );
});

test("the refund is what lies above the receipt's deposit and the SOL that is owed", async () => {
  const k = LEND_USDC;
  const { net, rpc, loan, read } = await world(k, "Repaid");
  const refund = async () => {
    const { loan, custody } = await readLoan(rpc, k.L);
    return (await outstanding(rpc, loan, custody)).items.find(
      (i) => i.op === "refund",
    )?.amount;
  };
  assert.equal(await refund(), USDC_RENT);
  net.accounts.get(k.L)!.lamports += 123; // sent by mistake
  assert.equal(await refund(), USDC_RENT + 123n);
  // After a rent rise less comes back, and never a negative amount.
  net.accounts.get(k.L)!.lamports -= Number(USDC_RENT) + 122;
  assert.equal(await refund(), 1n);
  net.accounts.get(k.L)!.lamports -= 1;
  assert.equal(await refund(), undefined);
  net.accounts.get(k.L)!.lamports -= 1;
  assert.equal(await refund(), undefined);
  assert.equal((await read()).solOwed, loan.solOwed);
  // A missing USDC account before its payout cannot be explained by the program's rules.
  net.accounts.delete(k.U);
  const state = await readLoan(rpc, k.L);
  const { items, blocked } = await outstanding(rpc, state.loan, state.custody);
  assert.deepEqual(
    items.map((i) => i.op),
    ["paySol"],
  );
  assert.match(blocked.refund!, /missing/);
});

test("no plan works in a phase where the program refuses it", async () => {
  const allowed: Record<Phase, Op[]> = {
    Open: ["cancel", "accept"],
    Active: ["repay", "claim"],
    Repaid: ["finish", "payUsdc", "paySol"],
    Defaulted: ["finish", "payUsdc", "paySol"],
    Cancelled: ["finish", "payUsdc"],
  };
  const k = LEND_USDC;
  for (const phase of PHASES)
    for (const op of ALL_OPS) {
      const { net, rpc, loan } = await world(k, phase);
      net.time = NOW + 1000n;
      const wallet = ["cancel", "claim", "create"].includes(op) ? MAKER : TAKER;
      const attempt = planLoan(rpc, op, wallet, loan);
      if (allowed[phase].includes(op)) await attempt;
      else await assert.rejects(attempt, Error, phase + " " + op);
    }
  // An offer that only exists in this browser can only be created.
  const { rpc } = await world(k, "Open");
  await assert.rejects(
    planLoan(rpc, "accept", TAKER, target(k)),
    /Open the loan first/,
  );
});

// ------------------------------------------------------------ changes before the signature
test("changed terms, parties, phase or deadline need a new review", async () => {
  const { loan } = await world(LEND_USDC, "Active");
  unchanged(loan, structuredClone(loan));
  unchanged(target(LEND_USDC), loan);
  for (const change of [
    { side: "borrower" as const },
    { coin: 0 as const },
    { principal: 1n },
    { collateral: 1n },
    { repayment: 1n },
    { duration: 1n },
  ])
    for (const before of [loan, target(LEND_USDC)])
      assert.throws(
        () =>
          unchanged(before, { ...loan, terms: { ...loan.terms, ...change } }),
        /Loan changed/,
      );
  for (const change of [
    { address: BORROW_SOL.L },
    { id: 1n },
    { maker: OTHER },
    { phase: "Repaid" as const },
    { borrower: OTHER },
    { lender: OTHER },
    { deadline: loan.deadline + 1n },
  ])
    assert.throws(
      () => unchanged(loan, { ...loan, ...change }),
      /Loan changed/,
    );
});

test("an unchanged plan passes the check before the signature, for every action", async () => {
  const cases: [Phase, Op, Address][] = [
    ["Open", "cancel", MAKER],
    ["Open", "accept", TAKER],
    ["Active", "repay", OTHER],
    ["Active", "claim", MAKER],
    ["Repaid", "finish", OTHER],
    ["Repaid", "payUsdc", OTHER],
    ["Repaid", "paySol", OTHER],
  ];
  for (const [phase, op, wallet] of cases) {
    const { net, rpc, loan } = await world(LEND_USDC, phase);
    if (op === "claim") net.time = loan.deadline;
    const plan = await planLoan(rpc, op, wallet, loan);
    await revalidatePlan(rpc, plan, wallet);
    await assert.rejects(
      revalidatePlan(rpc, plan, wallet === OTHER ? TAKER : OTHER),
      /Wallet changed/,
    );
    // Any change of what was reviewed is found, not only of the loan.
    const [ix] = plan.instructions;
    for (const other of [
      { ...ix, programAddress: TOKEN },
      { ...ix, data: Uint8Array.of(...ix.data!, 0) },
      { ...ix, data: ix.data!.map((b) => b ^ 1) },
      { ...ix, accounts: ix.accounts!.slice(1) },
      {
        ...ix,
        accounts: ix.accounts!.map((a) => ({ ...a, address: OTHER })),
      },
      { ...ix, accounts: ix.accounts!.map((a) => ({ ...a, role: 0 })) },
    ])
      await assert.rejects(
        revalidatePlan(
          rpc,
          {
            ...plan,
            instructions: [other as Instruction, ...plan.instructions.slice(1)],
          },
          wallet,
        ),
        /Transaction changed/,
      );
    await assert.rejects(
      revalidatePlan(
        rpc,
        { ...plan, instructions: [...plan.instructions, ix] },
        wallet,
      ),
      /Transaction changed/,
    );
  }
});

test("what others do between review and signature is always noticed", async () => {
  type Change = [
    Kind,
    Phase,
    Op,
    Address,
    (net: Devnet, k: Kind) => void,
    RegExp,
  ];
  const loanChanged = /Loan changed/,
    amounts = /amount, account or deposit changed/;
  const changes: Change[] = [
    // Somebody else was faster.
    [
      LEND_USDC,
      "Open",
      "accept",
      TAKER,
      (n, k) => put(n, k, "Active", { borrower: OTHER }),
      loanChanged,
    ],
    [
      LEND_USDC,
      "Open",
      "accept",
      TAKER,
      (n, k) => put(n, k, "Cancelled"),
      loanChanged,
    ],
    [
      LEND_USDC,
      "Open",
      "cancel",
      MAKER,
      (n, k) => put(n, k, "Active"),
      loanChanged,
    ],
    [
      LEND_USDC,
      "Active",
      "repay",
      TAKER,
      (n, k) => put(n, k, "Repaid"),
      loanChanged,
    ],
    [
      LEND_USDC,
      "Active",
      "repay",
      TAKER,
      (n, k) => put(n, k, "Defaulted"),
      loanChanged,
    ],
    [
      LEND_USDC,
      "Active",
      "repay",
      TAKER,
      (n) => n.accounts.delete(LEND_USDC.L),
      /No loan/,
    ],
    // An account is missing, broken or repaired now.
    [
      LEND_USDC,
      "Open",
      "accept",
      TAKER,
      (n) => n.accounts.delete(TAKER_USDC),
      amounts,
    ],
    [
      BORROW_USDC,
      "Open",
      "accept",
      TAKER,
      (n) => n.accounts.set(MAKER_USDC, usdc(OTHER)),
      /somebody else/,
    ],
    [
      LEND_USDC,
      "Open",
      "accept",
      TAKER,
      (n, k) => n.accounts.set(k.U, usdc(k.L, 1n, 2)),
      /frozen/,
    ],
    [
      LEND_SOL,
      "Active",
      "repay",
      OTHER,
      (n) => n.accounts.delete(TAKER_USDC),
      amounts,
    ],
    [
      LEND_SOL,
      "Active",
      "repay",
      OTHER,
      (n) => n.accounts.set(TAKER_USDC, usdc(TAKER, 0n, 2)),
      amounts,
    ],
    // A payout was made, or coins arrived.
    [
      LEND_USDC,
      "Repaid",
      "finish",
      OTHER,
      (n, k) => put(n, k, "Repaid", { solOwed: 0n }),
      amounts,
    ],
    [
      LEND_USDC,
      "Repaid",
      "finish",
      OTHER,
      (n, k) => n.accounts.set(k.U, usdc(k.L, 5n)),
      amounts,
    ],
    [
      LEND_USDC,
      "Repaid",
      "finish",
      OTHER,
      (n, k) => {
        n.accounts.get(k.L)!.lamports -= 1;
      },
      amounts,
    ],
    [
      LEND_USDC,
      "Repaid",
      "finish",
      OTHER,
      (n) => n.accounts.delete(MAKER_USDC),
      amounts,
    ],
    [
      LEND_USDC,
      "Repaid",
      "finish",
      OTHER,
      (n) => n.accounts.set(MAKER_USDC, usdc(MAKER, 0n, 2)),
      amounts,
    ],
  ];
  for (const [k, phase, op, wallet, change, reason] of changes) {
    const { net, rpc, loan } = await world(k, phase);
    const plan = await planLoan(rpc, op, wallet, loan);
    await revalidatePlan(rpc, plan, wallet);
    change(net, k);
    await assert.rejects(
      revalidatePlan(rpc, plan, wallet),
      reason,
      op + " " + change,
    );
  }
  // A new offer whose address was taken, or whose deposit was partly paid by somebody.
  const { net, rpc } = await world(LEND_USDC, "Open");
  const receipt = net.accounts.get(LEND_USDC.L)!;
  net.accounts.delete(LEND_USDC.L);
  net.accounts.delete(LEND_USDC.U);
  const plan = await planLoan(rpc, "create", MAKER, target(LEND_USDC));
  net.accounts.set(LEND_USDC.L, raw(Buffer.alloc(0), SYSTEM, 1n));
  await revalidatePlan(rpc, plan, MAKER);
  // The other way round the maker would pay more than was reviewed.
  const cheap = await planLoan(rpc, "create", MAKER, target(LEND_USDC));
  assert.equal(cheap.rent, plan.rent - 1n);
  net.accounts.delete(LEND_USDC.L);
  await assert.rejects(revalidatePlan(rpc, cheap, MAKER), amounts);
  net.accounts.set(LEND_USDC.L, receipt);
  await assert.rejects(revalidatePlan(rpc, plan, MAKER), /occupied/);
});

test("the loan, its USDC account and the clock are read in one request", async () => {
  const { net, rpc } = await world(LEND_USDC, "Active");
  net.calls = [];
  const { loan, now, custody } = await readLoan(rpc, LEND_USDC.L);
  const reads = net.calls.filter((c) => c.method === "getMultipleAccounts");
  assert.deepEqual(
    reads.map((c) => c.params[0]),
    [[LEND_USDC.L, CLOCK, LEND_USDC.U]],
  );
  assert.equal(now, NOW);
  assert.equal(loan.phase, "Active");
  assert.deepEqual(custody, { status: "ok", amount: 0n, lamports: USDC_RENT });
  const answer = net.answer.bind(net);
  net.answer = (method, params) =>
    method === "getGenesisHash" ? "another network" : answer(method, params);
  await assert.rejects(readLoan(rpc, LEND_USDC.L), /not Solana devnet/);
  await assert.rejects(discover(rpc), /not Solana devnet/);
  net.answer = answer;
  net.accounts.delete(LOAN_PROGRAM);
  await assert.rejects(readLoan(rpc, LEND_USDC.L), /not deployed/);
});

test("a stale answer never touches the page after the wallet or page changed", async () => {
  const { rpc } = await world(LEND_USDC, "Active");
  // There is no document here, so any attempt to render throws.
  const screen = (fresh: boolean) =>
    ({ rpc, wallet: MAKER, fresh: () => fresh }) as unknown as Screen;
  await refreshLoanDetail(screen(false), LEND_USDC.L);
  await assert.rejects(
    refreshLoanDetail(screen(true), LEND_USDC.L),
    /document is not defined/,
  );
});

// Just enough of a page to draw a loan on.
class Part {
  children: any[] = [];
  own = "";
  dataset = {};
  classList = { toggle() {}, add() {}, remove() {} };
  onclick: () => void = () => {};
  constructor(readonly tag: string) {}
  append(...parts: any[]) {
    this.children.push(...parts);
  }
  replaceChildren(...parts: any[]) {
    this.children = parts;
  }
  setAttribute() {}
  set textContent(value: string) {
    this.own = value;
    this.children = [];
  }
  get textContent(): string {
    return [this.own, ...this.children.map((c) => c.textContent)].join(" ");
  }
  buttons(): Part[] {
    return this.children.flatMap((c) =>
      c.tag === "button" ? [c] : (c.buttons?.() ?? []),
    );
  }
}
function page(t: TestContext, rpc: DevnetRpc, wallet: string) {
  const parts = new Map<string, Part>();
  const make = (tag: string) => new Part(tag);
  Object.assign(globalThis, {
    document: {
      createElement: make,
      createTextNode: (textContent: string) => ({ textContent }),
      getElementById(id: string) {
        if (!parts.has(id)) parts.set(id, make("div"));
        return parts.get(id);
      },
    },
  });
  t.after(() => Reflect.deleteProperty(globalThis, "document"));
  let plan: Plan | undefined;
  let job: Promise<unknown> | undefined;
  const screen = {
    rpc,
    wallet,
    fresh: () => true,
    rows() {},
    connect() {},
    clock: { watch() {} },
    run: (work: () => Promise<unknown>) => (job = work()),
    review: async (p: Plan) => (plan = p),
  } as unknown as Screen;
  return {
    async draw(key: Address) {
      parts.clear();
      await refreshLoanDetail(screen, key);
      return parts.get("maintenance")!;
    },
    async press(part: Part) {
      plan = undefined;
      part.onclick();
      await job;
      return plan as unknown as Plan;
    },
  };
}

test("every wallet can withdraw its own funds and is never asked for anything else", async (t) => {
  const changes: [string, (net: Devnet, k: Kind) => void][] = [
    ["nothing", () => {}],
    ["the maker has no USDC account", (n) => n.accounts.delete(MAKER_USDC)],
    ["the taker has no USDC account", (n) => n.accounts.delete(TAKER_USDC)],
    [
      "the USDC account of the taker is frozen",
      (n) => n.accounts.set(TAKER_USDC, usdc(TAKER, 0n, 2)),
    ],
    [
      "mistaken USDC",
      (n, k) => {
        const old = n.accounts.get(k.U);
        const inside = old ? tokenState(old, k.L).amount : 0n;
        n.accounts.set(k.U, usdc(k.L, inside + 1n));
      },
    ],
    [
      "mistaken SOL, and the taker has no USDC account",
      (n, k) => {
        n.accounts.get(k.L)!.lamports += 1e9;
        n.accounts.delete(TAKER_USDC);
      },
    ],
  ];
  const paid = [
    {},
    { solOwed: 0n },
    { usdcPaid: 1 },
    { solOwed: 0n, usdcPaid: 1 },
  ];
  let paidForOther = 0;
  for (const phase of FINAL)
    for (const k of KINDS)
      for (const [change, apply] of changes)
        for (const sent of paid)
          for (const wallet of [MAKER, TAKER, OTHER, ""]) {
            const { net, rpc, read } = await world(k, phase, sent);
            for (const owner of [MAKER, TAKER])
              net.accounts.set(owner, raw(Buffer.alloc(0), SYSTEM, 10n ** 9n));
            apply(net, k);
            const at = [phase, k.name, change, Object.keys(sent), wallet].join(
              ", ",
            );
            const { draw, press } = page(t, rpc, wallet);
            const box = await draw(k.L);
            const words = box.textContent;
            const { loan, custody } = await readLoan(rpc, k.L);
            const { items, blocked, createCost } = await outstanding(
              rpc,
              loan,
              custody,
            );
            const real = items.filter((i) => i.amount);
            const mine = real.filter((i) => i.to === wallet);
            const buttons = box
              .buttons()
              .filter((b) => b.textContent.trim() !== "Connect wallet");
            assert.equal(
              /Everything is paid out/.test(words),
              !real.length,
              at,
            );
            if (!mine.length) assert.equal(buttons.length, 0, at);
            const reached = new Set<Op>();
            for (const b of buttons) {
              const label = b.textContent.trim();
              const plan = await press(b);
              const own = plan.payouts.filter(
                (p) => p.to === wallet && p.amount,
              );
              assert(own.length, at);
              for (const p of own) reached.add(p.op);
              const { title, note } = loanSummary(plan);
              if (!label.startsWith("Withdraw only"))
                assert.equal(title, label, at);
              assert.doesNotMatch(title, /(\b\w+\b).* and \1/, at);
              // Paying for the account of somebody else is only offered when it is worth it.
              if (plan.paysFor) {
                paidForOther++;
                const deposit = own.find((p) => p.op === "refund")!;
                assert(deposit.amount > createCost, at);
                assert.match(words, /you also pay .* for a USDC account/, at);
                assert.match(note, /You also pay for a USDC account/, at);
              }
            }
            for (const { op } of mine)
              if (!blocked[op] && !reached.has(op)) {
                assert.equal(op, "refund", at);
                assert.match(words, /Your deposit comes back when/, at);
              }
            if (!wallet) continue;
            // The list cannot see mistaken USDC or broken accounts.
            if (!["nothing", "the maker has no USDC account"].includes(change))
              continue;
            const row = loanRow(await read(), wallet, NOW, true, LOAN_RENT);
            const hint = /Your funds are ready/.test(row.textContent!)
              ? "funds"
              : /withdraw your deposit/.test(row.textContent!)
                ? "deposit"
                : "";
            const funds = mine.some((i) => i.op !== "refund");
            const others = real.some((i) => i.to !== wallet);
            assert.equal(
              hint,
              funds ? "funds" : mine.length && !others ? "deposit" : "",
              at,
            );
          }
  assert(paidForOther);
});

test("a wallet does not pay for an account that disappeared after the page was drawn", async (t) => {
  const { net, rpc } = await world(BORROW_USDC, "Repaid");
  const { draw, press } = page(t, rpc, MAKER);
  const [button] = (await draw(BORROW_USDC.L)).buttons();
  assert.equal(button.textContent.trim(), "Withdraw collateral and deposit");
  assert.equal((await press(button)).paysFor, undefined);
  net.accounts.delete(TAKER_USDC);
  await assert.rejects(press(button), /The loan changed/);
});

// ------------------------------------------------------------ finding loans
test("discovery asks both servers with exact filters and returns only fitting loans", async () => {
  const net = new Devnet();
  put(net, BORROW_SOL, "Open");
  put(net, BORROW_USDC, "Active");
  put(net, LEND_SOL, "Cancelled");
  put(net, LEND_USDC, "Repaid", { borrower: OTHER });
  const second = new Devnet();
  const rpc = net.rpc(second);
  const found = async (wallet?: Address) =>
    (await discover(rpc, wallet)).loans.map((l) => l.address).sort();
  assert.deepEqual(await found(), [BORROW_SOL.L]);
  for (const n of [net, second])
    assert.deepEqual(
      n.calls
        .filter((c) => c.method === "getProgramAccounts")
        .map((c) => c.params),
      [
        [
          LOAN_PROGRAM,
          {
            commitment: "confirmed",
            encoding: "base64",
            filters: [{ dataSize: 129 }, { memcmp: { offset: 0, bytes: "2" } }],
          },
        ],
      ],
    );
  net.calls = [];
  assert.deepEqual(await found(MAKER), KINDS.map((k) => k.L).sort());
  assert.deepEqual(
    net.calls
      .filter((c) => c.method === "getProgramAccounts")
      .map((c) => c.params[1].filters),
    [47, 79].map((offset) => [
      { dataSize: 129 },
      { memcmp: { offset, bytes: MAKER } },
    ]),
  );
  assert.deepEqual(await found(TAKER), [BORROW_USDC.L]);
  assert.deepEqual(await found(OTHER), [LEND_USDC.L]);
  assert.deepEqual(await found(FEES), []);
  assert.equal((await discover(rpc)).now, NOW);
});

test("one server that misses loans or fails hides nothing, two failures are reported", async () => {
  const net = new Devnet(),
    second = new Devnet();
  put(net, BORROW_SOL, "Open");
  put(net, LEND_USDC, "Open");
  const row = (k: Kind) => ({ pubkey: k.L });
  const rpc = net.rpc(second);
  const found = async () =>
    (await discover(rpc)).loans.map((l) => l.address).sort();
  const both = [BORROW_SOL.L, LEND_USDC.L].sort();
  const fail = () => {
    throw Error("fixture outage");
  };
  net.search = () => [row(BORROW_SOL)];
  second.search = () => [row(LEND_USDC), row(BORROW_SOL)];
  assert.deepEqual(await found(), both);
  net.search = fail;
  assert.deepEqual(await found(), both);
  net.search = second.search;
  second.search = fail;
  assert.deepEqual(await found(), both);
  net.search = fail;
  await assert.rejects(discover(rpc), /fixture outage/);
  // Without a second server the first one is enough.
  net.search = undefined;
  assert.equal((await discover(net.rpc())).loans.length, 2);
});

test("search answers are only hints: the accounts themselves decide", async () => {
  const net = new Devnet(),
    second = new Devnet();
  put(net, BORROW_SOL, "Open");
  put(net, BORROW_USDC, "Active");
  // Zeros owned by the program, a loan at the wrong address and an unknown address.
  net.accounts.set(OTHER, raw(Buffer.alloc(129)));
  net.accounts.set(TAKER, net.account(BORROW_SOL.L)!);
  const strange = [BORROW_USDC.L, OTHER, TAKER, FEES, MINT, BORROW_SOL.L];
  // The server sends account data that differs. It must never be used.
  second.search = () =>
    strange.map((pubkey) => ({
      pubkey,
      account: raw(Buffer.alloc(129, 1), LOAN_PROGRAM, 9n),
    }));
  const rpc = net.rpc(second);
  assert.deepEqual(
    (await discover(rpc)).loans.map((l) => l.address),
    [BORROW_SOL.L],
  );
  // A loan of other wallets never appears under "My loans".
  assert.deepEqual((await discover(rpc, OTHER)).loans, []);
  assert.deepEqual(
    (await discover(rpc, TAKER)).loans.map((l) => l.address),
    [BORROW_USDC.L],
  );
});

test("a malformed answer of one server counts as a failure of that server", async () => {
  for (const answer of [null, {}, [null], [{ pubkey: "not an address" }]]) {
    const net = new Devnet(),
      second = new Devnet();
    put(net, BORROW_SOL, "Open");
    second.search = () => answer;
    assert.deepEqual(
      (await discover(net.rpc(second))).loans.map((l) => l.address),
      [BORROW_SOL.L],
      JSON.stringify(answer),
    );
  }
});

test("a slow second server delays the list by 2.5 seconds at most and is reported", async (t) => {
  const main = new Devnet();
  const second = new Devnet();
  for (const net of [main, second]) put(net, LEND_USDC, "Open");
  const rpc = main.rpc(second);
  assert.equal((await discover(rpc)).complete, true);
  assert.equal((await discover(main.rpc())).complete, true);
  second.search = () => new Promise(() => {});
  t.mock.timers.enable({ apis: ["setTimeout"] });
  let done = false;
  const slow = discover(rpc).finally(() => (done = true));
  for (let i = 0; i < 50; i++) await new Promise(setImmediate);
  t.mock.timers.tick(2499);
  for (let i = 0; i < 50; i++) await new Promise(setImmediate);
  assert.equal(done, false);
  t.mock.timers.tick(1);
  const { loans, complete } = await slow;
  assert.equal(loans.length, 1);
  assert.equal(complete, false);
});

test("one failed server is reported, a second server that is not configured is not", async () => {
  const main = new Devnet();
  const second = new Devnet();
  for (const net of [main, second]) put(net, LEND_USDC, "Open");
  const fail = (error: Error) => () => {
    throw error;
  };
  second.search = fail(Error("fixture outage"));
  assert.equal((await discover(main.rpc(second))).complete, false);
  second.search = fail(new BrowsingOnly());
  assert.equal((await discover(main.rpc(second))).complete, true);
  second.search = undefined;
  main.search = fail(Error("fixture outage"));
  const found = await discover(main.rpc(second));
  assert.equal(found.complete, false);
  assert.equal(found.loans.length, 1);
});

test("a very long offer list does not read every account again, my loans always do", async () => {
  const net = new Devnet();
  for (let i = 0; i < 101; i++) {
    const id = 1000n + BigInt(i);
    const [L, bump] = await loanPda(MAKER, id);
    put(net, { ...LEND_USDC, id, L, bump, U: await ata(L) }, "Open");
  }
  const reads = () =>
    net.calls.filter((c) => c.method === "getMultipleAccounts").length;
  const all = await discover(net.rpc());
  assert.deepEqual([all.loans.length, all.cut], [101, true]);
  assert.equal(reads(), 0);
  assert.equal((await discover(net.rpc(), MAKER)).loans.length, 101);
  assert.equal(reads(), 6);
});

test("SOL too small for an empty wallet is explained, not sent", async () => {
  const small = {
    ...BORROW_USDC,
    terms: { ...BORROW_USDC.terms, collateral: 500000n },
  };
  // Defaulted: the lender (the taker) gets the 0.0005 SOL, the maker the deposit.
  const { net, rpc, loan } = await world(small, "Defaulted");
  const read = async () => {
    const now = await readLoan(rpc, loan.address);
    return outstanding(rpc, now.loan, now.custody);
  };
  const poor = await read();
  assert.match(poor.blocked.paySol!, /almost empty.*0\.00039088 SOL first/);
  assert.match(poor.blocked.refund!, /after the SOL has left the loan/);
  // The USDC account can still be closed.
  const plan = await planLoan(rpc, "finish", OTHER, loan);
  assert.deepEqual(
    plan.payouts.map((p) => p.op),
    ["payUsdc"],
  );
  net.accounts.set(TAKER, raw(new Uint8Array(), SYSTEM, 390880n));
  assert.deepEqual((await read()).blocked, {});
  net.accounts.set(TAKER, raw(new Uint8Array(), SYSTEM, 390879n));
  assert((await read()).blocked.paySol);
  // Cancelled: the maker gets both, and the deposit makes it enough.
  const back = await world(small, "Cancelled");
  const own = await readLoan(back.rpc, back.loan.address);
  assert.deepEqual(
    (await outstanding(back.rpc, own.loan, own.custody)).blocked,
    {},
  );
});

test("a small SOL loan is refused when a receiver's wallet would stay too empty", async () => {
  const k = {
    ...BORROW_SOL,
    terms: { ...BORROW_SOL.terms, principal: 800000n, repayment: 900000n },
  };
  const { net, rpc, loan } = await world(k, "Open");
  const rich = raw(new Uint8Array(), SYSTEM, 890880n);
  await assert.rejects(
    planLoan(rpc, "accept", TAKER, loan),
    /borrower’s wallet is almost empty/,
  );
  net.accounts.set(MAKER, rich);
  await assert.rejects(
    planLoan(rpc, "accept", TAKER, loan),
    /fee wallet is almost empty/,
  );
  net.accounts.set(FEES, rich);
  await planLoan(rpc, "accept", TAKER, loan);
});

test("long lists are read in requests of at most 20 accounts", async () => {
  const net = new Devnet();
  const expected: Address[] = [];
  for (let i = 0; i < 45; i++) {
    const id = 1000n + BigInt(i);
    const [L, bump] = await loanPda(MAKER, id);
    put(net, { ...LEND_USDC, id, L, bump, U: await ata(L) }, "Open");
    expected.push(L);
  }
  const { loans } = await discover(net.rpc());
  assert.deepEqual(loans.map((l) => l.address).sort(), expected.sort());
  assert.deepEqual(
    net.calls
      .filter((c) => c.method === "getMultipleAccounts")
      .map((c) => c.params[0].length),
    [20, 20, 5],
  );
});

test("every loan request of the app passes the allowlist of the real server", async (t) => {
  const net = new Devnet();
  for (const [key, owner] of [
    [MAKER_USDC, MAKER],
    [TAKER_USDC, TAKER],
    [FEES_USDC, FEES],
  ])
    net.accounts.set(key, usdc(owner, 10n ** 12n));
  for (let i = 0; i < 25; i++) {
    const id = 1000n + BigInt(i);
    const [L, bump] = await loanPda(MAKER, id);
    put(net, { ...LEND_USDC, id, L, bump, U: await ata(L) }, "Open");
  }
  put(net, LEND_USDC, "Open");
  put(net, BORROW_SOL, "Active");
  const path = "../server/index.mjs";
  const { createAppServer } = (await import(path)) as {
    createAppServer: (options: object) => ReturnType<typeof createServer>;
  };
  const { mkdtemp, rm, writeFile } = await import("node:fs/promises");
  const { tmpdir } = await import("node:os");
  const { join } = await import("node:path");
  const dist = await mkdtemp(join(tmpdir(), "solo-loan-client-"));
  await writeFile(join(dist, "index.html"), "<!doctype html>");
  const server = createAppServer({
    dist,
    appOrigin: "http://localhost",
    rpcUrl: "https://devnet.helius-rpc.com/",
    log: () => {},
    fetchImpl: async (_url: URL, init: RequestInit) => {
      const { id, method, params } = JSON.parse(String(init.body));
      return Response.json({
        jsonrpc: "2.0",
        id,
        result: net.answer(method, params),
      });
    },
  });
  await new Promise<void>((done) => server.listen(0, "127.0.0.1", done));
  t.after(async () => {
    server.closeAllConnections();
    await new Promise((done) => server.close(done));
    await rm(dist, { recursive: true, force: true });
  });
  const { port } = server.address() as AddressInfo;
  // The browser adds Host and Origin.
  t.mock.method(
    globalThis,
    "fetch",
    (path: string, init: RequestInit) =>
      new Promise<Response>((resolve, reject) => {
        const request = httpRequest(
          { host: "127.0.0.1", port, path, method: "POST" },
          (response) => {
            const chunks: Buffer[] = [];
            response.on("data", (c) => chunks.push(c));
            response.on("end", () =>
              resolve(
                new Response(Buffer.concat(chunks), {
                  status: response.statusCode,
                }),
              ),
            );
          },
        );
        request.on("error", reject);
        request.setHeader("Host", "localhost");
        request.setHeader("Origin", "http://localhost");
        request.setHeader("Content-Type", "application/json");
        request.end(init.body);
      }),
  );
  const rpc = new DevnetRpc("/rpc", new DevnetRpc("/witness"));
  const few = await discover(rpc);
  assert.deepEqual([few.loans.length, few.cut], [26, false]);
  // One search per server: a refused one would be hidden by the other.
  const searches = () =>
    net.calls.filter((c) => c.method.startsWith("getProgramAccounts")).length;
  // Three pages of the first server and one search of the second.
  assert.equal(searches(), 4);
  assert.equal((await discover(rpc, MAKER)).loans.length, 27);
  assert.equal(searches(), 8);
  const { loan } = await readLoan(rpc, LEND_USDC.L);
  const plan = await planLoan(rpc, "accept", TAKER, loan);
  assert.equal((await simulateLoan(rpc, plan, 0)).simulated.err, null);
  await revalidatePlan(rpc, plan, TAKER);
});

// ------------------------------------------------------------ the second server
// Two servers that hold the same loan. The second one stays honest.
async function pair(k: Kind, phase: Phase, change: Partial<Fields> = {}) {
  const { net, loan } = await world(k, phase, change);
  const honest = await world(k, phase, change);
  net.time = honest.net.time = loan.deadline;
  return { net, loan, honest: honest.net, rpc: net.rpc(honest.net) };
}
const differ = /show different states of this loan\. Nothing was sent/;

test("every action on a loan needs the same loan on both servers", async () => {
  const cases: [Op, Phase, Address, Kind][] = KINDS.flatMap((k) => [
    ["cancel", "Open", MAKER, k],
    ["accept", "Open", TAKER, k],
    ["repay", "Active", OTHER, k],
    ["claim", "Active", lenderOf(k), k],
    ["finish", "Repaid", OTHER, k],
    ["finish", "Defaulted", OTHER, k],
    ["finish", "Cancelled", OTHER, k],
  ]);
  // Every field that a server could show falsely, one at a time.
  const offsets = [3, 11, 19, 27, 31, 39, 120];
  await Promise.all(
    cases.flatMap(([op, phase, wallet, k]) => [
      (async () => {
        const { rpc, loan, honest } = await pair(k, phase);
        const plan = await planLoan(rpc, op, wallet, loan);
        await revalidatePlan(rpc, plan, wallet);
        assert(honest.calls.some((c) => c.method === "getMultipleAccounts"));
        // The first server keeps its answer, the network has moved on.
        const real = honest.accounts.get(k.L)!;
        const data = Buffer.from(real.data[0], "base64");
        data[19] ^= 1;
        honest.accounts.set(k.L, raw(data, LOAN_PROGRAM, LOAN_RENT));
        await assert.rejects(revalidatePlan(rpc, plan, wallet), differ);
      })(),
      ...offsets.map(async (at) => {
        const { rpc, net, honest } = await pair(k, phase);
        const data = Buffer.from(net.accounts.get(k.L)!.data[0], "base64");
        data[at] ^= 1;
        net.accounts.set(k.L, raw(data, LOAN_PROGRAM, LOAN_RENT));
        const shown = await decodeLoan(k.L, net.account(k.L));
        net.time = honest.time = shown.deadline;
        await assert.rejects(planLoan(rpc, op, wallet, shown), differ);
      }),
    ]),
  );
});

test("the second server may be a moment late, but not missing or silent", async () => {
  const k = BORROW_SOL;
  const { rpc, loan, honest } = await pair(k, "Active");
  const snapshot = await readLoan(rpc, k.L);
  const real = honest.accounts.get(k.L)!;
  const answer = honest.answer.bind(honest);
  for (const late of [0, 1, 2, 3]) {
    let asked = 0;
    honest.answer = ((method: string, params: any) => {
      if (method === "getMultipleAccounts" && asked++ < late)
        return {
          context: { slot: 1 },
          value: [null, null, honest.account(CLOCK)],
        };
      return answer(method, params);
    }) as typeof honest.answer;
    const check = confirmLoan(rpc, snapshot, 1);
    if (late < 3) await check;
    else await assert.rejects(check, differ);
  }
  honest.answer = answer;
  // Another owner, and a USDC account in another state.
  honest.accounts.set(k.L, { ...real, owner: SYSTEM });
  await assert.rejects(confirmLoan(rpc, snapshot, 1), differ);
  honest.accounts.set(k.L, real);
  honest.accounts.set(k.U, usdc(k.L, 0n, 2));
  await assert.rejects(confirmLoan(rpc, snapshot, 1), differ);
  // More USDC or SOL that a stranger sent is no reason to stop.
  honest.accounts.set(k.U, usdc(k.L, 10n ** 9n));
  honest.accounts.set(k.L, { ...real, lamports: real.lamports + 5 });
  await confirmLoan(rpc, snapshot, 1);
  honest.answer = () => {
    throw Error("silent");
  };
  await assert.rejects(confirmLoan(rpc, snapshot, 1), /silent/);
  await assert.rejects(planLoan(rpc, "claim", lenderOf(k), loan), /silent/);
});

test("dust from a stranger does not stop a repayment or a payout", async () => {
  // The borrower has no USDC account yet, so the payer funds one.
  const { net, rpc, loan } = await world(LEND_SOL, "Active");
  net.accounts.delete(TAKER_USDC);
  const plan = await planLoan(rpc, "repay", OTHER, loan);
  net.accounts.set(TAKER_USDC, raw(Buffer.alloc(0), SYSTEM, 1n));
  await revalidatePlan(rpc, plan, OTHER);
  const ended = await world(LEND_USDC, "Repaid");
  const payout = await planLoan(ended.rpc, "finish", OTHER, ended.loan);
  ended.net.accounts.get(LEND_USDC.L)!.lamports += 1;
  await revalidatePlan(ended.rpc, payout, OTHER);
});

test("a payout larger than the second server knows is refused", async () => {
  const cases = KINDS.flatMap((k) => [k.L, k.U].map((at) => ({ k, at })));
  await Promise.all(
    cases.map(async ({ k, at }) => {
      const { rpc, net, honest, loan } = await pair(k, "Repaid");
      const snapshot = await readLoan(rpc, k.L);
      await confirmLoan(rpc, snapshot, 1);
      // Somebody added a little, and only the second server knows it yet.
      honest.accounts.get(at)!.lamports += 1;
      await confirmLoan(rpc, snapshot, 1);
      net.accounts.get(at)!.lamports += 2;
      await assert.rejects(
        confirmLoan(rpc, await readLoan(rpc, k.L), 1),
        differ,
      );
      await assert.rejects(planLoan(rpc, "finish", OTHER, loan), differ);
    }),
  );
  // The USDC itself: more than there is, or less than the loan still owes.
  const { rpc, net, honest } = await pair(LEND_USDC, "Repaid");
  const { amount } = (await readLoan(rpc, LEND_USDC.L)).custody;
  const shows = async (n: bigint) => {
    net.accounts.set(LEND_USDC.U, usdc(LEND_USDC.L, n));
    return confirmLoan(rpc, await readLoan(rpc, LEND_USDC.L), 1);
  };
  await shows(amount);
  for (const n of [0n, amount - 1n, amount + 1n])
    await assert.rejects(shows(n), differ);
  honest.accounts.set(LEND_USDC.U, usdc(LEND_USDC.L, amount + 5n));
  for (const n of [amount, amount + 5n]) await shows(n);
  await assert.rejects(shows(amount - 1n), differ);
});

test("a false clock is noticed, a late one is not used", async () => {
  const { rpc, net, honest, loan } = await pair(LEND_USDC, "Active");
  honest.time = NOW;
  net.time = NOW + 60n;
  await confirmLoan(rpc, await readLoan(rpc, LEND_USDC.L), 1);
  net.time = loan.deadline + 1n;
  const ahead = await readLoan(rpc, LEND_USDC.L);
  await assert.rejects(confirmLoan(rpc, ahead, 1), differ);
  assert.match(
    (await doubt(rpc, ahead, undefined, 1)).doubt!,
    /Do not rely on this page/,
  );
  await assert.rejects(
    planLoan(rpc, "claim", lenderOf(LEND_USDC), loan),
    differ,
  );
});

test("one server alone cannot hide a loan", async () => {
  const { rpc, net, honest } = await pair(LEND_USDC, "Active");
  const real = net.accounts.get(LEND_USDC.L)!;
  net.accounts.delete(LEND_USDC.L);
  await assert.rejects(
    readLoan(rpc, LEND_USDC.L),
    /different states of this loan\. Do not rely on this page/,
  );
  honest.accounts.delete(LEND_USDC.L);
  await assert.rejects(readLoan(rpc, LEND_USDC.L), /No loan/);
  honest.answer = () => {
    throw Error("silent");
  };
  await assert.rejects(readLoan(rpc, LEND_USDC.L), /No loan/);
  net.accounts.set(LEND_USDC.L, real);
  await readLoan(rpc, LEND_USDC.L);
});

test("a false state of a USDC account is noticed before every action", async () => {
  const cases: [Kind, Phase, Op, Address, Address][] = [
    [LEND_SOL, "Active", "repay", OTHER, TAKER],
    [LEND_USDC, "Open", "accept", TAKER, TAKER],
    [LEND_USDC, "Open", "accept", TAKER, FEES],
    [LEND_USDC, "Repaid", "finish", OTHER, MAKER],
    [LEND_USDC, "Repaid", "payUsdc", OTHER, MAKER],
  ];
  const reason = /different states of a USDC account\. Nothing was sent/;
  await Promise.all(
    cases.map(async ([k, phase, op, wallet, owner]) => {
      const { rpc, net, loan } = await pair(k, phase);
      await planLoan(rpc, op, wallet, loan);
      net.accounts.set(await ata(owner), usdc(owner, 0n, 2));
      await assert.rejects(planLoan(rpc, op, wallet, loan), reason, op + owner);
    }),
  );
  // The page of an ended loan warns as well.
  const { rpc, net } = await pair(LEND_USDC, "Repaid");
  net.accounts.set(MAKER_USDC, usdc(MAKER, 0n, 2));
  const shown = await readLoan(rpc, LEND_USDC.L);
  const rest = await outstanding(rpc, shown.loan, shown.custody);
  assert.match(
    (await doubt(rpc, shown, rest.receiver, 1)).doubt!,
    /Do not rely on this page/,
  );
  // One late answer is no reason to stop.
  const late = await pair(LEND_USDC, "Repaid");
  const answer = late.honest.answer.bind(late.honest);
  for (const page of [false, true]) {
    let asked = 0;
    late.honest.answer = ((method: string, params: any) =>
      method === "getMultipleAccounts" && !asked++
        ? {
            context: { slot: 1 },
            value: params[0].map((k: Address) =>
              k === CLOCK ? late.honest.account(CLOCK) : null,
            ),
          }
        : answer(method, params)) as typeof answer;
    if (page) {
      const loan = await readLoan(late.rpc, LEND_USDC.L);
      assert.equal(
        (await doubt(late.rpc, loan, undefined, 1)).doubt,
        undefined,
      );
    } else
      await confirmUsdc(late.rpc, [MAKER], [{ status: "ok", amount: 0n }], 1);
    assert.equal(asked, 2);
  }
});

test("the loan page says when the second server differs or is silent", async () => {
  const k = LEND_USDC;
  const { rpc, net, honest } = await pair(k, "Active");
  const check = async () =>
    doubt(rpc, await readLoan(rpc, k.L), undefined, 1, 50);
  net.time = NOW;
  honest.time = NOW;
  assert.deepEqual(await check(), { now: NOW, doubt: undefined });
  // The later clock counts, whichever server has it.
  honest.time = NOW + 60n;
  assert.equal((await check()).now, NOW + 60n);
  net.time = NOW + 90n;
  assert.equal((await check()).now, NOW + 90n);
  // The first server says that the loan was repaid.
  const real = net.accounts.get(k.L)!;
  put(net, k, "Repaid");
  assert.match((await check()).doubt!, /Do not rely on this page/);
  net.accounts.set(k.L, real);
  assert.equal((await check()).doubt, undefined);
  // Silent, slow, or not configured at all.
  const answer = honest.answer.bind(honest);
  honest.answer = () => {
    throw Error("silent");
  };
  assert.match((await check()).doubt!, /did not answer/);
  honest.answer = () => new Promise(() => {}) as never;
  assert.match((await check()).doubt!, /did not answer/);
  honest.answer = answer;
  const { now, ...rest } = await doubt(
    net.rpc(),
    await readLoan(net.rpc(), k.L),
  );
  assert.deepEqual([now, rest], [NOW + 90n, {}]);
  honest.answer = () => {
    throw new BrowsingOnly();
  };
  assert.deepEqual(await check(), { now: NOW + 90n });
});

test("my loans says when the servers know different states", async () => {
  const { rpc, net } = await pair(LEND_USDC, "Active");
  assert.equal((await discover(rpc, MAKER)).differ, false);
  put(net, LEND_USDC, "Repaid");
  const mine = await discover(rpc, MAKER);
  assert.deepEqual([mine.complete, mine.differ], [true, true]);
  net.accounts.delete(LEND_USDC.L);
  assert.equal((await discover(rpc, MAKER)).differ, true);
  // An open offer may be gone at any moment. That is no reason for a warning.
  assert.equal((await discover(rpc)).differ, false);
});

test("one server cannot show a deposit that is too low", async () => {
  const honest = await pair(LEND_USDC, "Open");
  const offer = target(LEND_USDC);
  const fresh = (net: Devnet) => {
    net.accounts.delete(LEND_USDC.L);
    net.accounts.delete(LEND_USDC.U);
    net.accounts.delete(MAKER_USDC);
    net.accounts.set(MAKER_USDC, usdc(MAKER, 10n ** 12n));
  };
  fresh(honest.net);
  fresh(honest.honest);
  const { net, rpc } = honest;
  const plan = await planLoan(rpc, "create", MAKER, offer);
  assert.equal(plan.rent, LOAN_RENT + USDC_RENT);
  const answer = net.answer.bind(net);
  // Too low, and too high: the higher answer is shown.
  for (const [value, rent] of [
    [0, plan.rent],
    [1, plan.rent],
    [9_000_000, 18_000_000n],
  ] as const) {
    net.answer = (method, params) =>
      method === "getMinimumBalanceForRentExemption"
        ? value
        : answer(method, params);
    assert.equal((await planLoan(rpc, "create", MAKER, offer)).rent, rent);
  }
  net.answer = answer;
  // SOL at the two new addresses makes the deposit cheaper. Only what both servers
  // know counts, and a difference never stops the action: anybody can send dust.
  const known = (net: Devnet, key: Address, lamports: bigint) =>
    net.accounts.set(key, raw(Buffer.alloc(0), SYSTEM, lamports));
  const now = async () => (await planLoan(rpc, "create", MAKER, offer)).rent;
  for (const key of [LEND_USDC.L, LEND_USDC.U]) {
    known(net, key, 1_000_000n);
    assert.equal(await now(), plan.rent);
    known(honest.honest, key, 400_000n);
    assert.equal(await now(), plan.rent - 400_000n);
    known(honest.honest, key, 5_000_000n);
    assert.equal(await now(), plan.rent - 1_000_000n);
    net.accounts.delete(key);
    assert.equal(await now(), plan.rent);
    honest.honest.accounts.delete(key);
  }
  // Somebody made the USDC account of the loan already. It needs no deposit.
  for (const n of [net, honest.honest])
    n.accounts.set(LEND_USDC.U, usdc(LEND_USDC.L, 0n));
  assert.equal(await now(), LOAN_RENT);
  for (const n of [net, honest.honest]) n.accounts.delete(LEND_USDC.U);
  // The second server is asked once for each size, and again if it failed.
  const asks = () =>
    honest.honest.calls.filter(
      (c) => c.method === "getMinimumBalanceForRentExemption",
    ).length;
  assert.equal(asks(), 2);
  const again = net.rpc(honest.honest);
  const second = honest.honest.answer.bind(honest.honest);
  honest.honest.answer = (method, params) => {
    if (method === "getMinimumBalanceForRentExemption") throw Error("silent");
    return second(method, params);
  };
  await assert.rejects(planLoan(again, "create", MAKER, offer), /silent/);
  honest.honest.answer = second;
  assert.equal((await planLoan(again, "create", MAKER, offer)).rent, plan.rent);
});

test("dust on a USDC account that exists delays no repayment", async () => {
  const { rpc, net, loan } = await pair(LEND_SOL, "Active");
  net.accounts.get(TAKER_USDC)!.lamports += 1;
  const start = Date.now();
  assert.equal((await planLoan(rpc, "repay", OTHER, loan)).rent, 0n);
  assert(Date.now() - start < 1000);
});

test("the network fee is never shown below what the message costs", async () => {
  const { rpc, loan } = await world(LEND_USDC, "Open");
  const plan = await planLoan(rpc, "accept", TAKER, loan);
  for (const [version, least] of [
    [0, 5000],
    [1, 6000],
  ] as const) {
    const { transaction } = (await simulateLoan(rpc, plan, version)).prepared;
    assert.equal(atLeastFee(transaction, 0), least);
    assert.equal(atLeastFee(transaction, least), least);
    assert.equal(atLeastFee(transaction, 7000), 7000);
  }
});

// ------------------------------------------------------------ simulation and errors
test("a number is a loan error only when the loan program reported it", () => {
  const at = (programAddress: Address) => ({ programAddress }) as Instruction;
  const list = [at(ATA), at(LOAN_PROGRAM), at(SYSTEM)];
  const error = (index: number, reason: unknown) =>
    programError({ InstructionError: [index, reason] }, list);
  for (let code = 101; code <= 109; code++) {
    assert.equal(error(1, { Custom: code }), programErrors[code]);
    assert(programErrors[code]);
    for (const index of [0, 2, 3, -1])
      assert.equal(error(index, { Custom: code }), undefined);
  }
  assert.equal(Object.keys(programErrors).length, 9);
  for (const code of [0, 1, 4, 17, 100, 110, 6001])
    assert.equal(error(1, { Custom: code }), undefined);
  for (const reason of ["InvalidArgument", null, {}, undefined])
    assert.equal(error(1, reason), undefined);
  for (const err of [
    null,
    undefined,
    "BlockhashNotFound",
    { InsufficientFundsForRent: { account_index: 1 } },
    { InstructionError: "bad" },
  ])
    assert.equal(programError(err, list), undefined);
});

test("a failed simulation explains the loan error or the cost and hides provider text", async () => {
  const { net, rpc, loan } = await world(BORROW_SOL, "Open");
  const plan = await planLoan(rpc, "accept", TAKER, loan);
  for (const version of [0, 1] as const) {
    const ok = await simulateLoan(rpc, plan, version);
    assert.equal(ok.simulated.err, null);
  }
  net.simulation = () => ({ InstructionError: [0, { Custom: 105 }] });
  await assert.rejects(
    simulateLoan(rpc, plan, 0),
    /^Error: Simulation failed\. Nothing was sent\. The loan changed in the meantime/,
  );
  const cost =
    /Nothing was sent\. This needs 2\.020000002 SOL\. Keep enough SOL/;
  net.simulation = () => ({ InstructionError: [0, { Custom: 1 }] });
  await assert.rejects(simulateLoan(rpc, plan, 0), cost);
  await assert.rejects(simulateLoan(rpc, plan, 1), cost);
  rpc.prepare = async () => {
    throw Error('Simulation failed: {"InstructionError"} Program logs');
  };
  await assert.rejects(
    simulateLoan(rpc, plan, 1),
    (e: Error) => cost.test(e.message) && !/Program logs/.test(e.message),
  );
  rpc.prepare = async () => {
    throw Error("RPC unavailable");
  };
  await assert.rejects(simulateLoan(rpc, plan, 1), /RPC unavailable/);
});

test("too little USDC names the exact shortage before any simulation", async () => {
  const shortage = async (
    k: Kind,
    op: Op,
    key: Address,
    account: Account | undefined,
    expected: RegExp,
  ) => {
    const { net, rpc, loan } = await world(
      k,
      op === "repay" ? "Active" : "Open",
    );
    if (op === "create") net.accounts.delete(k.L);
    if (account) net.accounts.set(key, account);
    else net.accounts.delete(key);
    const wallet = op === "create" ? MAKER : TAKER;
    const plan = await planLoan(
      rpc,
      op,
      wallet,
      op === "create" ? target(k) : loan,
    );
    net.calls = [];
    await assert.rejects(simulateLoan(rpc, plan, 0), expected);
    assert(!net.calls.some((c) => c.method === "simulateTransaction"));
  };
  await shortage(
    LEND_USDC,
    "create",
    MAKER_USDC,
    undefined,
    /needs 1010 USDC, including the 1% fee\. Add 1010 USDC/,
  );
  await shortage(
    LEND_USDC,
    "create",
    MAKER_USDC,
    usdc(MAKER, 1009999999n),
    /Add 0\.000001 USDC/,
  );
  await shortage(
    BORROW_SOL,
    "create",
    MAKER_USDC,
    usdc(MAKER, 500000n),
    /needs 300\.5 USDC\. Add 300 USDC/,
  );
  await shortage(
    BORROW_USDC,
    "accept",
    TAKER_USDC,
    usdc(TAKER),
    /needs 124\.691357 USDC, including the 1% fee/,
  );
  await shortage(
    LEND_SOL,
    "accept",
    TAKER_USDC,
    usdc(TAKER),
    /needs 900\.000001 USDC\. Add/,
  );
  await shortage(
    LEND_USDC,
    "repay",
    TAKER_USDC,
    usdc(TAKER, 50000000n),
    /needs 1050 USDC\. Add 1000 USDC/,
  );
});

test("a payer whose own USDC account is broken is told so, never to add a negative amount", async () => {
  for (const [name, account, reason] of [
    ["frozen", usdc(OTHER, 10n ** 12n, 2), /frozen/],
    ["given away", usdc(MAKER, 10n ** 12n), /somebody else/],
  ] as const) {
    const { net, rpc, loan } = await world(LEND_USDC, "Active");
    net.accounts.set(OTHER_USDC, account);
    await assert.rejects(
      async () => {
        const plan = await planLoan(rpc, "repay", OTHER, loan);
        await simulateLoan(rpc, plan, 0);
      },
      reason,
      name,
    );
  }
});

// ------------------------------------------------------------ amounts
test("review costs separate exact SOL transfers, rent and network fees", () => {
  assert.deepEqual(solCosts(100625725n, 625725n, 5000), [
    ["Network fee", "0.000005 SOL"],
    ["Account rent", "0.000625725 SOL"],
    ["Estimated SOL cost", "0.000630725 SOL"],
    ["Est. total SOL debit", "0.100630725 SOL"],
  ]);
  assert.equal(solCosts(0n, 0n, 5000).at(-1)?.[1], "0.000005 SOL");
  assert.equal(
    solCosts(9007199254740993n, 0n, 1).at(-1)?.[1],
    "9007199.254740994 SOL",
  );
  assert.deepEqual(solCosts(1n, 0n, null).at(-1), [
    "Est. total SOL debit",
    "0.000000001 SOL + fee",
  ]);
  assert.throws(() => solCosts(0n, 1n, 1));
  assert.throws(() => solCosts(0n, 0n, Number.MAX_SAFE_INTEGER + 1));
});

test("SOL and USDC exact units, checked fee ceiling and overflow", () => {
  assert.equal(units("0.000000001", 0), 1n);
  assert.equal(units("0.000001", 1), 1n);
  assert.equal(units("18446744073709.551615", 1), MAX_U64);
  assert.equal(money(9007199254740993n, 1), "9007199254.740993 USDC");
  assert.equal(money(0n, 0), "0 SOL");
  for (const bad of ["0", "-1", "1e4", "0.0000001", "18446744073709.551616"])
    assert.throws(() => units(bad, 1));
  assert.deepEqual([0n, 1n, 99n, 100n, 101n, 10001n, 1000000001n].map(fee), [
    0n,
    1n,
    1n,
    1n,
    2n,
    101n,
    10000001n,
  ]);
  // The largest principal of the guide: together with its fee it still fits.
  assert.equal(
    18264103043276783777n + fee(18264103043276783777n) <= MAX_U64,
    true,
  );
  assert.throws(() => fee(18264103043276783778n));
  assert.throws(() => fee(MAX_U64));
});

test("limits of this app for a new offer", () => {
  const ok = LEND_USDC.terms;
  validateNewTerms(ok);
  validateNewTerms({ ...ok, repayment: ok.principal, duration: 1n });
  validateNewTerms({ ...ok, duration: 365n * 86400n });
  for (const bad of [
    { principal: 0n },
    { principal: -1n },
    { principal: MAX_U64, repayment: MAX_U64 },
    { collateral: 0n },
    { collateral: MAX_U64 + 1n },
    { repayment: ok.principal - 1n },
    { repayment: MAX_U64 + 1n },
    { duration: 0n },
    { duration: 365n * 86400n + 1n },
    { duration: 2592000000n }, // 30 days in milliseconds
  ])
    assert.throws(() => validateNewTerms({ ...ok, ...bad }));
});

test("full-term SOL interest excludes the separate lender fee", () => {
  const principal = units("0.1", 0);
  const quote = repaymentFor(principal, parseRate("5"));
  assert.equal(money(quote.interest, 0), "0.005 SOL");
  assert.equal(money(quote.repayment, 0), "0.105 SOL");
  assert.equal(money(fee(principal), 0), "0.001 SOL");
  assert.equal(
    repaymentFor(9007199254740993n, parseRate("100")).interest,
    9007199254740993n,
  );
});

test("zero and fractional percentages round once, up to the smallest SOL or USDC unit", () => {
  for (const asset of [0, 1] as const) {
    const principal = units("1.2", asset);
    assert.deepEqual(repaymentFor(principal, parseRate("0.00")), {
      interest: 0n,
      repayment: principal,
    });
    assert.equal(
      repaymentFor(principal, parseRate("2.35")).interest,
      units("0.0282", asset),
    );
    assert.deepEqual(repaymentFor(1n, parseRate("0.01")), {
      interest: 1n,
      repayment: 2n,
    });
    assert.equal(repaymentFor(10001n, parseRate("0.01")).interest, 2n);
  }
  assert.equal(formatRate(parseRate("005.50")), "5.5%");
  assert.equal(formatRate(parseRate("0.01")), "0.01%");
  assert.equal(formatRate(parseRate("0")), "0%");
});

test("new loan interest rejects malformed percentages and checked repayment overflow", () => {
  for (const invalid of [
    "",
    " ",
    " 5",
    "5 ",
    "-0",
    "-2",
    "+2",
    ".1",
    "5.",
    "1,5",
    "1.001",
    "2..2",
    "1e2",
    "5%",
    "Infinity",
    "0".repeat(1000),
  ]) {
    assert.throws(() => parseRate(invalid));
  }
  assert.throws(() => repaymentFor(0n, 1n));
  assert.throws(() => repaymentFor(1n, -1n));
  assert.throws(() => repaymentFor(MAX_U64, parseRate("0.01")), /too large/);
  assert.throws(
    () => repaymentFor(1n, parseRate("9999999999999999999999")),
    /too large/,
  );
  assert.equal(repaymentFor(MAX_U64 / 3n, parseRate("200")).repayment, MAX_U64);
  assert.throws(
    () => repaymentFor(MAX_U64 / 3n + 1n, parseRate("200")),
    /too large/,
  );
});

test("the interest of offers from elsewhere is shown rounded and marked as such", () => {
  assert.equal(impliedRate(1000n, 1050n), "5%");
  assert.equal(impliedRate(1000n, 1000n), "0%");
  assert.equal(impliedRate(1000n, 3000n), "200%");
  assert.equal(impliedRate(3n, 4n), "≈ 33.33%");
  assert.equal(impliedRate(3n, 5n), "≈ 66.67%");
  assert.equal(impliedRate(100n, 99n), "−1%");
  assert.equal(impliedRate(1000000n, 1000001n), "≈ 0%");
  assert.equal(impliedRate(1000000n, 999999n), "≈ 0%");
  assert.equal(impliedRate(0n, 5n), undefined);
});

// ------------------------------------------------------------ words
test("dates, durations and the break-even price", () => {
  assert.equal(date(0n), "1970-01-01 00:00:00 UTC");
  assert.equal(date(NOW), "2027-01-15 08:00:00 UTC");
  assert.match(date(MAX_U64 >> 1n), /^9223372036854775807 seconds/);
  assert.equal(duration(0n), "0 seconds");
  assert.equal(duration(2592000n), "30 days");
  assert.equal(duration(90061n), "1 day 1 hour 1 minute 1 second");
  assert.equal(
    duration(4294967295n),
    "49710 days 6 hours 28 minutes 15 seconds",
  );
  assert.equal(countdown(90061n), "1d 01:01:01");
  assert.equal(countdown(1n), "00:00:01");
  assert.equal(breakEven(LEND_USDC.terms), "100.00"); // 1,000 USDC, 10 SOL
  assert.equal(breakEven(LEND_SOL.terms), "180.00"); // 5 SOL, 900.000001 USDC
  assert.equal(breakEven({ ...LEND_USDC.terms, principal: 0n }), undefined);
  assert.equal(breakEven({ ...LEND_USDC.terms, collateral: 0n }), undefined);
  assert.equal(breakEven({ ...LEND_USDC.terms, principal: 1n }), undefined);
});

test("terms are listed in words and the harmful ones are pointed out", () => {
  const ok = LEND_USDC.terms;
  assert.deepEqual(termsRows(ok, "Active"), [
    ["Borrowed", "1000 USDC"],
    ["Collateral", "10 SOL"],
    ["Repay in one payment", "1050 USDC · 5% interest"],
    ["Time to repay", "30 days from the accept"],
    ["Lender pays a 1% fee", "10 USDC"],
    ["Loan equals collateral at", "1 SOL = 100.00 USDC"],
  ]);
  // Nothing is borrowed before somebody accepts, but the fee is part of the offer.
  for (const phase of [undefined, "Open"] as const) {
    const rows = new Map(termsRows(ok, phase));
    assert.equal(rows.get("Amount"), "1000 USDC");
    assert.equal(rows.get("Lender pays a 1% fee"), "10 USDC");
    assert(!rows.has("Borrowed"));
  }
  // A cancelled offer never became a loan.
  assert.deepEqual(
    termsRows(ok, "Cancelled").map(([label]) => label),
    [
      "Amount",
      "Collateral",
      "Repay in one payment",
      "Time to repay",
      "Loan equals collateral at",
    ],
  );
  for (const k of KINDS)
    if (k !== LEND_SOL) assert.deepEqual(termsWarnings(k.terms), [], k.name);
  const warns = (change: Partial<Terms>, ...expected: RegExp[]) => {
    const list = termsWarnings({ ...ok, ...change });
    assert.equal(list.length, expected.length, list.join());
    expected.forEach((e, i) => assert.match(list[i], e));
  };
  warns({ principal: 0n }, /receives nothing, but still has to repay/);
  warns({ collateral: 0n }, /no collateral/);
  warns({ repayment: ok.principal - 1n }, /gets back less than it lends/);
  // The lender pays the principal and 1%. Exactly that much back is no loss.
  warns({ repayment: ok.principal }, /lower than the 1% fee/);
  warns({ repayment: ok.principal + 9999999n }, /lower than the 1% fee/);
  warns({ repayment: ok.principal + 10000000n });
  warns({ repayment: 2n * ok.principal });
  warns({ repayment: 2n * ok.principal + 1n }, /more than twice/);
  warns({ duration: 3600n });
  warns({ duration: 3599n }, /Very short: only 59 minutes 59 seconds/);
  warns({ duration: 0n }, /Very short: only 0 seconds/);
  warns({ duration: 365n * 86400n });
  warns({ duration: 2592000000n }, /Very long.*30000 days/);
  warns({ collateral: 0n, duration: 0n }, /no collateral/, /Very short/);
});

test("offer and accept summaries name the debit, the fee and what comes back", async () => {
  const facts = (plan: Plan) => new Map(loanSummary(plan).facts);
  for (const k of KINDS) {
    const { net, rpc, loan } = await world(k, "Open");
    const { coin, principal, collateral, repayment } = k.terms;
    const accept = await planLoan(rpc, "accept", TAKER, loan);
    net.accounts.delete(k.L);
    const create = await planLoan(rpc, "create", MAKER, target(k));
    for (const [plan, first] of [
      [create, "You lock now"],
      [accept, "You pay now"],
    ] as const) {
      const lends = (k.terms.side === "lender") === (plan === create);
      const f = facts(plan);
      const summary = loanSummary(plan);
      assert.equal(summary.collateralRisk, !lends);
      assert.equal(summary.rent, plan.rent);
      if (lends) {
        assert.equal(f.get(first), money(principal + k.fee, coin));
        assert.equal(f.get("Includes 1% fee"), money(k.fee, coin));
        assert(f.get("You get back")!.startsWith(money(repayment, coin)));
        assert.equal(
          f.get("Or, if unpaid"),
          money(collateral, (1 - coin) as Asset),
        );
        assert.match(summary.note, /Repayment is not guaranteed/);
      } else {
        assert.equal(
          f.get("Collateral you lock now"),
          money(collateral, (1 - coin) as Asset),
        );
        assert.equal(
          f.get(
            plan === create ? "You receive when accepted" : "You receive now",
          ),
          money(principal, coin),
        );
        assert(f.get("You repay once")!.startsWith(money(repayment, coin)));
        assert.match(summary.note, /lender can claim your collateral/);
      }
      assert.equal(
        /Anyone can accept this offer/.test(summary.note),
        plan === create,
      );
      assert.equal(
        /half of the account rent comes back/.test(summary.note),
        plan === create,
      );
    }
    assert.equal(
      facts(accept).get(k.terms.side === "borrower" ? "Borrower" : "Lender"),
      MAKER,
    );
    const rows = new Map(await reviewRows(accept));
    const [to, treasury] = k.receiving.replaceAll("w ", "").split(", ");
    const name = namer(k);
    assert.equal(name(rows.get("Borrowed funds go to")!), to);
    assert.equal(name(rows.get("Fee goes to")!), treasury);
    const made = new Map(await reviewRows(create));
    const lockedInUsdc = (k.terms.side === "lender") === (coin === 1);
    assert.equal(
      name(made.get("Funds are held at")!),
      lockedInUsdc ? "L.usdc" : "L",
    );
    assert.equal(made.get("Estimated loan account rent"), "0.00178872 SOL");
    assert.match(made.get("Offer ends")!, /Only when/);
  }
});

test("a review of strange terms repeats every warning", async () => {
  const k = {
    ...LEND_USDC,
    terms: { ...LEND_USDC.terms, collateral: 0n, duration: 0n },
  };
  const { rpc, loan } = await world(k, "Open");
  const { note } = loanSummary(await planLoan(rpc, "accept", TAKER, loan));
  for (const warning of termsWarnings(k.terms)) assert(note.includes(warning));
  assert.match(note, /no collateral.*Very short/);
});

test("third-party repayment discloses both parties and the exact debt", async () => {
  const { rpc, loan } = await world(LEND_USDC, "Active");
  const plan = await planLoan(rpc, "repay", OTHER, loan);
  const review = loanSummary(plan);
  const facts = new Map(review.facts);
  assert.equal(review.title, "Repay for another wallet");
  assert.equal(facts.get("You pay now"), "1050 USDC");
  assert.equal(facts.get("Collateral goes to the borrower"), TAKER);
  assert.equal(facts.get("Collateral returned now"), "10 SOL");
  assert.equal(facts.get("Lender"), MAKER);
  assert.match(review.note, /Only the borrower gets the collateral/);
  const rows = new Map(await reviewRows(plan));
  assert.equal(rows.get("Collateral goes now to"), TAKER);
  const own = loanSummary(await planLoan(rpc, "repay", TAKER, loan, true));
  assert.equal(own.title, "Repay loan");
  assert.equal(new Map(own.facts).get("Collateral returned later"), "10 SOL");
  assert.doesNotMatch(own.note, /somebody else/);
  assert.match(own.note, /can be withdrawn in a separate step/);
  // USDC collateral that is stuck cannot be withdrawn in a separate step.
  const stuck = await world(BORROW_SOL, "Active");
  stuck.net.accounts.set(MAKER_USDC, usdc(MAKER, 0n, 2));
  const { note } = loanSummary(
    await planLoan(stuck.rpc, "repay", MAKER, stuck.loan),
  );
  assert.match(note, /stays stuck.*You owe nothing after it\.$/);
});

test("repayments below the principal are displayed and payable unchanged", async () => {
  const k = {
    ...BORROW_SOL,
    terms: { ...BORROW_SOL.terms, principal: 101n, repayment: 99n },
    fee: 2n,
  };
  const { rpc, loan } = await world(k, "Active");
  const plan = await planLoan(rpc, "repay", MAKER, loan);
  const rows = new Map(await reviewRows(plan));
  assert.equal(rows.get("Borrowed"), "0.000000101 SOL");
  assert.match(
    rows.get("Repay in one payment")!,
    /^0\.000000099 SOL · ≈ −1\.98%/,
  );
  assert.equal(debit(plan), 99n);
});

test("claim, cancel and payout reviews show amounts and receivers for any submitter", async () => {
  const { net, rpc, loan } = await world(LEND_SOL, "Active");
  net.time = loan.deadline;
  const claim = loanSummary(await planLoan(rpc, "claim", MAKER, loan));
  assert.deepEqual(claim.facts, [
    ["You receive now", "900.000001 USDC"],
    ["Lender", MAKER],
  ]);
  assert.match(claim.note, /cannot be undone/);
  const open = await world(LEND_SOL, "Open");
  const cancel = loanSummary(
    await planLoan(open.rpc, "cancel", MAKER, open.loan),
  );
  assert.deepEqual(cancel.facts, [["You get back", "5.05 SOL"]]);
  assert.match(cancel.note, /second step/);
  const end = await world(LEND_SOL, "Repaid");
  const finish = await planLoan(end.rpc, "finish", OTHER, end.loan);
  assert.deepEqual(loanSummary(finish).facts, [
    ["To the borrower", "900.000001 USDC"],
    ["Goes to", TAKER],
    ["To the lender", "5 SOL"],
    ["Goes to", MAKER],
    ["Deposit of the maker", "0.00203928 SOL"],
    ["Goes to", MAKER],
  ]);
  const rows = await reviewRows(finish);
  assert(
    rows.some(
      ([label, value]) =>
        label === "To the borrower · 900.000001 USDC" && value === TAKER_USDC,
    ),
  );
});

test("messages tell each wallet its next step on both sides of the deadline", async () => {
  const { loan } = await world(LEND_USDC, "Active");
  const at = (wallet: string, time: bigint) => loanMessage(loan, wallet, time);
  const before = loan.deadline - 1n;
  assert.match(
    at(MAKER, before),
    /Waiting for 1050 USDC by .*UTC.*claim 10 SOL/,
  );
  assert.match(
    at(TAKER, before),
    /Repay 1050 USDC before .*UTC to get your 10 SOL back/,
  );
  assert.match(at(OTHER, before), /Only the borrower gets the collateral/);
  for (const time of [loan.deadline, loan.deadline + 1n]) {
    assert.match(at(MAKER, time), /You can claim 10 SOL now.*late repayment/);
    assert.match(at(TAKER, time), /You can still repay 1050 USDC/);
    assert.match(at(OTHER, time), /late repayment still works/);
  }
  const { loan: offer } = await world(LEND_USDC, "Open");
  assert.match(loanMessage(offer, MAKER, NOW), /Your offer is open/);
  assert.match(
    loanMessage(offer, TAKER, NOW),
    /You lock 10 SOL and receive 1000 USDC/,
  );
  const { loan: ask } = await world(BORROW_USDC, "Open");
  assert.match(
    loanMessage(ask, TAKER, NOW),
    /You pay 124\.691357 USDC .*get 130 USDC back/,
  );
  for (const [phase, text] of [
    ["Repaid", /^Repaid in full/],
    ["Defaulted", /^Not repaid/],
    ["Cancelled", /^Cancelled/],
  ] as const)
    assert.match(
      loanMessage((await world(LEND_USDC, phase)).loan, OTHER, NOW),
      text,
    );
  // Each party reads what it means for itself.
  for (const [phase, wallet, text] of [
    ["Repaid", MAKER, /^Repaid in full. You get 1050 USDC\.$/],
    ["Repaid", TAKER, /You owe nothing, and your 10 SOL collateral is yours/],
    ["Defaulted", MAKER, /^Not repaid. You get the collateral, 10 SOL\.$/],
    ["Defaulted", TAKER, /You keep the borrowed 1000 USDC and owe nothing/],
    ["Cancelled", MAKER, /^You cancelled this offer. The locked 1010 USDC/],
  ] as const)
    assert.match(
      loanMessage((await world(LEND_USDC, phase)).loan, wallet, NOW),
      text,
    );
  assert.match(loanConfirmation("Create loan offer"), /created/);
  assert.match(loanConfirmation("Withdraw"), /Withdrawal confirmed/);
  assert.match(loanConfirmation("unknown"), /confirmed on devnet/);
});

// ------------------------------------------------------------ order of lists
async function sample(change: Partial<Loan>, terms: Partial<Terms> = {}) {
  const { loan } = await world(LEND_USDC, "Open");
  return { ...loan, ...change, terms: { ...loan.terms, ...terms } } as Loan;
}
test("offers sort by time and exact interest with a stable address tie-break", async () => {
  const a = await sample(
    { address: MAKER },
    { duration: 100n, repayment: 1100000000n },
  );
  const b = await sample(
    { address: TAKER },
    { duration: 200n, repayment: 1000000001n },
  );
  const c = await sample(
    { address: OTHER },
    { duration: 200n, repayment: 1000000000n },
  );
  // Twice the size at the same interest as b, one unit less precise than any rounding.
  const d = await sample(
    { address: FEES },
    { duration: 300n, principal: 2000000000n, repayment: 2000000003n },
  );
  const nothing = await sample(
    { address: MINT },
    { duration: 300n, principal: 0n },
  );
  const source = [d, nothing, b, a, c];
  const before = [...source];
  const order = (o: LoanOrder) =>
    sortLoans(source, NOW, o).map((l) => l.address);
  // The most funds locked first. Junk comes last, also when all of it is in one coin
  // and all real offers are in the other.
  const lends = (address: Address, coin: 0 | 1, principal: bigint) =>
    sample({ address }, { coin, principal });
  const mixed = [
    await lends(FEES, 0, 1n),
    await lends(TAKER_USDC, 1, 90n * 10n ** 6n),
    await lends(MINT, 0, 2n),
    await lends(MAKER_USDC, 1, 500n * 10n ** 6n),
    await lends(OTHER, 0, 10n ** 9n),
    await lends(OTHER_USDC, 1, 1n),
    await lends(MAKER, 1, 110n * 10n ** 6n),
  ];
  assert.deepEqual(
    sortLoans(mixed, NOW, "largest").map((l) => l.address),
    [MAKER_USDC, MAKER, OTHER, TAKER_USDC, OTHER_USDC, MINT, FEES],
  );
  // What a borrower promises to pay back does not count, only the collateral.
  const promise = { ...LEND_USDC.terms, side: "borrower" as const };
  const poor = await sample(
    { address: TAKER },
    { ...promise, principal: 10n ** 15n, collateral: 1n },
  );
  assert.equal(sortLoans([poor, ...mixed], NOW, "largest").at(-1), poor);
  // OTHER sorts before TAKER, MINT before FEES.
  assert.deepEqual(order("shortest"), [MAKER, OTHER, TAKER, MINT, FEES]);
  assert.deepEqual(order("longest"), [MINT, FEES, OTHER, TAKER, MAKER]);
  assert.deepEqual(order("cheapest"), [OTHER, TAKER, FEES, MAKER, MINT]);
  assert.deepEqual(order("dearest"), [MINT, MAKER, FEES, TAKER, OTHER]);
  assert.deepEqual(source, before);
});

test("my loans sort by state, and an overdue loan is not called defaulted", async () => {
  const open = await sample({ address: MAKER });
  const active = await sample({
    address: TAKER,
    phase: "Active",
    deadline: NOW + 9n,
  });
  const due = await sample({ address: OTHER, phase: "Active", deadline: NOW });
  const old = await sample({
    address: FEES,
    phase: "Repaid",
    deadline: NOW + 1n,
    ended: NOW - 9n,
  });
  const recent = await sample({
    address: MINT,
    phase: "Defaulted",
    deadline: NOW - 50n,
    ended: NOW - 1n,
  });
  const gone = await sample({
    address: LEND_SOL.L,
    phase: "Cancelled",
    ended: NOW - 5n,
  });
  const all = [old, gone, open, active, recent, due];
  const labels = (o: LoanOrder) =>
    sortLoans(all, NOW, o).map((l) => phaseLabel(l, NOW));
  assert.deepEqual(labels("current"), [
    "Overdue",
    "Active",
    "Open",
    "Defaulted",
    "Cancelled",
    "Repaid",
  ]);
  assert.deepEqual(labels("recent"), [
    "Defaulted",
    "Cancelled",
    "Repaid",
    "Open",
    "Overdue",
    "Active",
  ]);
  assert.deepEqual(labels("status"), [
    "Active",
    "Cancelled",
    "Defaulted",
    "Open",
    "Overdue",
    "Repaid",
  ]);
  assert.equal(phaseLabel(due, NOW - 1n), "Active");
});

test("the offer filter names what the reader would do", async () => {
  const loans = await Promise.all(
    KINDS.map(async (k) => (await world(k, "Open")).loan),
  );
  const [askSol, askUsdc, giveSol, giveUsdc] = loans;
  for (const [filter, expected] of [
    ["all", loans],
    ["lender-0", [askSol]],
    ["lender-1", [askUsdc]],
    ["borrower-0", [giveSol]],
    ["borrower-1", [giveUsdc]],
  ] as const)
    assert.deepEqual(
      loans.filter((l) => matchesFilter(l, filter)),
      expected,
    );
});

// ------------------------------------------------------------ new offers and transport
test("creation uses fresh random ids, skips used addresses and validates the terms", async () => {
  const net = new Devnet();
  const rpc = net.rpc();
  const [a, b] = [
    await newLoan(rpc, MAKER, LEND_USDC.terms),
    await newLoan(rpc, MAKER, LEND_USDC.terms),
  ];
  assert.notEqual(a.id, b.id);
  assert.equal(a.address, (await loanPda(MAKER, a.id))[0]);
  assert.deepEqual([a.lender, a.borrower, a.maker], [MAKER, undefined, MAKER]);
  let used = 2;
  const account = net.account.bind(net);
  net.account = (key) =>
    key === LOAN_PROGRAM || used-- <= 0
      ? account(key)
      : raw(Buffer.alloc(129), LOAN_PROGRAM, 1n);
  await newLoan(rpc, MAKER, LEND_USDC.terms);
  assert.equal(used, -1);
  used = Infinity;
  await assert.rejects(
    newLoan(rpc, MAKER, LEND_USDC.terms),
    /Could not allocate/,
  );
  await assert.rejects(
    newLoan(rpc, MAKER, { ...LEND_USDC.terms, duration: 0n }),
  );
});

test("uncertain submission is not retried on rate limits", async (t) => {
  let requests = 0;
  t.mock.method(globalThis, "fetch", async () => {
    requests++;
    return new Response(null, { status: 429 });
  });
  await assert.rejects(
    new DevnetRpc().call("sendTransaction", ["fixture"]),
    /429/,
  );
  assert.equal(requests, 1);
});
