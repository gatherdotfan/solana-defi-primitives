import { test } from "node:test";
import assert from "node:assert/strict";
import {
  AccountRole,
  address,
  getAddressEncoder,
  getBase58Decoder,
  type Address,
} from "@solana/kit";
import { SYSTEM, MAX_U64 } from "../src/vault";
import { DevnetRpc, type Account } from "../src/rpc";
import {
  LOAN,
  USDC,
  TOKEN,
  REVENUE,
  RECOVERY,
  ata,
  loanPda,
  repaymentPda,
  decodeLoan,
  tokenAccount,
  buildLoan,
  fee,
  units,
  money,
  creationTerms,
  termBytes,
  type Asset,
  type Op,
} from "../src/loan-wire";
import {
  newLoan,
  simulateLoan,
  revalidatePlan,
  discover,
  eligible,
  maintenance,
  originalTerms,
  planLoan,
  unchanged,
} from "../src/loan-data";
import { parseRate, formatRate, repaymentFor } from "../src/loan-interest";
import { loanSummary, solCosts } from "../src/review";
import { phaseLabel, sortLoans, type LoanOrder } from "../src/loan-sort";
import { countdown } from "../src/loan-clock";
import { reviewRows, debit, loanMessage } from "../src/loan-screen";
const B = address("3n8sBwM63yBwUeoq1yTgiCg1ihsLtpmMeDryZW3E1bmq"),
  N = address("83mWTManrJ9VY7uk53oSgVcCYudSY3keFcjA8iyK1JeU"),
  F = address("7WUn1YVXkBmsG1wBg2zpbVRCEqKfLVQXqvKRgtNA7oqq");
const encode = (a: Address) => getAddressEncoder().encode(a);
function raw(d: Buffer, owner: Address = LOAN, lamports = 1100): Account {
  return {
    owner,
    executable: false,
    lamports,
    data: [d.toString("base64"), "base64"],
  };
}
function token(owner: Address, n = 0n) {
  const d = Buffer.alloc(165);
  d.set(encode(USDC));
  d.set(encode(owner), 32);
  d.writeBigUInt64LE(n, 64);
  d[108] = 1;
  return d;
}
async function fixture(
  pt: Asset = 0,
  ct: Asset = 0,
  status = 0,
  allowed: Address = SYSTEM,
) {
  const id = 179785401113300n,
    [L, bump] = await loanPda(B, id),
    active = [1, 4, 5].includes(status);
  assert.equal(L, "77Bm2WN7FruonASwCTSVKMeFwVVvXobnZeuNb7uW6ghT");
  const d = Buffer.alloc(status < 2 ? 224 : 144);
  d.write(status < 2 ? "SOLOLOAN" : "SOLOEND1");
  d[8] = bump;
  d[9] = status;
  d[10] = pt;
  d[11] = ct;
  d.set(encode(B), 16);
  if (active) d.set(encode(N), 48);
  d.writeBigUInt64LE(id, 80);
  d.set(encode(F), status < 2 ? 192 : 96);
  if (status < 2) {
    [
      101n,
      200n,
      99n,
      300n,
      60n,
      active ? 240n : 0n,
      active ? 300n : 0n,
      700n,
    ].forEach((value, i) => d.writeBigUInt64LE(value, 88 + i * 8));
    d.set(encode(allowed), 160);
  } else d.writeBigInt64LE(299n, 88);
  return { L, d, l: await decodeLoan(L, raw(d)) };
}
function rpcFor(
  L: Address,
  d: Buffer,
  extra: Map<Address, Account> = new Map(),
) {
  const mint = Buffer.alloc(82);
  mint[44] = 6;
  mint[45] = 1;
  const time = Buffer.alloc(40);
  time.writeBigInt64LE(250n, 32);
  const account = async (k: Address) =>
    k === L
      ? raw(d)
      : k === USDC
        ? raw(mint, TOKEN)
        : k.startsWith("SysvarC1ock")
          ? raw(time, address("Sysvar1111111111111111111111111111111111111"))
          : (extra.get(k) ?? null);
  return Object.assign(new DevnetRpc(), {
    account,
    accounts: (keys: Address[]) => Promise.all(keys.map(account)),
    assertDevnet: async (p: Address) => assert.equal(p, LOAN),
    reserve: async (n: number) => (n === 165 ? 800n : 700n),
  });
}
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

test("offer and funding summaries distinguish current debits from repayment for every asset pair", async () => {
  for (const pt of [0, 1] as const)
    for (const ct of [0, 1] as const) {
      const { L, l, d } = await fixture(pt, ct);
      const rpc = rpcFor(L, d);
      const state = await newLoan(rpc, B, { ...l.terms!, repayment: 102n });
      const creation = await planLoan(rpc, "create", B, state);
      const quote = loanSummary(creation, 1n);
      const facts = new Map(quote.facts);
      assert.equal(facts.get("Lock now"), money(200n, ct));
      assert.equal(facts.get("Receive if funded"), money(101n, pt));
      assert.equal(facts.get("Full-term interest"), "0.01% · " + money(1n, pt));
      assert.equal(facts.get("Repay once"), money(102n, pt));
      assert.equal(debit(creation) - quote.rent, ct ? 0n : 200n);
      assert.equal(facts.get("Lender pays"), money(103n, pt));
      assert.equal(facts.get("Includes 1% fee"), money(2n, pt));
      assert(quote.collateralRisk);
      assert.throws(() => loanSummary(creation, 0n));
      const funding = await planLoan(rpc, "fund", N, l);
      const lender = new Map(loanSummary(funding).facts);
      assert.equal(lender.get("Origination fee · 1%"), money(2n, pt));
      assert.equal(lender.get("You pay now"), money(103n, pt));
      assert.equal(lender.get("Borrower"), B);
      assert.equal(lender.get("Repayment due"), money(99n, pt));
      assert.equal(debit(funding) - funding.rent, pt ? 0n : 103n);
    }
});

test("third-party repayment discloses both parties and the original exact debt", async () => {
  const { L, l, d } = await fixture(0, 1, 1);
  const review = loanSummary(await planLoan(rpcFor(L, d), "repay", F, l));
  const facts = new Map(review.facts);
  assert.equal(facts.get("You pay now"), "0.000000099 SOL");
  assert.equal(facts.get("Borrower you’re paying for"), B);
  assert.equal(facts.get("Lender"), N);
  assert.match(review.note, /Only the borrower gets the collateral/);
});

test("cleanup summaries show the original rent payer or treasury even for a different submitter", async () => {
  const { L, l, d } = await fixture(0, 1);
  const H = await repaymentPda(L);
  const rpc = rpcFor(
    L,
    d,
    new Map([
      [await ata(L), raw(token(L, 217n), TOKEN)],
      [await ata(H), raw(token(H), TOKEN)],
    ]),
  );
  const { items } = await maintenance(rpc, l);
  assert.deepEqual(
    items.map((i) => i.op),
    ["sweepSol", "sweepCollateral", "closePayment"],
  );
  for (const item of items) {
    const plan = await planLoan(rpc, item.op, B, l, item);
    const review = loanSummary(plan);
    assert.equal(review.facts[0][1], money(item.amount, item.token ? 1 : 0));
    assert.equal(review.facts[1][1], item.op === "closePayment" ? F : RECOVERY);
    assert.equal(debit(plan), plan.rent);
  }
});

test("SOL and USDC exact units, checked fee ceiling and overflow", () => {
  assert.equal(units("0.000000001", 0), 1n);
  assert.equal(units("0.000001", 1), 1n);
  assert.equal(units("18446744073709.551615", 1), MAX_U64);
  assert.equal(money(9007199254740993n, 1), "9007199254.740993 USDC");
  for (const bad of ["0", "-1", "1e4", "0.0000001", "18446744073709.551616"])
    assert.throws(() => units(bad, 1));
  assert.deepEqual([1n, 99n, 100n, 101n, 10001n].map(fee), [
    1n,
    1n,
    1n,
    2n,
    101n,
  ]);
  assert.throws(() => fee(MAX_U64));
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

test("existing below-principal repayments are displayed and payable unchanged", async () => {
  const { L, d, l } = await fixture(0, 0, 1);
  const plan = await planLoan(rpcFor(L, d), "repay", B, l);
  const rows = new Map(await reviewRows(plan));
  assert.equal(rows.get("Principal"), "0.000000101 SOL");
  assert.equal(rows.get("Exact repayment"), "0.000000099 SOL");
  assert.equal(rows.get("You pay now"), rows.get("Exact repayment"));
  assert(!rows.has("Term interest rate"));
  assert.equal(debit(plan), 99n);
});

test("reject noncanonical loan and receipt data, wrong program, role, phase, asset and bump", async () => {
  const { L, d } = await fixture();
  for (const a of [
    null,
    raw(d, TOKEN),
    raw(d.subarray(0, 144)),
    raw(Buffer.concat([d, Buffer.of(1)])),
    { ...raw(d), executable: true },
  ])
    await assert.rejects(decodeLoan(L, a));
  for (const i of [0, 8, 9, 10, 11, 12, 16, 48, 80, 128, 136, 152]) {
    const bad = Buffer.from(d);
    bad[i] ^= 7;
    await assert.rejects(decodeLoan(L, raw(bad)));
  }
  await assert.rejects(decodeLoan(B, raw(d)));
  for (const status of [2, 3, 4, 5]) {
    const receipt = await fixture(0, 1, status);
    assert.equal(receipt.l.terms, undefined);
    receipt.d[136] = 1;
    await assert.rejects(decodeLoan(L, raw(receipt.d)));
  }
  await assert.rejects(fixture(1, 1, 1, F));
});
test("role messages and eligibility follow both sides of the exact on-chain deadline", async () => {
  const { l } = await fixture(0, 1, 1);
  const { l: offer } = await fixture(1, 0, 0, N);
  assert.match(
    loanMessage(l, N, 299n),
    /Waiting for repayment.*0.000000099 SOL by .*UTC.*claim 0.0002 USDC/,
  );
  assert.match(
    loanMessage(l, B, 299n),
    /Repay 0.000000099 SOL before .*UTC to recover your 0.0002 USDC/,
  );
  assert.match(loanMessage(l, F, 299n), /neither the borrower nor the lender/);
  assert.deepEqual(eligible(l, F, 299n), ["repay"]);
  assert.deepEqual(eligible(l, B, 299n), ["repay"]);
  assert.deepEqual(eligible(l, N, 299n), []);
  assert.deepEqual(eligible(offer, B, 299n), ["cancel"]);
  assert.deepEqual(eligible(offer, N, 299n), ["fund"]);
  for (const time of [300n, 301n]) {
    assert.match(
      loanMessage(l, N, time),
      /Repayment deadline passed.*claim 0.0002 USDC.*defaulted/,
    );
    assert.match(
      loanMessage(l, B, time),
      /repayment window has closed.*lender can claim/,
    );
    for (const wallet of [B, N, F]) {
      assert.deepEqual(eligible(l, wallet, time), ["claim"]);
      assert.deepEqual(eligible(offer, wallet, time), ["expire"]);
    }
  }
  for (const [index, phase] of [
    "Cancelled",
    "Expired",
    "Repaid",
    "Defaulted",
  ].entries()) {
    const receipt = await fixture(0, 1, index + 2);
    assert.match(loanMessage(receipt.l, B, 301n), new RegExp("^" + phase));
    assert.deepEqual(eligible(receipt.l, N, 301n), []);
  }
  assert.equal(countdown(90061n), "1d 01:01:01");
  assert.equal(countdown(1n), "00:00:01");
});

test("signing rechecks expiry and maturity from the same confirmed bank as the loan", async () => {
  for (const op of ["fund", "repay"] as const) {
    const { L, l, d } = await fixture(0, 0, op === "fund" ? 0 : 1);
    const payer = op === "fund" ? N : B;
    const rpc = rpcFor(L, d);
    const plan = await planLoan(rpc, op, payer, l);
    const original = rpc.accounts;
    rpc.accounts = async (keys) => {
      const result = await original(keys);
      if (keys[0] === L) {
        assert.match(keys[1], /^SysvarC1ock/);
        const time = Buffer.alloc(40);
        time.writeBigInt64LE(300n, 32);
        result[1] = raw(
          time,
          address("Sysvar1111111111111111111111111111111111111"),
        );
      }
      return result;
    };
    await assert.rejects(
      revalidatePlan(rpc, plan, payer),
      /no longer available/,
    );
  }
});

test("deadline and maturity are exclusive, restrictions bind and changed terms stop funding", async () => {
  const { l } = await fixture(1, 1, 0, N);
  assert.deepEqual(eligible(l, F, 299n), []);
  assert.deepEqual(eligible(l, N, 299n), ["fund"]);
  assert.deepEqual(eligible(l, B, 299n), ["cancel"]);
  assert.deepEqual(eligible(l, F, 300n), ["expire"]);
  unchanged(l, structuredClone(l));
  for (const change of [
    { principal: 100n },
    { allowed: F },
    { duration: 61n },
    { collateral: 201n },
    { deadline: 301n },
    { repayment: 101n },
    { principalAsset: 0 as Asset },
  ]) {
    assert.throws(
      () => unchanged(l, { ...l, terms: { ...l.terms!, ...change } }),
      /Loan changed/,
    );
  }
  const { l: active } = await fixture(1, 1, 1);
  assert.throws(() => unchanged(l, active));
  assert.deepEqual(eligible(active, N, 299n), []);
  assert.deepEqual(eligible(active, B, 299n), ["repay"]);
  assert.deepEqual(eligible(active, F, 300n), ["claim"]);
});
for (const pt of [0, 1] as const)
  for (const ct of [0, 1] as const)
    test("Exact entry and settlement metas for " + pt + "/" + ct, async () => {
      const { l, L, d } = await fixture(pt, ct);
      const owner = { ...l, rentPayer: B };
      const { l: active } = await fixture(pt, ct, 1);
      const [b, n, c, r] = await Promise.all([B, N, L, REVENUE].map(ata));
      const create = (await buildLoan("create", owner, B)).instruction;
      const fund = (await buildLoan("fund", l, N)).instruction;
      const keys = (ix: typeof create) => ix.accounts!.map((a) => a.address);
      assert.deepEqual(keys(create), [
        L,
        B,
        B,
        SYSTEM,
        ...(ct ? [b, c, USDC, TOKEN] : []),
      ]);
      assert.deepEqual(keys(fund), [
        L,
        N,
        B,
        REVENUE,
        SYSTEM,
        ...(pt ? [n, b, r, USDC, TOKEN] : []),
      ]);
      assert.equal(create.accounts![1].role, AccountRole.WRITABLE_SIGNER);
      assert.equal(create.accounts![2].role, AccountRole.WRITABLE_SIGNER);
      const wire = Buffer.concat([
        Buffer.of(0),
        d.subarray(80, 88),
        d.subarray(10, 12),
        d.subarray(88, 128),
        d.subarray(160, 192),
        Buffer.of(0, 0),
      ]);
      assert.deepEqual(Buffer.from(create.data!), wire);
      assert.deepEqual(creationTerms(wire, B), l.terms);
      wire[0] = 3;
      assert.deepEqual(Buffer.from(fund.data!), wire);
      for (const [op, tag] of [
        ["cancel", 1],
        ["expire", 2],
        ["claim", 5],
      ] as const) {
        const ix = (await buildLoan(op, op === "claim" ? active : l, B))
          .instruction;
        assert.deepEqual([...ix.data!], [tag]);
        assert.deepEqual(keys(ix), [
          L,
          op === "claim" ? N : B,
          ...(ct ? [c, op === "claim" ? n : b, USDC, TOKEN] : []),
        ]);
        assert.equal(
          ix.accounts![1].role,
          op === "cancel" ? AccountRole.WRITABLE_SIGNER : AccountRole.WRITABLE,
        );
      }
      const repay = (await buildLoan("repay", active, B)).instruction;
      assert.deepEqual(keys(repay), [
        L,
        B,
        N,
        B,
        SYSTEM,
        ...(pt ? [b, n] : []),
        ...(ct ? [c, b] : []),
        ...(pt || ct ? [USDC, TOKEN] : []),
      ]);
      assert.deepEqual([...repay.data!], [4, 0]);
      const plan = await planLoan(rpcFor(L, d), "fund", N, l);
      assert.equal(plan.instructions.length, pt ? 4 : 1);
      assert.equal(debit(plan), pt ? 2400n : 103n);
      if (pt)
        assert.deepEqual(keys(plan.instructions[1]), [
          N,
          b,
          B,
          USDC,
          SYSTEM,
          TOKEN,
        ]);
      assert(
        plan.instructions
          .slice(0, -1)
          .every((ix) => ix.data?.length === 1 && ix.data[0] === 1),
      );
    });
test("repayment fallback is confined to wrong-owner USDC, never frozen, with fixed delivery", async () => {
  const { L, d, l } = await fixture(1, 1, 1),
    H = await repaymentPda(L),
    n = await ata(N),
    h = await ata(H),
    b = await ata(B),
    c = await ata(L);
  const lender = token(F),
    accounts = new Map([[n, raw(lender, TOKEN)]]);
  const rpc = rpcFor(L, d, accounts);
  const plan = await planLoan(rpc, "repay", B, l);
  assert(plan.fallback);
  assert(!plan.owners.has(N));
  const ix = plan.instructions.at(-1)!;
  assert.deepEqual([...ix.data!], [4, 1]);
  assert.deepEqual(
    ix.accounts!.map((a) => a.address),
    [L, B, N, B, SYSTEM, b, n, H, h, c, b, USDC, TOKEN],
  );
  assert(
    (await reviewRows(plan)).some(
      ([label, value]) => label === "Payment destination" && value === h,
    ),
  );
  lender[108] = 2;
  accounts.set(n, raw(lender, TOKEN));
  await assert.rejects(planLoan(rpc, "repay", B, l), /frozen/);
  for (const i of [0, 72, 108, 109, 121, 129]) {
    const bad = token(L);
    bad[i] ^= 1;
    assert.throws(() => tokenAccount(raw(bad, TOKEN), L, true));
  }
  accounts.delete(n);
  assert.equal((await planLoan(rpc, "repay", B, l)).fallback, false);
  accounts.set(n, raw(token(N), TOKEN));
  assert.equal((await planLoan(rpc, "repay", B, l)).fallback, false);
  const receipt = await fixture(1, 1, 4);
  receipt.d.writeBigUInt64LE(99n, 136);
  const paid = await decodeLoan(L, raw(receipt.d));
  accounts.set(h, raw(token(H, 101n), TOKEN));
  const deliveryRpc = rpcFor(L, receipt.d, accounts);
  const { items } = await maintenance(deliveryRpc, paid);
  const item = items.find((a) => a.op === "deliver")!;
  assert.equal(item.destination, n);
  assert.equal(items.find((a) => a.op === "sweepPayment")?.amount, 2n);
  assert(!items.some((a) => a.op === "closePayment"));
  const delivery = await planLoan(deliveryRpc, "deliver", F, paid, item);
  assert.deepEqual(
    delivery.instructions.at(-1)!.accounts!.map((a) => a.address),
    [L, H, h, n, USDC, TOKEN],
  );
  await assert.rejects(
    planLoan(deliveryRpc, "deliver", F, paid, { ...item, destination: F }),
  );
});
test("surplus excludes rent, refund, pledge and pending payment. Cleanup pays only rent payer", async () => {
  const { L, l, d } = await fixture(0, 1),
    c = await ata(L),
    H = await repaymentPda(L),
    h = await ata(H),
    r = await ata(RECOVERY);
  const rpc = rpcFor(
    L,
    d,
    new Map([
      [c, raw(token(L, 217n), TOKEN)],
      [h, raw(token(H), TOKEN)],
    ]),
  );
  const { items } = await maintenance(rpc, l);
  assert.deepEqual(
    items.map((i) => [i.op, i.amount, i.destination]),
    [
      ["sweepSol", 400n, RECOVERY],
      ["sweepCollateral", 17n, r],
      ["closePayment", 800n, F],
    ],
  );
  const native = await fixture();
  assert.equal(
    (await maintenance(rpcFor(L, native.d), native.l)).items[0].amount,
    200n,
  );
  const closed = await fixture(1, 1, 4);
  closed.d.writeBigUInt64LE(300n, 128);
  const paid = await decodeLoan(L, raw(closed.d));
  assert.deepEqual(
    (await maintenance(rpcFor(L, closed.d), paid)).items.map((i) => i.amount),
    [300n, 100n],
  );
  const expected: [Op, number[], Address[]][] = [
    ["refund", [7], [L, F]],
    ["closePayment", [8, 2], [L, F, H, h, TOKEN]],
    ["closeCollateral", [8, 1], [L, F, c, TOKEN]],
    ["sweepSol", [6, 0], [L, RECOVERY]],
    ["sweepCollateral", [6, 1], [L, c, r, USDC, TOKEN]],
    ["sweepPayment", [6, 2], [L, H, h, r, USDC, TOKEN]],
    ["deliver", [9], [L, H, h, await ata(N), USDC, TOKEN]],
  ];
  for (const [op, tag, keys] of expected) {
    const { instruction } = await buildLoan(op, paid, F);
    assert.deepEqual([...instruction.data!], tag);
    assert.deepEqual(
      instruction.accounts!.map((a) => a.address),
      keys,
    );
  }
});
test("funding deadlines use chain times across assets and a stable address tie-break", async () => {
  const { l } = await fixture();
  const early = {
    ...l,
    address: N,
    terms: { ...l.terms!, deadline: 200n, principalAsset: 1 as const },
  };
  const late = { ...l, address: B, terms: { ...l.terms!, deadline: 300n } };
  const tied = { ...late, address: F };
  const source = [tied, early, late];
  assert.deepEqual(sortLoans(source, 100n, "soonest"), [early, late, tied]);
  assert.deepEqual(sortLoans([...source].reverse(), 100n, "latest"), [
    late,
    tied,
    early,
  ]);
  assert.deepEqual(source, [tied, early, late]);
});

test("my loans orders displayed statuses and closes by receipt time, never an unfunded deadline", async () => {
  const open = (await fixture()).l;
  const active = (await fixture(0, 0, 1)).l;
  const closed = { ...(await fixture(0, 0, 2)).l, ended: 100n };
  const repaid = { ...(await fixture(0, 0, 4)).l, ended: 199n };
  const expired = { ...open, terms: { ...open.terms!, deadline: 244n } };
  const due = { ...active, maturity: 250n };
  const pending = { ...repaid, pending: 1n, ended: 180n };
  const all = [repaid, pending, closed, expired, due, open, active];
  const labels = (order: LoanOrder) =>
    sortLoans(all, 250n, order).map((l) => phaseLabel(l, 250n));
  assert.deepEqual(labels("current").slice(0, 2).sort(), ["Active", "Open"]);
  assert.deepEqual(labels("recent").slice(0, 3), [
    "Repaid",
    "Delivery pending",
    "Cancelled",
  ]);
  assert.deepEqual(labels("status"), [
    "Active",
    "Cancelled",
    "Delivery pending",
    "Offer expired",
    "Open",
    "Past due",
    "Repaid",
  ]);
});

test("wallet and public discovery reject unrelated or restricted results and deduplicate", async () => {
  const { L, d } = await fixture(),
    rpc = rpcFor(L, d);
  const rpcStub = Object.assign(rpc, {
    call: async () => [{ pubkey: L, account: raw(d) }],
  });
  assert.equal((await discover(rpcStub, B)).loans.length, 1);
  await assert.rejects(discover(rpcStub, N));
  assert.equal((await discover(rpcStub)).loans.length, 1);
  d.set(encode(F), 160);
  assert.equal((await discover(rpcStub, F, true)).loans.length, 1);
  await assert.rejects(discover(rpcStub, N, true), /unrelated/);
  d.writeBigInt64LE(250n, 112);
  assert.equal((await discover(rpcStub, F, true)).loans.length, 0);
  d.writeBigInt64LE(300n, 112);
  await assert.rejects(discover(rpcStub), /unrelated/);
  d.fill(0, 160, 192);
  d.writeBigInt64LE(250n, 112);
  assert.equal((await discover(rpcStub)).loans.length, 0);
});
test("archive uses only matching successful creation from finalized transaction history", async () => {
  const { L, d, l } = await fixture(0, 1, 4),
    t = (await fixture(0, 1)).l.terms!;
  const sig = "1".repeat(64),
    meta: { err: unknown } = { err: null };
  const msg = {
    accountKeys: [
      LOAN,
      L,
      B,
      F,
      SYSTEM,
      await ata(B),
      await ata(L),
      USDC,
      TOKEN,
    ],
    instructions: [
      {
        programIdIndex: 0,
        accounts: [1, 2, 3, 4, 5, 6, 7, 8],
        data: getBase58Decoder().decode(
          Uint8Array.of(0, ...termBytes(t), 0, 0),
        ),
      },
    ],
  };
  const rpc = Object.assign(rpcFor(L, d), {
    call: async (method: string) =>
      method === "getSignaturesForAddress"
        ? [{ signature: sig, err: null }]
        : { meta, transaction: { message: msg, signatures: [sig] } },
  });
  assert.deepEqual((await originalTerms(rpc, l))?.terms, t);
  meta.err = { failed: true };
  assert.equal(await originalTerms(rpc, l), undefined);
  meta.err = null;
  msg.accountKeys[0] = TOKEN;
  assert.equal(await originalTerms(rpc, l), undefined);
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
test("creation uses fresh automatic IDs and retains exact rent and units", async () => {
  const { L, l, d } = await fixture(0, 1);
  const rpc = rpcFor(L, d);
  const a = await newLoan(rpc, B, l.terms!),
    b = await newLoan(rpc, B, l.terms!);
  assert.notEqual(a.address, b.address);
  const plan = await planLoan(rpc, "create", B, a);
  assert.equal(plan.stateRent, 700n);
  assert.equal(plan.rent, 2300n);
  assert.equal(debit(plan), 2300n);
  await assert.rejects(
    planLoan(rpc, "create", B, { ...a, terms: { ...a.terms, deadline: 250n } }),
    /deadline/,
  );
});

test("pre-sign validation rejects a changed surplus and a switched wallet", async () => {
  const { L, l, d } = await fixture(0, 1);
  const custody = await ata(L);
  const accounts = new Map([[custody, raw(token(L, 217n), TOKEN)]]);
  const rpc = rpcFor(L, d, accounts);
  const item = (await maintenance(rpc, l)).items.find(
    (i) => i.op === "sweepCollateral",
  )!;
  const plan = await planLoan(rpc, item.op, F, l, item);
  await revalidatePlan(rpc, plan, F);
  await assert.rejects(revalidatePlan(rpc, plan, B), /Wallet changed/);
  accounts.set(custody, raw(token(L, 218n), TOKEN));
  await assert.rejects(
    revalidatePlan(rpc, plan, F),
    /Balance or destination changed/,
  );
});
test("pre-sign validation rejects changed repayment fallback and newly required ATA rent", async () => {
  const { L, l, d } = await fixture(1, 0, 1);
  const lender = await ata(N);
  const accounts = new Map([[lender, raw(token(N), TOKEN)]]);
  const rpc = rpcFor(L, d, accounts);
  const plan = await planLoan(rpc, "repay", B, l);
  await revalidatePlan(rpc, plan, B);
  accounts.set(lender, raw(token(F), TOKEN));
  await assert.rejects(
    revalidatePlan(rpc, plan, B),
    /destination or account rent changed/,
  );
  accounts.delete(lender);
  await assert.rejects(
    revalidatePlan(rpc, plan, B),
    /destination or account rent changed/,
  );
});

test("Loan simulation errors explain funding cost for both v1 preparation and final simulation", async () => {
  const { L, l, d } = await fixture(1, 0);
  const rpc = rpcFor(
    L,
    d,
    new Map([[await ata(N), raw(token(N, 103n), TOKEN)]]),
  );
  const plan = await planLoan(rpc, "fund", N, l);
  const expected =
    /Funding requires 0\.000103 USDC \(principal plus origination fee\)/;
  const rawError =
    'Simulation failed: {"InstructionError":[3,{"Custom":8}]} Program logs';
  const prepare = rpc.prepare.bind(rpc);
  rpc.prepare = async () => {
    throw Error(rawError);
  };
  await assert.rejects(
    simulateLoan(rpc, plan, 1),
    (e) =>
      e instanceof Error &&
      expected.test(e.message) &&
      !e.message.includes("Program logs"),
  );
  rpc.prepare = async () => ({
    transaction: {} as never,
    lastValidBlockHeight: 1,
    lifetime: { slot: 1, hash: "1".repeat(32) },
  });
  rpc.simulate = async () => ({
    err: { InstructionError: [3, { Custom: 8 }] },
    logs: ["Program logs"],
  });
  await assert.rejects(simulateLoan(rpc, plan, 0), expected);
  rpc.prepare = async () => {
    throw Error("RPC unavailable");
  };
  await assert.rejects(simulateLoan(rpc, plan, 1), /RPC unavailable/);
  rpc.prepare = prepare;
});

test("insufficient USDC names the exact shortage before simulation, including lender fee", async () => {
  const { L, l, d } = await fixture(1, 0);
  const accounts = new Map<Address, Account>();
  const rpc = rpcFor(L, d, accounts);
  const plan = await planLoan(rpc, "fund", N, l);
  let prepares = 0;
  rpc.prepare = async () => {
    prepares++;
    throw Error("unexpected simulation");
  };
  await assert.rejects(
    simulateLoan(rpc, plan, 1),
    /Funding needs 0\.000103 USDC, including the origination fee\. Add 0\.000103 USDC/,
  );
  accounts.set(await ata(N), raw(token(N, 101n), TOKEN));
  await assert.rejects(simulateLoan(rpc, plan, 0), /Add 0\.000002 USDC/);
  assert.equal(prepares, 0);
});
