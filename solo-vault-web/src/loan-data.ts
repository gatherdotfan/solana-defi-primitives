import {
  address,
  getBase58Encoder,
  signature,
  type Address,
  type Instruction,
} from "@solana/kit";
import { SYSTEM } from "./vault";
import { DevnetRpc, safeLamports, type Account } from "./rpc";
import {
  fee,
  money,
  LOAN,
  USDC,
  TOKEN,
  RECOVERY,
  ata,
  repaymentPda,
  loanPda,
  dataOf,
  check,
  decodeLoan,
  tokenAccount,
  creationTerms,
  termBytes,
  buildLoan,
  idempotent,
  party,
  maxTime,
  validateTerms,
  type Loan,
  type Terms,
  type Op,
  type Target,
} from "./loan-wire";

const clock = address("SysvarC1ock11111111111111111111111111111111");
export async function chainTime(rpc: DevnetRpc) {
  return decodeClock(await rpc.account(clock));
}
function decodeClock(account: Account | null) {
  const d = dataOf(
    account,
    address("Sysvar1111111111111111111111111111111111111"),
    40,
    "Devnet clock unavailable. Refresh to try again.",
  );
  return new DataView(d.buffer).getBigInt64(32, true);
}
export function eligible(l: Loan, payer: Address, now: bigint): Op[] {
  const t = l.terms;
  if (!t) return [];
  if (l.phase === "Open") {
    if (now >= t.deadline) return ["expire"];
    if (payer === l.borrower) return ["cancel"];
    if (
      party(payer) &&
      (t.allowed === SYSTEM || payer === t.allowed) &&
      now + t.duration <= maxTime
    )
      return ["fund"];
  }
  if (l.phase === "Active") {
    if (now >= l.maturity) return ["claim"];
    if (payer !== l.lender) return ["repay"];
  }
  return [];
}
export async function discover(
  rpc: DevnetRpc,
  wallet?: Address,
  offers = false,
) {
  await rpc.assertDevnet(LOAN);
  const groups = wallet
    ? offers
      ? [[{ dataSize: 224 }, { memcmp: { offset: 160, bytes: wallet } }]]
      : [224, 144].flatMap((dataSize) =>
          [16, 48].map((offset) => [
            { dataSize },
            { memcmp: { offset, bytes: wallet } },
          ]),
        )
    : [
        [
          { dataSize: 224 },
          { memcmp: { offset: 9, bytes: "1" } },
          { memcmp: { offset: 160, bytes: SYSTEM } },
        ],
      ];
  const [now, ...sets] = await Promise.all([
    chainTime(rpc),
    ...groups.map((filters) =>
      rpc.call<{ pubkey: string; account: Account }[]>("getProgramAccounts", [
        LOAN,
        { commitment: "confirmed", encoding: "base64", filters },
      ]),
    ),
  ]);
  const loans = await Promise.all(
    [...new Map(sets.flat().map((r) => [r.pubkey, r.account])).entries()].map(
      ([key, a]) => decodeLoan(address(key), a),
    ),
  );
  for (const l of loans)
    check(
      wallet
        ? offers
          ? l.terms?.allowed === wallet
          : l.borrower === wallet || l.lender === wallet
        : l.phase === "Open" && l.terms?.allowed === SYSTEM,
      "Devnet returned an unrelated loan.",
    );
  return {
    now,
    loans: loans
      .filter((l) =>
        offers
          ? l.phase === "Open" &&
            l.terms!.deadline > now &&
            l.borrower !== wallet
          : wallet || l.terms!.deadline > now,
      )
      .sort((a, b) => {
        const end = (l: Loan) =>
          l.terms ? l.maturity || l.terms.deadline : maxTime;
        return end(a) < end(b)
          ? -1
          : end(a) > end(b)
            ? 1
            : a.address.localeCompare(b.address);
      }),
  };
}
export function unchanged(previous: Loan, current: Loan) {
  const before = previous.terms && termBytes(previous.terms);
  const after = current.terms && termBytes(current.terms);
  check(
    previous.address === current.address &&
      previous.id === current.id &&
      previous.borrower === current.borrower &&
      previous.principalAsset === current.principalAsset &&
      previous.collateralAsset === current.collateralAsset &&
      previous.phase === current.phase &&
      previous.lender === current.lender &&
      previous.rentPayer === current.rentPayer &&
      previous.pending === current.pending &&
      previous.refund === current.refund &&
      previous.maturity === current.maturity &&
      (before ? after && before.every((b, i) => b === after[i]) : !after),
    "Loan changed since you opened it. Refresh and review the new state.",
  );
}
export async function readLoan(rpc: DevnetRpc, key: Address) {
  await rpc.assertDevnet(LOAN);
  // Read both from one confirmed bank so a pre-repayment loan cannot be
  // paired with a post-maturity clock from a different slot.
  const snapshot = await rpc.accounts([key, clock]);
  check(snapshot.length === 2, "Loan status unavailable.");
  return {
    loan: await decodeLoan(key, snapshot[0]),
    now: decodeClock(snapshot[1]),
  };
}
export async function balances(rpc: DevnetRpc, wallet: Address) {
  const accounts = await rpc.accounts([wallet, await ata(wallet)]);
  check(accounts.length === 2, "Wallet balances unavailable.");
  const [sol, usdc] = accounts;
  return {
    sol: safeLamports(sol?.lamports ?? 0),
    usdc: usdc ? tokenAccount(usdc, wallet).amount : 0n,
  };
}
const empty = (a: Account | null) =>
  !a || (a.owner === SYSTEM && !a.executable && a.data[0] === "");
export type Maintenance = {
  op: Op;
  amount: bigint;
  destination: Address;
  token: boolean;
  source: Address;
};
export async function maintenance(rpc: DevnetRpc, l: Loan) {
  const L = l.address,
    H = await repaymentPda(L),
    keys = await Promise.all([ata(L), ata(H)]);
  const [rent, tokenRent, accounts] = await Promise.all([
    rpc.reserve(l.terms ? 224 : 144),
    rpc.reserve(165),
    rpc.accounts(keys),
  ]);
  check(
    accounts.length === keys.length,
    "Incomplete custody account response.",
  );
  const items: Maintenance[] = [],
    warnings: string[] = [];
  if (l.refund)
    items.push({
      op: "refund",
      amount: l.refund,
      destination: l.rentPayer,
      source: L,
      token: false,
    });
  if (l.pending)
    items.push({
      op: "deliver",
      amount: l.pending,
      destination: await ata(l.lender),
      source: keys[1],
      token: true,
    });
  const spare =
    l.balance -
    rent -
    l.refund -
    (l.collateralAsset ? 0n : (l.terms?.collateral ?? 0n));
  if (spare > 0n)
    items.push({
      op: "sweepSol",
      amount: spare,
      source: L,
      destination: RECOVERY,
      token: false,
    });
  for (const [i, account] of accounts.entries()) {
    if (!account || empty(account)) continue;
    const reserved = i
      ? l.pending
      : l.collateralAsset
        ? (l.terms?.collateral ?? 0n)
        : 0n;
    try {
      const { amount } = tokenAccount(account, i ? H : L, true);
      check(amount >= reserved);
      if (amount > reserved)
        items.push({
          op: i ? "sweepPayment" : "sweepCollateral",
          source: keys[i],
          amount: amount - reserved,
          destination: await ata(RECOVERY),
          token: true,
        });
      if (!amount && !reserved) {
        const proceeds = safeLamports(account.lamports);
        items.push({
          op: i ? "closePayment" : "closeCollateral",
          amount: proceeds < tokenRent ? proceeds : tokenRent,
          source: keys[i],
          destination: l.rentPayer,
          token: false,
        });
      }
    } catch {
      warnings.push(
        (i ? "Repayment" : "Collateral") +
          " custody is unavailable. Check its token state before proceeding.",
      );
    }
  }
  return { items, warnings };
}
export async function newLoan(
  rpc: DevnetRpc,
  payer: Address,
  values: Omit<Terms, "id">,
) {
  await rpc.assertDevnet(LOAN);
  for (let attempt = 0; attempt < 5; attempt++) {
    const id = crypto.getRandomValues(new BigUint64Array(1))[0],
      terms = { ...values, id };
    validateTerms(terms, payer);
    const [address] = await loanPda(payer, id);
    if (!(await rpc.account(address)))
      return {
        address,
        borrower: payer,
        rentPayer: payer,
        lender: SYSTEM,
        terms,
        principalAsset: terms.principalAsset,
        collateralAsset: terms.collateralAsset,
      };
  }
  throw Error("Could not allocate a new loan address. Try again.");
}
export async function planLoan(
  rpc: DevnetRpc,
  op: Op,
  payer: Address,
  target: Loan | Target,
  shown?: Maintenance,
) {
  let state = target,
    rent = 0n,
    fallback = false,
    maintenanceItem: Maintenance | undefined;
  if (op === "create") {
    const [now, reserve, existing] = await Promise.all([
      chainTime(rpc),
      rpc.reserve(224),
      rpc.account(target.address),
    ]);
    check(!existing, "Loan address occupied. Review a new offer.");
    check(
      target.terms &&
        target.terms.deadline > now &&
        now + target.terms.duration <= maxTime,
      "Use a future funding deadline and valid duration.",
    );
    rent = reserve;
  } else {
    check("phase" in target);
    const { loan, now } = await readLoan(rpc, target.address);
    unchanged(target, loan);
    state = loan;
    if (shown) {
      const { items } = await maintenance(rpc, loan);
      maintenanceItem = items.find((item) => item.op === op);
      check(
        maintenanceItem &&
          maintenanceItem.amount === shown.amount &&
          maintenanceItem.destination === shown.destination &&
          maintenanceItem.source === shown.source,
        "Balance or destination changed. Refresh before continuing.",
      );
    } else
      check(
        eligible(loan, payer, now).includes(op),
        "This action is no longer available for this wallet or deadline. Refresh the loan.",
      );
    if (op === "repay" && loan.principalAsset) {
      const a = await rpc.account(await ata(loan.lender));
      if (a && !empty(a))
        fallback = tokenAccount(a, loan.lender, false, true).wrong;
    }
  }
  const { instruction, owners, H } = await buildLoan(
    op,
    state,
    payer,
    fallback,
  );
  const instructions: Instruction[] = [];
  const stateRent = rent;
  if (owners.size) {
    const [accounts, minimum] = await Promise.all([
      rpc.accounts([USDC, ...owners.values()]),
      rpc.reserve(165),
    ]);
    check(accounts.length === owners.size + 1);
    const mint = dataOf(accounts[0], TOKEN, 82, "Invalid devnet USDC mint.");
    check(
      mint[44] === 6 && mint[45] === 1,
      "Unexpected devnet USDC mint configuration.",
    );
    let i = 1;
    for (const [owner, canonical] of owners) {
      const a = accounts[i++];
      if (a && !empty(a))
        tokenAccount(a, owner, owner === state.address || owner === H);
      else {
        const topUp = minimum - safeLamports(a?.lamports ?? 0);
        if (topUp > 0n) rent += topUp;
      }
      instructions.push(idempotent(payer, owner, canonical));
    }
  }
  instructions.push(instruction);
  return {
    op,
    payer,
    state,
    instructions,
    rent,
    stateRent,
    fallback,
    maintenanceItem,
    owners,
    H,
  };
}

// Revalidate the exact reviewed plan immediately before requesting a signature.
// A changed destination, fallback mode or account-rent estimate needs new consent.
export async function revalidatePlan(
  rpc: DevnetRpc,
  plan: Awaited<ReturnType<typeof planLoan>>,
  payer: Address,
) {
  check(payer === plan.payer, "Wallet changed. Review again.");
  const current = await planLoan(
    rpc,
    plan.op,
    payer,
    plan.state,
    plan.maintenanceItem,
  );
  check(
    current.fallback === plan.fallback && current.rent === plan.rent,
    "Payment destination or account rent changed. Refresh and review again.",
  );
  check(
    current.instructions.length === plan.instructions.length &&
      current.instructions.every((ix, i) => {
        const previous = plan.instructions[i];
        return (
          ix.programAddress === previous.programAddress &&
          ix.accounts?.length === previous.accounts?.length &&
          ix.accounts?.every(
            (a, n) =>
              a.address === previous.accounts![n].address &&
              a.role === previous.accounts![n].role,
          ) &&
          ix.data?.length === previous.data?.length &&
          ix.data?.every((b, n) => b === previous.data![n])
        );
      }),
    "Transaction changed. Refresh and review again.",
  );
}

// Only successful finalized top-level creates matching this permanent receipt
// are authoritative. Never reconstruct terms from transfers or receipt balances.
type Tx = {
  meta: {
    err: unknown;
    loadedAddresses?: { writable: string[]; readonly: string[] };
  };
  transaction: {
    signatures: string[];
    message: {
      accountKeys: string[];
      instructions: {
        programIdIndex: number;
        accounts: number[];
        data: string;
      }[];
    };
  };
};
export async function originalTerms(rpc: DevnetRpc, l: Loan) {
  const history = await rpc.call<{ signature: string; err: unknown }[]>(
    "getSignaturesForAddress",
    [l.address, { limit: 50, commitment: "finalized" }],
  );
  for (const entry of history
    .reverse()
    .filter((row) => row.err === null)
    .slice(0, 8)) {
    const sig = signature(entry.signature);
    const tx = await rpc.call<Tx | null>("getTransaction", [
      sig,
      {
        commitment: "finalized",
        encoding: "json",
        maxSupportedTransactionVersion: 1,
      },
    ]);
    if (!tx || tx.meta?.err !== null || tx.transaction.signatures[0] !== sig)
      continue;
    const m = tx.transaction.message,
      loaded = tx.meta.loadedAddresses;
    const keys = [
      ...m.accountKeys,
      ...(loaded?.writable ?? []),
      ...(loaded?.readonly ?? []),
    ];
    for (const ix of m.instructions) {
      if (keys[ix.programIdIndex] !== LOAN) continue;
      const a = ix.accounts.map((i) => keys[i]);
      if (
        a[0] !== l.address ||
        a[1] !== l.borrower ||
        a[2] !== l.rentPayer ||
        a[3] !== SYSTEM
      )
        continue;
      const data = Uint8Array.from(getBase58Encoder().encode(ix.data));
      if (data[0] !== 0) continue;
      const t = creationTerms(data, l.borrower);
      check(
        t.id === l.id &&
          t.principalAsset === l.principalAsset &&
          t.collateralAsset === l.collateralAsset &&
          (!l.pending || t.repayment === l.pending) &&
          (l.lender === SYSTEM ||
            t.allowed === SYSTEM ||
            t.allowed === l.lender),
      );
      return { terms: t, signature: sig };
    }
  }
}

// v1 resource estimation can fail inside prepare(), before the final simulation.
// Give both paths the same actionable message without exposing program logs.
export async function simulateLoan(
  rpc: DevnetRpc,
  plan: Awaited<ReturnType<typeof planLoan>>,
  version: 0 | 1,
) {
  const terms = plan.state.terms;
  const required = !terms
    ? 0n
    : plan.op === "fund" && terms.principalAsset === 1
      ? terms.principal + fee(terms.principal)
      : plan.op === "repay" && terms.principalAsset === 1
        ? terms.repayment
        : plan.op === "create" && terms.collateralAsset === 1
          ? terms.collateral
          : 0n;
  if (required) {
    const source = await rpc.account(await ata(plan.payer));
    const available =
      !source || empty(source) ? 0n : tokenAccount(source, plan.payer).amount;
    if (available < required) {
      const action =
        plan.op === "fund"
          ? "Funding"
          : plan.op === "repay"
            ? "Repayment"
            : "Collateral";
      throw new Error(
        `Not enough devnet USDC. ${action} needs ${money(required, 1)}${plan.op === "fund" ? ", including the origination fee" : ""}. This wallet has ${money(available, 1)}. Add ${money(required - available, 1)} to the connected wallet and try again. Nothing was sent.`,
      );
    }
  }
  const failure = () => {
    const t = plan.state.terms;
    const requirement = !t
      ? ""
      : plan.op === "fund"
        ? `Funding requires ${money(t.principal + fee(t.principal), t.principalAsset)} (principal plus origination fee). `
        : plan.op === "create"
          ? `Creation requires ${money(t.collateral, t.collateralAsset)} collateral. `
          : plan.op === "repay"
            ? `Repayment requires ${money(t.repayment, t.principalAsset)}. `
            : "";
    return new Error(
      "Simulation failed. Nothing was sent. " +
        requirement +
        "Keep enough SOL for account rent and network fees. Check this wallet’s available funds, USDC account status and the loan deadline, then retry.",
    );
  };
  let prepared;
  try {
    prepared = await rpc.prepare(plan.payer, plan.instructions, version, LOAN);
  } catch (error) {
    if (
      error instanceof Error &&
      error.message.startsWith("Simulation failed:")
    )
      throw failure();
    throw error;
  }
  const simulated = await rpc.simulate(prepared.transaction, false);
  if (simulated.err) throw failure();
  return { prepared, simulated };
}
