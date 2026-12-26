import { address, type Address, type Instruction } from "@solana/kit";
import { SYSTEM } from "./solana";
import { BrowsingOnly, DevnetRpc, safeLamports, type Account } from "./rpc";
import {
  LOAN,
  LOAN_SIZE,
  SOL_COIN,
  TOKEN,
  TOKEN_SIZE,
  TREASURY,
  USDC,
  USDC_COIN,
  acceptOffer,
  ata,
  cancelOffer,
  check,
  claimLoan,
  createAta,
  createOffer,
  dataOf,
  decodeLoan,
  endOf,
  ended,
  fee,
  loanPda,
  makerLocks,
  money,
  opposite,
  payOut,
  programErrors,
  refundDeposit,
  repayLoan,
  takerLocks,
  termBytes,
  tokenState,
  validateNewTerms,
  type Amount,
  type Asset,
  type Loan,
  type Target,
  type Terms,
  type TokenState,
} from "./loan-wire";

const clock = address("SysvarC1ock11111111111111111111111111111111");
function decodeClock(account: Account | null) {
  const d = dataOf(
    account,
    address("Sysvar1111111111111111111111111111111111111"),
    40,
    "Devnet clock unavailable. Refresh to try again.",
  );
  return new DataView(d.buffer).getBigInt64(32, true);
}

// finish: every payout that can work now, then the refund, in one transaction.
export type Op =
  | "create"
  | "cancel"
  | "accept"
  | "repay"
  | "claim"
  | "finish"
  | "payUsdc"
  | "paySol"
  | "refund";

export function roleOf(l: Loan, wallet: string) {
  const roles: ("Borrower" | "Lender")[] = [];
  // An open or cancelled offer has no borrower and no lender yet, only a maker.
  if (l.phase === "Open" || l.phase === "Cancelled") return roles;
  if (wallet && l.borrower === wallet) roles.push("Borrower");
  if (wallet && l.lender === wallet) roles.push("Lender");
  return roles;
}
// Actions that decide something. Payouts are listed by outstanding().
export function eligible(l: Loan, wallet: Address, now: bigint): Op[] {
  if (l.phase === "Open") return [l.maker === wallet ? "cancel" : "accept"];
  if (l.phase !== "Active") return [];
  // A late repayment works until the lender claims. The lender has no reason to repay itself.
  if (l.lender !== wallet || l.borrower === wallet)
    return l.lender === wallet && now >= l.deadline
      ? ["repay", "claim"]
      : ["repay"];
  return now >= l.deadline ? ["claim"] : [];
}

// Search results of one server can be old or incomplete. Ask both, take every
// address that either one knows, then read the accounts themselves.
// The same number is in server/index.mjs.
const OFFERS_OF_A_KIND = 100;
type Found = { rows?: [Address, Account][]; error?: unknown };
async function search(rpc: DevnetRpc, filters: unknown[]) {
  const ask = async (server: DevnetRpc): Promise<Found> => {
    try {
      const rows = await server.call<{ pubkey: string; account: Account }[]>(
        "getProgramAccounts",
        [LOAN, { commitment: "confirmed", encoding: "base64", filters }],
      );
      return { rows: rows.map((r) => [address(r.pubkey), r.account]) };
    } catch (error) {
      return { error };
    }
  };
  const second = rpc.witness && ask(rpc.witness);
  const main = await ask(rpc);
  let other = main;
  if (second) {
    // A slow second server must not hold back the list for long.
    let timer: ReturnType<typeof setTimeout> | undefined;
    const late = new Promise<Found>((resolve) => {
      if (main.rows) timer = setTimeout(() => resolve({}), 2500);
    });
    other = await Promise.race([second, late]);
    clearTimeout(timer);
  }
  if (!main.rows && !other.rows) throw main.error;
  return {
    rows: [...(main.rows ?? []), ...(other === main ? [] : (other.rows ?? []))],
    second: other === main ? [] : (other.rows ?? []),
    // Without a configured second server there is nothing to wait for.
    complete:
      !!main.rows && (!!other.rows || other.error instanceof BrowsingOnly),
  };
}
export async function discover(rpc: DevnetRpc, wallet?: Address) {
  await rpc.assertDevnet(LOAN);
  const size = { dataSize: LOAN_SIZE };
  const groups = wallet
    ? [47, 79].map((offset) => [size, { memcmp: { offset, bytes: wallet } }])
    : // Phase 1, open. "2" is the byte 1 in base58.
      [[size, { memcmp: { offset: 0, bytes: "2" } }]];
  const found = await Promise.all(groups.map((g) => search(rpc, g)));
  const known = new Map(found.flatMap((f) => f.rows).reverse());
  const keys = [...known.keys()];
  // Offers stay open until they are cancelled, so this list can become very
  // long. Then the search result is enough: the loan page reads the live state.
  const live = !!wallet || keys.length <= 100;
  // The app server accepts at most 20 accounts in one request.
  const batches: Address[][] = [];
  for (let i = 0; live && i < keys.length; i += 20)
    batches.push(keys.slice(i, i + 20));
  const [now, rent, ...accounts] = await Promise.all([
    rpc.account(clock).then(decodeClock),
    wallet ? rpc.reserve(LOAN_SIZE, false) : 0n,
    ...batches.map((batch) => rpc.accounts(batch)),
  ]);
  const current = live ? accounts.flat() : [...known.values()];
  check(current.length === keys.length, "Loan status unavailable.");
  // One strange account must never hide all the other loans.
  const decoded = await Promise.all(
    keys.map((key, i) => decodeLoan(key, current[i]).catch(() => undefined)),
  );
  const loans = decoded.filter(
    (l) =>
      l !== undefined &&
      (wallet
        ? l.maker === wallet || l.borrower === wallet || l.lender === wallet
        : l.phase === "Open"),
  ) as Loan[];
  // The app server sends only the largest offers of each kind.
  const kinds = new Map<string, number>();
  for (const { terms: t } of wallet ? [] : loans)
    kinds.set(t.side + t.coin, (kinds.get(t.side + t.coin) ?? 0) + 1);
  // rent: what a finished receipt keeps. complete: every server has answered.
  return {
    now,
    loans,
    rent,
    complete: found.every((f) => f.complete),
    cut: [...kinds.values()].some((n) => n >= OFFERS_OF_A_KIND),
    // The second server knows another state of a loan of this wallet.
    differ:
      !!wallet &&
      found.some((f) =>
        f.second.some(
          ([key, a]) => current[keys.indexOf(key)]?.data[0] !== a.data[0],
        ),
      ),
  };
}

export function unchanged(previous: Target, current: Loan) {
  const before = termBytes(previous.terms);
  const after = termBytes(current.terms);
  check(
    previous.address === current.address &&
      previous.id === current.id &&
      previous.maker === current.maker &&
      before.every((b, i) => b === after[i]) &&
      (!("phase" in previous) ||
        ((previous as Loan).phase === current.phase &&
          previous.borrower === current.borrower &&
          previous.lender === current.lender &&
          (previous as Loan).deadline === current.deadline)),
    "Loan changed since you opened it. Refresh and review the new state.",
  );
}

// The loan, the clock and the USDC account of the loan, from one confirmed bank.
export async function readLoan(rpc: DevnetRpc, key: Address) {
  await rpc.assertDevnet(LOAN);
  const custody = await ata(key);
  const snapshot = await rpc.accounts([key, clock, custody]);
  check(snapshot.length === 3, "Loan status unavailable.");
  const loan = await decodeLoan(key, snapshot[0]).catch(async (error) => {
    // One server alone must not be able to hide a loan.
    const found = await rpc.witness
      ?.accounts([key])
      .then(([account]) => decodeLoan(key, account))
      .catch(() => undefined);
    throw found ? Error(DISAGREE_PAGE) : error;
  });
  return {
    loan,
    now: decodeClock(snapshot[1]),
    custody: {
      ...tokenState(snapshot[2], key),
      lamports: safeLamports(snapshot[2]?.lamports ?? 0),
    },
    // The bytes as they came, to compare them with the second server.
    raw: snapshot[0],
  };
}

// A server that lies could show a false loan. The call of a cancel or a claim
// names no terms, so the program cannot notice that, and a borrower who believes
// a false state misses the deadline. So the second server is asked as well.
type Shown = Awaited<ReturnType<typeof readLoan>>;
const DISAGREE = "Two devnet servers show different states of ";
const DISAGREE_PAGE =
  DISAGREE + "this loan. Do not rely on this page. Refresh in a moment.";
const NOT_SENT = ". Nothing was sent. Wait a moment, refresh and review again.";
const wait = (ms: number) => new Promise((resolve) => setTimeout(resolve, ms));
async function secondLoan(witness: DevnetRpc, shown: Shown) {
  const key = shown.loan.address;
  const [loan, custody, time] = await witness.accounts([
    key,
    await ata(key),
    clock,
  ]);
  const { raw } = shown;
  const state = tokenState(custody, key);
  const now = decodeClock(time);
  // An ended loan pays out all it holds. Anybody can add to that at any time. So a
  // reason for doubt is only more than the second server knows, or less than what
  // the loan still owes.
  const holds = ended(shown.loan);
  const owed =
    holds && !shown.loan.usdcPaid ? endOf(shown.loan, USDC_COIN).amount : 0n;
  return {
    now,
    same:
      !!raw &&
      !!loan &&
      raw.owner === loan.owner &&
      raw.data[0] === loan.data[0] &&
      state.status === shown.custody.status &&
      // The second server was asked later, so its clock is not far behind.
      shown.now <= now + 60n &&
      (!holds ||
        (raw.lamports <= loan.lamports &&
          shown.custody.amount <= state.amount &&
          (shown.custody.amount >= owed ||
            shown.custody.amount === state.amount) &&
          shown.custody.lamports <= safeLamports(custody?.lamports ?? 0))),
  };
}
// Before anything is reviewed or signed both servers must hold the same loan.
export async function confirmLoan(rpc: DevnetRpc, shown: Shown, pause = 1500) {
  // A standalone client may plan without a second server. The app never does.
  if (!rpc.witness) return;
  const { witness } = rpc;
  await agree(
    "this loan",
    async () => (await secondLoan(witness, shown)).same,
    pause,
  );
}
async function agree(what: string, same: () => Promise<boolean>, pause = 1500) {
  // One server can be a moment behind the other.
  for (let attempt = 0; attempt < 3; attempt++) {
    if (attempt) await wait(pause);
    if (await same()) return;
  }
  throw Error(DISAGREE + what + NOT_SENT);
}
async function sameUsdc(
  witness: DevnetRpc,
  owners: Address[],
  shown: TokenState[],
) {
  const second = await witness.accounts(await Promise.all(owners.map(ata)));
  return shown.every(
    (s, i) => s.status === tokenState(second[i], owners[i]).status,
  );
}
// SOL that is already at an address makes its deposit cheaper. Only what both
// servers know counts, so that no deposit looks too low.
async function present(rpc: DevnetRpc, keys: Address[], shown: bigint[]) {
  if (!rpc.witness || !shown.some(Boolean)) return shown;
  const second = await rpc.witness.accounts(keys);
  return shown.map((mine, i) => {
    const theirs = safeLamports(second[i]?.lamports ?? 0);
    return mine < theirs ? mine : theirs;
  });
}
// A false state of a USDC account would hide a warning or show a false one.
export async function confirmUsdc(
  rpc: DevnetRpc,
  owners: Address[],
  shown: TokenState[],
  pause = 1500,
) {
  if (!rpc.witness) return;
  const { witness } = rpc;
  await agree("a USDC account", () => sameUsdc(witness, owners, shown), pause);
}
// For the page. It is shown in any case, but with a warning if the second server
// differs or is silent. The later clock counts, so that no deadline looks too far.
export async function doubt(
  rpc: DevnetRpc,
  shown: Shown,
  receiver?: Receiver,
  pause = 1500,
  patience = 5000,
): Promise<{ now: bigint; doubt?: string }> {
  const { now } = shown;
  if (!rpc.witness) return { now };
  const silent = {
    now,
    doubt:
      "The second devnet server did not answer, so this page is not confirmed. Refresh before you rely on this state or a deadline.",
  };
  const { witness } = rpc;
  const compare = async () => {
    const [second, usdc] = await Promise.all([
      secondLoan(witness, shown),
      !receiver || sameUsdc(witness, [receiver.to], [receiver.state]),
    ]);
    return { now: second.now, same: second.same && usdc };
  };
  const ask = async () => {
    try {
      let second = await compare();
      if (!second.same) {
        await wait(pause);
        second = await compare();
      }
      return {
        now: second.now > now ? second.now : now,
        doubt: second.same ? undefined : DISAGREE_PAGE,
      };
    } catch (error) {
      // Without a configured second server there is nothing to compare.
      return error instanceof BrowsingOnly ? { now } : silent;
    }
  };
  return Promise.race([ask(), wait(patience).then(() => silent)]);
}
export type Custody = Awaited<ReturnType<typeof readLoan>>["custody"];
export type Payout = { op: Op; coin: Asset; amount: bigint; to: Address };
// The payout of an empty USDC account only closes it, so that the deposit can follow.
export const closesOnly = (p: Payout) => p.op === "payUsdc" && !p.amount;
// Who receives the USDC, and the state of that USDC account.
type Receiver = { to: Address; state: TokenState };
export type Outstanding = {
  // Everything that still has to be sent, in the order USDC, SOL, refund.
  items: Payout[];
  // The part that cannot work now, with the reason in simple words.
  blocked: Partial<Record<Op, string>>;
  // The USDC receiver needs a new USDC account first, at this cost for the sender.
  createFor?: Address;
  createCost: bigint;
  // Only if there is USDC to pay out.
  receiver?: Receiver;
};

const troubles = {
  frozen: "is frozen by the issuer of USDC",
  foreign: "now belongs to somebody else",
  invalid: "cannot be read",
};
function trouble(state: TokenState) {
  return state.status === "ok" || state.status === "missing"
    ? undefined
    : troubles[state.status];
}

export async function outstanding(
  rpc: DevnetRpc,
  l: Loan,
  custody: Custody,
  sure = false,
): Promise<Outstanding> {
  const items: Payout[] = [];
  const blocked: Outstanding["blocked"] = {};
  if (!ended(l)) return { items, blocked, createCost: 0n };
  const usdc = endOf(l, USDC_COIN);
  const sol = endOf(l, SOL_COIN);
  const [rent, empty, accounts] = await Promise.all([
    rpc.reserve(LOAN_SIZE, sure),
    l.solOwed ? rpc.reserve(0, sure) : 0n,
    rpc.accounts([await ata(usdc.to), sol.to]),
  ]);
  check(accounts.length === 2, "Payout status unavailable.");
  const target = tokenState(accounts[0], usdc.to);
  let createFor: Address | undefined;
  let createCost = 0n;
  // USDC that arrives after the payout can be paid out again, to the same person.
  const open = custody.status !== "missing";
  if (open) {
    items.push({
      op: "payUsdc",
      coin: USDC_COIN,
      amount: custody.amount,
      to: usdc.to,
    });
    if (custody.status !== "ok")
      blocked.payUsdc =
        "The USDC account of this loan " +
        (trouble(custody) ?? "cannot be read") +
        ". The USDC stays inside until that changes.";
    else if (custody.amount && target.status !== "ok") {
      if (target.status === "missing") {
        createFor = usdc.to;
        createCost =
          (await rpc.reserve(TOKEN_SIZE, sure)) -
          safeLamports(accounts[0]?.lamports ?? 0);
      } else
        blocked.payUsdc =
          "The receiver’s USDC account " +
          trouble(target) +
          ". The USDC waits here until that is repaired.";
    }
  } else if (!l.usdcPaid)
    blocked.refund =
      "The USDC account of this loan is missing. Refresh and try again.";
  if (l.solOwed)
    items.push({
      op: "paySol",
      coin: SOL_COIN,
      amount: l.solOwed,
      to: sol.to,
    });
  // After one USDC payout the program allows the refund, also when later USDC is stuck.
  const stuck = !!blocked.payUsdc && l.usdcPaid;
  const spare =
    l.balance + (open && !stuck ? custody.lamports : 0n) - l.solOwed - rent;
  if (spare > 0n)
    items.push({ op: "refund", coin: SOL_COIN, amount: spare, to: l.maker });
  if (blocked.payUsdc && !stuck)
    blocked.refund =
      "The deposit can only be withdrawn after the USDC has left the loan.";
  // The network refuses to leave a wallet with less than a small minimum.
  const missing = empty - safeLamports(accounts[1]?.lamports ?? 0) - l.solOwed;
  const helps = sol.to === l.maker && !blocked.refund && spare >= missing;
  if (l.solOwed && missing > 0n && !helps) {
    blocked.paySol = `The receiver’s wallet is almost empty and this amount is too small for it. Send it at least ${money(missing, SOL_COIN)} first.`;
    blocked.refund ??=
      "The deposit can only be withdrawn after the SOL has left the loan.";
  }
  const receiver =
    open && custody.amount ? { to: usdc.to, state: target } : undefined;
  return { items, blocked, createFor, createCost, receiver };
}

export async function newLoan(rpc: DevnetRpc, maker: Address, terms: Terms) {
  await rpc.assertDevnet(LOAN);
  validateNewTerms(terms);
  for (let attempt = 0; attempt < 5; attempt++) {
    const id = crypto.getRandomValues(new BigUint64Array(1))[0];
    const [address] = await loanPda(maker, id);
    if (!(await rpc.account(address)))
      return {
        address,
        id,
        maker,
        terms,
        [terms.side]: maker,
      } as Target;
  }
  throw Error("Could not allocate a new loan address. Try again.");
}

// What the connected wallet itself pays with this action, without deposits and fees.
export function pays(op: Op, t: Terms): Amount | undefined {
  if (op === "create") return makerLocks(t);
  if (op === "accept") return takerLocks(t);
  if (op === "repay") return { coin: t.coin, amount: t.repayment };
}

export async function planLoan(
  rpc: DevnetRpc,
  op: Op,
  payer: Address,
  target: Loan | Target,
  // Send repay or claim without the payout that normally travels with it.
  alone = false,
) {
  let state: Loan | Target = target;
  let rent = 0n,
    stateRent = 0n;
  const instructions: Instruction[] = [];
  const warnings: string[] = [];
  const { terms: t } = target;
  const L = target.address;
  const U = await ata(L);
  const own = await ata(payer);
  let comfort: { coin: Asset; to: Address } | undefined;
  let payouts: Payout[] = [];
  // The other side, when this wallet would pay for its missing USDC account.
  let paysFor: Address | undefined;

  const token = async (owners: Address[]) => {
    const keys = await Promise.all(owners.map(ata));
    const accounts = await rpc.accounts([USDC, ...keys]);
    check(accounts.length === keys.length + 1, "Account status unavailable.");
    const mint = dataOf(accounts[0], TOKEN, 82, "Invalid devnet USDC mint.");
    check(
      mint[44] === 6 && mint[45] === 1,
      "Unexpected devnet USDC mint configuration.",
    );
    const states = owners.map((owner, i) => ({
      ...tokenState(accounts[i + 1], owner),
      lamports: safeLamports(accounts[i + 1]?.lamports ?? 0),
    }));
    await confirmUsdc(rpc, owners, states);
    // Only a missing account needs a deposit.
    const inside = await present(
      rpc,
      keys,
      states.map((s) => (s.status === "missing" ? s.lamports : 0n)),
    );
    return states.map((s, i) =>
      s.status === "missing" ? { ...s, lamports: inside[i] } : s,
    );
  };
  const addAta = async (owner: Address, lamports: bigint) => {
    const topUp = (await rpc.reserve(TOKEN_SIZE)) - lamports;
    if (topUp > 0n) rent += topUp;
    instructions.push(await createAta(payer, owner));
  };
  // Also when no USDC is needed now: the end of the loan can pay USDC to this wallet.
  const usable = (s: TokenState, whose: string) =>
    check(
      !trouble(s),
      `${whose} USDC account ${trouble(s)}. Use another wallet or repair the account first.`,
    );

  if (op === "create") {
    validateNewTerms(t);
    check(target.maker === payer, "Connect the wallet that makes this offer.");
    const [existing, reserve, [mine, custody]] = await Promise.all([
      rpc.account(L),
      rpc.reserve(LOAN_SIZE),
      token([payer, L]),
    ]);
    check(
      !existing || (existing.owner === SYSTEM && existing.data[0] === ""),
      "Loan address occupied. Review a new offer.",
    );
    usable(mine, "Your");
    check(!trouble(custody), "Loan address unusable. Review a new offer.");
    const [inside] = await present(
      rpc,
      [L],
      [safeLamports(existing?.lamports ?? 0)],
    );
    if (reserve > inside) rent += stateRent = reserve - inside;
    await addAta(L, custody.lamports);
    instructions.push(await createOffer(target));
  } else {
    check("phase" in target, "Open the loan first.");
    const snapshot = await readLoan(rpc, L);
    const { loan, now, custody } = snapshot;
    unchanged(target, loan);
    await confirmLoan(rpc, snapshot);
    state = loan;
    if (op === "cancel" || op === "accept" || op === "repay" || op === "claim")
      check(
        eligible(loan, payer, now).includes(op),
        "This action is no longer available for this wallet or deadline. Refresh the loan.",
      );
    if (op === "cancel") instructions.push(cancelOffer(loan));
    else if (op === "accept") {
      check(
        custody.status === "ok",
        "The USDC account of this offer " +
          (trouble(custody) ?? "is missing") +
          ". This offer cannot be used safely.",
      );
      const borrower = t.side === "borrower" ? loan.maker : payer;
      const [mine, theirs, treasury] = await token([payer, borrower, TREASURY]);
      usable(mine, "Your");
      if (t.coin === USDC_COIN) {
        check(
          !trouble(theirs),
          `The borrower’s USDC account ${trouble(theirs)}. This offer cannot be accepted now.`,
        );
        check(
          treasury.status === "ok",
          "The fee account is unavailable. This offer cannot be accepted now.",
        );
        if (theirs.status === "missing")
          await addAta(borrower, theirs.lamports);
      } else {
        const [empty, wallets] = await Promise.all([
          rpc.reserve(0),
          rpc.accounts([borrower, TREASURY]),
        ]);
        const tooSmall = (i: number, gets: bigint) =>
          gets && safeLamports(wallets[i]?.lamports ?? 0) + gets < empty;
        check(
          borrower === payer || !tooSmall(0, t.principal),
          "The borrower’s wallet is almost empty and this loan is too small for it. This offer cannot be accepted now.",
        );
        check(
          !tooSmall(1, fee(t.principal)),
          "The fee wallet is almost empty and this fee is too small for it. This offer cannot be accepted now.",
        );
      }
      instructions.push(await acceptOffer(loan, payer));
    } else if (op === "repay") {
      check(loan.borrower);
      const coin = opposite(t.coin);
      let healthy = true;
      const [theirs] = await token([loan.borrower]);
      if (t.coin === USDC_COIN)
        check(
          custody.status === "ok",
          "The USDC account of this loan " +
            (trouble(custody) ?? "is missing") +
            ". A repayment in USDC cannot work until that changes.",
        );
      else {
        const problem =
          custody.status !== "ok"
            ? "The USDC account of this loan " +
              (trouble(custody) ?? "is missing")
            : trouble(theirs)
              ? "The borrower’s USDC account " + trouble(theirs)
              : undefined;
        if (problem) {
          healthy = false;
          warnings.push(
            problem +
              ". You can still repay, but the USDC collateral stays stuck until that is repaired, possibly for ever.",
          );
        }
      }
      instructions.push(await repayLoan(loan, payer));
      if (healthy && !alone) {
        comfort = { coin, to: loan.borrower };
        if (coin === USDC_COIN && theirs.status === "missing")
          await addAta(loan.borrower, theirs.lamports);
        instructions.push(await payOut(loan, coin, loan.borrower));
      }
    } else if (op === "claim") {
      check(loan.lender);
      const coin = opposite(t.coin);
      const [mine] = await token([loan.lender]);
      instructions.push(claimLoan(loan));
      const healthy =
        coin === SOL_COIN || (custody.status === "ok" && !trouble(mine));
      if (!healthy)
        warnings.push(
          "The USDC cannot be paid out now. The claim still works, and the USDC waits for you inside the loan.",
        );
      if (healthy && !alone) {
        comfort = { coin, to: loan.lender };
        if (coin === USDC_COIN && mine.status === "missing")
          await addAta(loan.lender, mine.lamports);
        instructions.push(await payOut(loan, coin, loan.lender));
      }
    } else {
      check(ended(loan), "This loan has not ended yet.");
      const { items, blocked, createFor, receiver } = await outstanding(
        rpc,
        loan,
        custody,
        true,
      );
      if (receiver) await confirmUsdc(rpc, [receiver.to], [receiver.state]);
      payouts = items.filter(
        (i) => (op === "finish" || i.op === op) && !blocked[i.op],
      );
      if (op === "refund")
        check(
          loan.usdcPaid && !loan.solOwed,
          "The deposit can only be withdrawn after everything else has left the loan.",
        );
      check(
        payouts.length,
        "Nothing is left to withdraw here. Refresh the loan.",
      );
      for (const item of payouts) {
        if (item.op === "payUsdc" && createFor) {
          const [receiver] = await token([createFor]);
          await addAta(createFor, receiver.lamports);
          if (createFor !== payer) paysFor = createFor;
        }
        instructions.push(
          item.op === "refund"
            ? refundDeposit(loan)
            : await payOut(loan, item.coin, item.to),
        );
      }
    }
  }
  return {
    op,
    payer,
    state,
    instructions,
    rent,
    stateRent,
    warnings,
    comfort,
    payouts,
    paysFor,
    alone,
    custody: U,
    own,
  };
}
export type Plan = Awaited<ReturnType<typeof planLoan>>;

// Revalidate the exact reviewed plan immediately before requesting a signature.
// A changed destination or warning, a higher deposit or a smaller payout needs new
// consent.
export async function revalidatePlan(
  rpc: DevnetRpc,
  plan: Plan,
  payer: Address,
) {
  check(payer === plan.payer, "Wallet changed. Review again.");
  const current = await planLoan(rpc, plan.op, payer, plan.state, plan.alone);
  // Anybody can send dust to an address. It makes a deposit cheaper or a payout
  // bigger, and must not stop the action.
  check(
    current.rent <= plan.rent &&
      current.warnings.join() === plan.warnings.join() &&
      current.payouts.length === plan.payouts.length &&
      current.payouts.every((now, i) => {
        const { op, to, amount } = plan.payouts[i];
        return now.op === op && now.to === to && now.amount >= amount;
      }),
    "An amount, account or deposit changed. Refresh and review again.",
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

// The number alone says nothing. Check which program reported it.
export function programError(err: unknown, instructions: Instruction[]) {
  const detail = (err as { InstructionError?: [number, unknown] } | null)
    ?.InstructionError;
  if (!Array.isArray(detail)) return;
  const [index, reason] = detail;
  const code = (reason as { Custom?: number } | null)?.Custom;
  if (instructions[index]?.programAddress !== LOAN || code === undefined)
    return;
  return programErrors[code];
}

export async function simulateLoan(rpc: DevnetRpc, plan: Plan, version: 0 | 1) {
  const need = pays(plan.op, plan.state.terms);
  if (need?.coin === USDC_COIN && need.amount) {
    const [source] = await rpc.accounts([plan.own]);
    const mine = tokenState(source, plan.payer);
    check(
      !trouble(mine),
      `Your USDC account ${trouble(mine)}. ${plan.op === "repay" ? "Repay from another wallet. Anyone can repay this loan." : "Use another wallet."} Nothing was sent.`,
    );
    const { amount } = mine;
    if (amount < need.amount)
      throw new Error(
        `Not enough devnet USDC. This needs ${money(need.amount, 1)}${plan.op !== "repay" && plan.state.terms.coin === USDC_COIN ? ", including the 1% fee" : ""}. Add ${money(need.amount - amount, 1)} to the connected wallet and try again. Nothing was sent.`,
      );
  }
  const failure = (err?: unknown) =>
    new Error(
      "Simulation failed. Nothing was sent. " +
        (programError(err, plan.instructions) ??
          (need?.amount
            ? `This needs ${money(need.amount, need.coin)}. `
            : "") +
            "Keep enough SOL for deposits and network fees. Check the wallet’s balance and the state of the loan, then retry."),
    );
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
  if (simulated.err !== null) throw failure(simulated.err);
  return { prepared, simulated };
}

// Repay and claim must never depend on a payout. If the comfortable form does
// not work now, use the action alone.
export async function planSafely(
  rpc: DevnetRpc,
  op: Op,
  payer: Address,
  target: Loan | Target,
  alone = false,
) {
  const plan = await planLoan(rpc, op, payer, target, alone);
  if (!plan.comfort) return plan;
  try {
    await simulateLoan(rpc, plan, 0);
    return plan;
  } catch {
    return planLoan(rpc, op, payer, target, true);
  }
}
