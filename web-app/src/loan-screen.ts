import {
  sortLoans,
  phaseLabel,
  matchesFilter,
  myLoanOrder,
  offerFilters,
  offerOrder,
  type LoanOrder,
  type OfferFilter,
} from "./loan-sort";
import { address } from "@solana/kit";
import { DevnetRpc } from "./rpc";
import { sol, type Rows } from "./display";
import {
  USDC_COIN,
  endOf,
  LOAN,
  SOL_COIN,
  TREASURY,
  USDC,
  ata,
  check,
  ended,
  fee,
  makerLocks,
  money,
  opposite,
  units,
  type Asset,
  type Loan,
  type Target,
  type Terms,
} from "./loan-wire";
import {
  discover,
  eligible,
  newLoan,
  outstanding,
  pays,
  doubt,
  planSafely,
  readLoan,
  closesOnly,
  roleOf,
  type Op,
  type Outstanding,
  type Payout,
  type Plan,
} from "./loan-data";
import {
  amount,
  cost,
  date,
  duration,
  belowFee,
  feePolicy,
  rounding,
  payoutLabel,
  receiver,
  termsRows,
  termsWarnings,
  withdrawTitle,
} from "./loan-text";
import {
  formatRate,
  impliedRate,
  parseRate,
  repaymentFor,
} from "./loan-interest";
import type { LoanClock } from "./loan-clock";
import type { Route } from "./routes";

export type { Plan };
export type Screen = {
  clock: LoanClock;
  rpc: DevnetRpc;
  wallet: string;
  fresh: () => boolean;
  connect: () => void;
  refresh: () => void;
  rows: (id: string, values: Rows) => void;
  addressLine: (key: string, label: string) => HTMLElement;
  run: (work: () => Promise<void>) => void;
  review: (plan: Plan, title: string, values: Rows) => Promise<void>;
};
const el = <T extends HTMLElement = HTMLElement>(id: string) =>
  document.getElementById(id) as T;
const field = (id: string) => el<HTMLInputElement>(id);
const text = (id: string, value: string) => {
  el(id).textContent = value;
};
function node(tag: string, value: string, cls = "") {
  const n = document.createElement(tag);
  n.className = cls;
  n.textContent = value;
  return n;
}
function button(label: string, click: () => void, cls = "primary") {
  const b = document.createElement("button");
  b.type = "button";
  b.className = cls;
  b.textContent = label;
  b.onclick = click;
  return b;
}

const titles: Record<Op, string> = {
  create: "Create loan offer",
  accept: "Accept offer",
  cancel: "Cancel offer",
  repay: "Repay loan",
  claim: "Claim collateral",
  finish: "Withdraw",
  payUsdc: "Withdraw USDC",
  paySol: "Withdraw SOL",
  refund: "Withdraw deposit",
};
const completed: Record<Op, string> = {
  create: "Loan offer created.",
  accept: "Offer accepted. The loan is running.",
  repay: "Repayment confirmed.",
  cancel: "Offer cancelled. You can withdraw your funds below.",
  claim:
    "Claim confirmed. If the collateral is still listed below, you can withdraw it there.",
  finish:
    "Withdrawal confirmed. Anything that still has to wait is listed below.",
  payUsdc: "USDC withdrawal confirmed.",
  paySol: "SOL withdrawal confirmed.",
  refund: "Deposit withdrawal confirmed.",
};
export function loanConfirmation(title: string) {
  const operation = (Object.keys(titles) as Op[]).find(
    (op) => titles[op] === title,
  );
  return operation
    ? completed[operation]
    : "Loan transaction confirmed on devnet.";
}

const tones = {
  Open: "open",
  Active: "active",
  Cancelled: "closed",
  Repaid: "success",
  Defaulted: "danger",
  Overdue: "danger",
} as const;
function showPhase(badge: HTMLElement, l: Loan, now: bigint) {
  const label = phaseLabel(l, now);
  badge.textContent = label;
  badge.dataset.tone = tones[label];
}

export async function reviewRows(plan: Plan) {
  const { op, state: l, payer, rent, stateRent } = plan;
  const { terms: t } = l;
  const results: Rows = [["Loan", l.address]];
  if (op === "create") results.push(["Offer made by", l.maker]);
  if (l.borrower) results.push(["Borrower", l.borrower]);
  if (l.lender) results.push(["Lender", l.lender]);
  if (op === "accept")
    results.push([t.side === "borrower" ? "Lender" : "Borrower", payer]);
  results.push(...termsRows(t, "phase" in l ? l.phase : undefined));
  if ("deadline" in l && l.phase === "Active")
    results.push(["Repayment deadline", date((l as Loan).deadline)]);
  if (op === "create")
    results.push(
      ["Offer ends", "Only when somebody accepts it or you cancel it"],
      ["Funds are held at", makerLocks(t).coin ? plan.custody : l.address],
      [
        "Receipt",
        "The loan account stays for ever as a receipt. A part of the deposit stays with it, the rest comes back at the end.",
      ],
    );
  if (op === "accept") {
    const borrower = t.side === "borrower" ? l.maker : payer;
    results.push(
      [
        "Borrowed funds go to",
        t.coin === SOL_COIN ? borrower : await ata(borrower),
      ],
      ["Fee goes to", t.coin === SOL_COIN ? TREASURY : await ata(TREASURY)],
    );
  }
  if (op === "create" || op === "accept")
    results.push([
      "USDC risk",
      "The issuer of USDC can freeze any USDC account. If it freezes the one of this loan, the USDC inside is stuck and a loan in USDC cannot be repaid. The lender can still claim SOL collateral at the deadline.",
    ]);
  if (op === "repay" || op === "claim") {
    const coin = opposite(t.coin);
    const to = op === "repay" ? l.borrower! : l.lender!;
    results.push([
      plan.comfort ? "Collateral goes now to" : "Collateral goes later to",
      coin === SOL_COIN ? to : await ata(to),
    ]);
  }
  for (const p of plan.payouts)
    results.push(
      closesOnly(p)
        ? ["Empty USDC account to close", plan.custody]
        : [
            payoutLabel(l as Loan, p, payer) + " · " + money(p.amount, p.coin),
            p.coin === SOL_COIN ? p.to : await ata(p.to),
          ],
    );
  results.push(["Estimated loan account rent", sol(stateRent)]);
  if (rent > stateRent)
    results.push(["Estimated USDC account rent", sol(rent - stateRent)]);
  return results;
}
// The SOL that leaves this wallet, without the network fee.
export function debit(plan: Plan) {
  const own = pays(plan.op, plan.state.terms);
  return plan.rent + (own?.coin === SOL_COIN ? own.amount : 0n);
}

// If a payout in the same transaction made a repay or claim fail once, send
// the next one alone.
const sendAlone = new Set<string>();
async function submit(
  s: Screen,
  op: Op,
  target: Loan | Target,
  agreed = false,
) {
  const key = op + target.address;
  const plan = await planSafely(
    s.rpc,
    op,
    address(s.wallet),
    target,
    sendAlone.has(key),
  );
  check(s.fresh(), "Page or wallet changed. Review again.");
  check(
    op !== "finish" || plan.payouts.some((p) => p.to === s.wallet),
    "Nothing is left to withdraw here. Refresh the loan.",
  );
  // Nobody pays for the USDC account of somebody else without having been told.
  check(
    !plan.paysFor || agreed,
    "The loan changed. Refresh the loan and try again.",
  );
  try {
    await s.review(plan, titles[op], await reviewRows(plan));
  } catch (error) {
    if (
      plan.comfort &&
      error instanceof Error &&
      /^(Transaction failed|Simulation failed)/.test(error.message)
    )
      sendAlone.add(key);
    throw error;
  }
}

function setup(s: Screen) {
  const form = el<HTMLFormElement>("loan-form");
  const keepDraft = form.dataset.wallet === "" && !!s.wallet;
  form.dataset.wallet = s.wallet;
  if (!keepDraft) form.reset();
  const submitButton = el<HTMLButtonElement>("review-offer");
  const choice = (name: string) =>
    (form.elements.namedItem(name) as RadioNodeList).value;
  const side = () => choice("side") as Terms["side"];
  const coin = (id: string): Asset => (field(id).value === "SOL" ? 0 : 1);
  function term() {
    if (choice("term") !== "custom") return BigInt(choice("term")) * 86400n;
    const value = field("loan-duration").value;
    return /^[1-9]\d*$/.test(value)
      ? BigInt(value) * BigInt(field("duration-unit").value)
      : 0n;
  }
  function summary() {
    const lends = side() === "lender";
    const pt = coin("principal-asset"),
      ct = opposite(pt);
    const group = el<HTMLFieldSetElement>("custom-term");
    group.disabled = group.hidden = choice("term") !== "custom";
    text("principal-label", lends ? "Amount to lend" : "Amount to borrow");
    text(
      "collateral-label",
      lends ? "Collateral to ask for" : "Collateral to lock",
    );
    text(
      "collateral-help",
      lends
        ? "The borrower locks this amount when it accepts. You can claim it if the loan is not repaid by the deadline."
        : "You lock this amount now. It comes back after the loan is repaid, or after you cancel the offer.",
    );
    text("rounding", rounding(pt));
    let principal: bigint | undefined,
      collateral: bigint | undefined,
      bps: bigint | undefined,
      amounts: ReturnType<typeof repaymentFor> | undefined;
    const rate = field("interest");
    const size = field("principal");
    const locked = field("collateral");
    size.setCustomValidity("");
    locked.setCustomValidity("");
    try {
      const value = units(size.value, pt);
      fee(value);
      principal = value;
    } catch (error) {
      if (size.value) size.setCustomValidity((error as Error).message);
    }
    try {
      collateral = units(locked.value, ct);
    } catch (error) {
      if (locked.value) locked.setCustomValidity((error as Error).message);
    }
    for (const input of [size, locked]) {
      const hint = el(input.id + "-error");
      hint.hidden = !input.validity.customError;
      hint.textContent = hint.hidden ? "" : input.validationMessage;
      input.setAttribute("aria-invalid", String(!hint.hidden));
    }
    let problem = "";
    if (rate.value) {
      try {
        bps = parseRate(rate.value);
        if (principal !== undefined) amounts = repaymentFor(principal, bps);
      } catch (error) {
        problem = (error as Error).message;
      }
    }
    rate.setCustomValidity(problem);
    rate.setAttribute("aria-invalid", String(!!problem));
    el("interest-error").hidden = !problem;
    text("interest-error", problem);
    const loses =
      lends &&
      principal !== undefined &&
      amounts &&
      amounts.repayment < principal + fee(principal);
    text(
      "form-risk",
      lends
        ? (loses ? belowFee + " " : "") +
            "You lock the full amount and the fee now. Repayment is not guaranteed. If unpaid at the deadline, you can claim the collateral."
        : "Repay in one payment before the deadline to get your collateral back. If you miss it, the lender can claim your collateral.",
    );
    const time = term();
    const span = field("loan-duration");
    const wrong =
      group.hidden || !span.value
        ? ""
        : !time
          ? "Enter a whole number, 1 or more."
          : time > 365n * 86400n
            ? "Choose at most 365 days."
            : "";
    span.setCustomValidity(wrong);
    span.setAttribute("aria-invalid", String(!!wrong));
    el("duration-error").hidden = !wrong;
    text("duration-error", wrong);
    text(
      "term-hint",
      "The time starts when somebody accepts your offer. " +
        (time && time < 3600n
          ? "This is very short. The lender can claim the collateral right after it."
          : ""),
    );
    const lock = principal === undefined ? "—" : money(principal, pt);
    const total =
      principal === undefined ? "—" : money(principal + fee(principal), pt);
    const pledge = collateral === undefined ? "—" : money(collateral, ct);
    s.rows("offer-summary", [
      ["You lock now", lends ? total : pledge],
      [lends ? "Borrower receives" : "You receive when accepted", lock],
      ["Collateral", pledge],
      [
        "Interest for the full term",
        bps === undefined
          ? "—"
          : formatRate(bps) +
            (amounts ? " · " + money(amounts.interest, pt) : ""),
      ],
      [
        lends ? "You get back" : "You repay",
        amounts ? money(amounts.repayment, pt) : "—",
      ],
    ]);
    text(
      "origination-amount",
      principal === undefined ? "—" : money(fee(principal), pt),
    );
    text("funding-label", lends ? "You pay in total" : "Lender pays in total");
    text("funding-total", total);
    text(
      "mobile-total",
      amounts
        ? (lends ? "You’ll get back " : "You’ll repay ") +
            money(amounts.repayment, pt)
        : "",
    );
  }
  text("fee-policy", feePolicy);
  form.oninput = (event) => {
    const { id, value } = event.target as HTMLInputElement;
    // The two coins are always different.
    if (id === "principal-asset" || id === "collateral-asset")
      field(
        id === "principal-asset" ? "collateral-asset" : "principal-asset",
      ).value = value === "SOL" ? "USDC" : "SOL";
    summary();
  };
  summary();
  submitButton.textContent = s.wallet ? "Review offer" : "Connect wallet";
  submitButton.type = s.wallet ? "submit" : "button";
  submitButton.onclick = s.wallet ? null : s.connect;
  form.onsubmit = (e) => {
    e.preventDefault();
    if (!s.wallet) {
      s.connect();
      return;
    }
    s.run(async () => {
      const pt = coin("principal-asset");
      const principal = units(field("principal").value, pt);
      const { repayment } = repaymentFor(
        principal,
        parseRate(field("interest").value),
      );
      const target = await newLoan(s.rpc, address(s.wallet), {
        side: side(),
        coin: pt,
        principal,
        collateral: units(field("collateral").value, opposite(pt)),
        repayment,
        duration: term(),
      });
      check(s.fresh(), "Wallet changed. Review again.");
      await submit(s, "create", target);
    });
  };
}

const remembered = new Map<string, string>();
function remember(key: string, select: HTMLSelectElement, save = false) {
  if (save) remembered.set(key, select.value);
  let saved: string | null | undefined = remembered.get(key);
  try {
    if (save) sessionStorage.setItem(key, select.value);
    saved ??= sessionStorage.getItem(key);
  } catch {
    /* Storage is optional. */
  }
  if (saved && Array.from(select.options).some((o) => o.value === saved))
    select.value = saved;
}
function configureSort(route: Route) {
  const box = el("sort-control");
  const sort = el<HTMLSelectElement>("loan-sort");
  const filter = el<HTMLSelectElement>("loan-filter");
  const offers = route.page === "loans";
  sort.onchange = filter.onchange = null;
  box.hidden = !offers && route.page !== "myLoans";
  el("filter-control").hidden = !offers;
  if (box.hidden) return;
  const fill = (select: HTMLSelectElement, options: Record<string, string>) =>
    select.replaceChildren(
      ...Object.entries(options).map(([key, label]) => new Option(label, key)),
    );
  fill(sort, offers ? offerOrder : myLoanOrder);
  fill(filter, offerFilters);
  remember("loan-sort-v2-" + route.page, sort);
  remember("loan-filter-v2", filter);
  // Keep a choice made before the list is on screen. list() adds the redraw.
  sort.onchange = () => remember("loan-sort-v2-" + route.page, sort, true);
  filter.onchange = () => remember("loan-filter-v2", filter, true);
}

function emptyList(s: Screen, title: string, hint: string, ask: boolean) {
  const box = el("loan-list");
  box.classList.add("loan-empty");
  box.replaceChildren(
    node("h2", title),
    node("p", hint),
    ask
      ? button("Connect wallet", s.connect)
      : button("Refresh loans", s.refresh, "secondary"),
  );
}
function waitsFor(l: Loan, wallet: string) {
  if (!ended(l)) return false;
  const usdc = endOf(l, USDC_COIN);
  return (
    (!!l.solOwed && endOf(l, SOL_COIN).to === wallet) ||
    (!l.usdcPaid && !!usdc.amount && usdc.to === wallet)
  );
}
export function loanRow(
  l: Loan,
  wallet: string,
  now: bigint,
  mine: boolean,
  rent: bigint,
) {
  const { terms: t } = l;
  const row = document.createElement("a");
  row.href = "/loans/" + l.address;
  row.dataset.route = "";
  row.className = "loan-row";
  const cell = (label: string, value: string) => {
    const span = node("span", "");
    span.append(node("small", label), node("strong", value));
    return span;
  };
  const kind = mine
    ? roleOf(l, wallet).join(" and ") || "Your offer"
    : t.side === "borrower"
      ? "Wants to borrow"
      : "Wants to lend";
  const rate = impliedRate(t.principal, t.repayment);
  const end = node("span", "");
  end.append(
    node(
      "small",
      ended(l)
        ? "Ended"
        : l.phase === "Active"
          ? "Repayment due"
          : "Time to repay",
    ),
    document.createTextNode(
      ended(l)
        ? date(l.ended)
        : l.phase === "Active"
          ? date(l.deadline)
          : duration(t.duration),
    ),
  );
  if (mine && waitsFor(l, wallet))
    end.append(node("small", "Your funds are ready to withdraw"));
  else if (
    mine &&
    ended(l) &&
    !l.solOwed &&
    l.maker === wallet &&
    // Before the USDC payout, the USDC account of the loan still holds a deposit.
    (l.usdcPaid ? l.balance > rent : !endOf(l, USDC_COIN).amount)
  )
    end.append(node("small", "You can withdraw your deposit"));
  if (l.phase === "Open" && termsWarnings(t).length)
    end.append(node("small", "Unusual terms. Check them."));
  const badge = node("span", "", "pill");
  if (!mine && l.maker === wallet) {
    badge.textContent = "Your offer";
    badge.dataset.tone = "active";
  } else showPhase(badge, l, now);
  row.append(
    cell(kind, money(t.principal, t.coin)),
    cell("Collateral", money(t.collateral, opposite(t.coin))),
    cell("Repayment" + (rate ? " · " + rate : ""), money(t.repayment, t.coin)),
    end,
    badge,
  );
  return row;
}
function list(
  s: Screen,
  {
    loans,
    now,
    rent,
    complete,
    cut,
    differ,
  }: Awaited<ReturnType<typeof discover>>,
  mine: boolean,
) {
  const box = el("loan-list");
  const sort = el<HTMLSelectElement>("loan-sort");
  const filter = el<HTMLSelectElement>("loan-filter");
  box.hidden = false;
  if (!complete)
    el("loan-intro").append(
      " One server did not answer. Some loans can be missing or shown in an old state. Refresh to check again.",
    );
  if (cut)
    el("loan-intro").append(
      " There are very many offers. Of each kind, only those with the most funds locked are listed.",
    );
  if (differ)
    el("loan-intro").append(
      " The two servers do not agree on every loan. Refresh to check again.",
    );
  watchList(s, loans, now);
  const rows = new Map(
    loans.map((l) => [l, loanRow(l, s.wallet, now, mine, rent)] as const),
  );
  const draw = () => {
    const shown = loans.filter(
      (l) => mine || matchesFilter(l, filter.value as OfferFilter),
    );
    box.classList.remove("loan-empty");
    if (!shown.length) {
      if (mine)
        emptyList(
          s,
          "No loans for this wallet",
          "Offers you make and loans you take will appear here.",
          false,
        );
      else
        emptyList(
          s,
          loans.length ? "No matching offers" : "No open offers right now",
          loans.length
            ? "Choose another filter to see more offers."
            : "Create an offer or refresh to check for new ones.",
          false,
        );
      return 0;
    }
    box.replaceChildren(
      ...sortLoans(shown, now, sort.value as LoanOrder).map(
        (l) => rows.get(l)!,
      ),
    );
    return shown.length;
  };
  sort.onchange = () => {
    remember("loan-sort-v2-" + (mine ? "myLoans" : "loans"), sort, true);
    draw();
  };
  filter.onchange = () => {
    remember("loan-filter-v2", filter, true);
    const n = draw();
    text(
      "announcement",
      n
        ? n + (n === 1 ? " offer" : " offers") + " shown."
        : "No matching offers.",
    );
  };
  draw();
}

export function loanMessage(l: Loan, wallet: string, now: bigint) {
  const { terms: t } = l;
  const roles = roleOf(l, wallet);
  const lender = roles.includes("Lender"),
    borrower = roles.includes("Borrower");
  const repayment = money(t.repayment, t.coin);
  const collateral = money(t.collateral, opposite(t.coin));
  if (l.phase === "Open") {
    if (l.maker === wallet)
      return (
        "Your offer is open. Anyone can accept it until you cancel it. " +
        "Check it again when the price of SOL moves."
      );
    return t.side === "borrower"
      ? `You can lend to this borrower. You pay ${cost(t)} (the loan and the 1% fee) and get ${repayment} back, or the collateral if unpaid.`
      : `You can borrow from this lender. You lock ${cost(t)} and receive ${money(t.principal, t.coin)} at once.`;
  }
  if (l.phase === "Active") {
    const deadline = date(l.deadline);
    if (now >= l.deadline) {
      if (lender)
        return `The deadline has passed. You can claim ${collateral} now. Until you do, a late repayment can still end the loan.`;
      return borrower
        ? `The deadline has passed. The lender can claim your collateral at any moment. You can still repay ${repayment} until that happens.`
        : `The deadline has passed. The lender can claim ${collateral}. A late repayment still works until then.`;
    }
    if (lender && !borrower)
      return `Waiting for ${repayment} by ${deadline}. If unpaid, you can claim ${collateral}.`;
    if (borrower)
      return `Repay ${repayment} before ${deadline} to get your ${collateral} back.`;
    return `Anyone can pay ${repayment} for the borrower before ${deadline}. Only the borrower gets the collateral back.`;
  }
  if (l.phase === "Repaid" && lender !== borrower)
    return lender
      ? `Repaid in full. You get ${repayment}.`
      : `Repaid in full. You owe nothing, and your ${collateral} collateral is yours again.`;
  if (l.phase === "Defaulted" && lender !== borrower)
    return lender
      ? `Not repaid. You get the collateral, ${collateral}.`
      : `Not repaid in time. The lender gets your collateral, ${collateral}. You keep the borrowed ${money(t.principal, t.coin)} and owe nothing.`;
  if (l.phase === "Cancelled" && l.maker === wallet)
    return `You cancelled this offer. The locked ${amount(makerLocks(t))} and about half of the deposit are yours again.`;
  const outcome = {
    Repaid:
      "Repaid in full. The lender gets the repayment and the borrower gets the collateral.",
    Defaulted:
      "Not repaid. The lender gets the collateral and the borrower keeps the borrowed funds.",
    Cancelled:
      "Cancelled. The maker of the offer gets the locked funds back, and a part of the deposit.",
  };
  return outcome[l.phase as keyof typeof outcome];
}

function watchList(s: Screen, loans: Loan[], now: bigint) {
  for (const loan of loans)
    if (loan.phase === "Active") s.clock.watch(loan.deadline - now);
}

async function readAll(rpc: DevnetRpc, key: string) {
  const snapshot = await readLoan(rpc, address(key));
  const rest = await outstanding(rpc, snapshot.loan, snapshot.custody);
  const second = await doubt(rpc, snapshot, rest.receiver);
  return { ...snapshot, ...second, rest };
}

// Read the next view before touching any of the displayed financial state.
export async function refreshLoanDetail(s: Screen, key: string) {
  const next = await readAll(s.rpc, key);
  if (!s.fresh()) return;
  el("loan-progress").hidden = true;
  detail(s, next);
}

// Everybody sees only the funds that wait for their own wallet as something to do.
// The program lets anyone send a payout, but asking for that would look like a debt.
function payouts(
  s: Screen,
  l: Loan,
  { items, blocked, createFor, createCost }: Outstanding,
) {
  const box = el("maintenance");
  box.replaceChildren();
  if (!ended(l)) return;
  const paid = items.filter((i) => i.op !== "refund" && !closesOnly(i));
  const mine = paid.filter((i) => i.to === s.wallet);
  const others = paid.filter((i) => i.to !== s.wallet);
  const deposit = items.find((i) => i.op === "refund" && i.to === s.wallet);
  if (!mine.length && !deposit) {
    if (!others.length && !items.some((i) => i.op === "refund")) {
      box.append(node("p", "Everything is paid out", "cleanup-done"));
      return;
    }
    const party = roleOf(l, s.wallet).length ? "Your part is done. " : "";
    const waiting = others.length
      ? others.map((i) => `${amount(i)} waits for ${receiver(l, i)}.`).join(" ")
      : "The maker of the offer can still withdraw the deposit.";
    box.append(node("p", party + waiting, "cleanup-wait"));
    if (!s.wallet)
      box.append(
        node("p", "Is it yours? Connect your wallet to withdraw it.", "hint"),
        button("Connect wallet", s.connect),
      );
    return;
  }
  const withdraw = (label: string, op: Op, cls = "primary", agreed = false) =>
    button(label, () => s.run(() => submit(s, op, l, agreed)), cls);
  const heading = node("div", "", "line");
  heading.append(node("h2", "Waiting for you"));
  box.append(heading);
  const show = (item: Payout) => {
    const group = node("div", "", "cleanup-group");
    const sum = payoutLabel(l, item, s.wallet) + " · " + amount(item);
    group.append(node("p", sum, "payout"));
    const reason = blocked[item.op];
    if (reason)
      group.append(node("p", reason.replace("The receiver’s", "Your"), "hint"));
    box.append(group);
  };
  for (const item of mine) show(item);
  if (deposit) show(deposit);
  const ready = mine.filter((i) => !blocked[i.op]);
  const later = () =>
    `Your deposit comes back when ${receiver(l, others[0])} withdraws ${amount(others[0])}.`;
  // Nobody pays for the missing USDC account of somebody else.
  const costly = !!createFor && createFor !== s.wallet;
  if (ready.length) {
    if (createFor === s.wallet)
      box.append(
        node(
          "p",
          "You have no USDC account yet. You pay the deposit for it.",
          "hint",
        ),
      );
    box.append(
      withdraw(
        withdrawTitle(
          l,
          deposit && !blocked.refund && !costly ? [...ready, deposit] : ready,
          s.wallet,
        ),
        costly ? ready[0].op : "finish",
      ),
    );
    if (costly) {
      if (deposit && !blocked.refund) box.append(node("p", later(), "hint"));
      return;
    }
    if (items.filter((i) => !blocked[i.op]).length < 2) return;
    const more = document.createElement("details");
    more.className = "fold";
    more.append(node("summary", "Having trouble?"));
    for (const item of ready)
      more.append(
        withdraw(`Withdraw only ${amount(item)}`, item.op, "secondary"),
      );
    box.append(more);
  } else if (deposit && !blocked.refund) {
    if (!others.length) {
      box.append(withdraw(titles.refund, "finish"));
      return;
    }
    // Mistaken SOL makes the deposit bigger. Then the account of the other side is worth its cost.
    const worth = !costly || deposit.amount > createCost;
    const how = costly
      ? ` You can also withdraw it now. Then you also pay ${money(createCost, SOL_COIN)} for a USDC account, because ${receiver(l, others[0])} has none.`
      : " You can also withdraw it now.";
    box.append(
      node("p", "Nothing left to pay. " + later() + (worth ? how : ""), "hint"),
    );
    if (worth)
      box.append(withdraw(titles.refund, "finish", "secondary", costly));
  }
}

function detail(
  s: Screen,
  { loan: l, now, rest, doubt }: Awaited<ReturnType<typeof readAll>>,
) {
  const { wallet } = s,
    { terms: t } = l;
  el("loan-sync").hidden = true;
  el("loan-details").hidden = false;
  showPhase(el("phase"), l, now);
  text(
    "loan-head",
    l.phase === "Open" || l.phase === "Cancelled"
      ? t.side === "borrower"
        ? "Offer to borrow " + money(t.principal, t.coin)
        : "Offer to lend " + money(t.principal, t.coin)
      : "Loan of " + money(t.principal, t.coin),
  );
  s.rows(
    "loan-parties",
    l.phase === "Cancelled"
      ? [["Offer made by", l.maker]]
      : [
          ...((l.borrower ? [["Borrower", l.borrower]] : []) as Rows),
          ...((l.lender ? [["Lender", l.lender]] : []) as Rows),
          [
            "Offer made by",
            t.side === "borrower" ? "The borrower" : "The lender",
          ],
        ],
  );
  s.rows("loan-technical", [
    ["Loan address", l.address],
    ["Loan ID", String(l.id)],
    ["Program", LOAN],
    ["USDC mint", USDC],
    ["Fee treasury", TREASURY],
  ]);
  const copy = el("copy-loan");
  copy.textContent = "Copy loan link";
  copy.onclick = async () => {
    try {
      await navigator.clipboard.writeText(
        location.origin + "/loans/" + l.address,
      );
      if (s.fresh()) copy.textContent = "Loan link copied";
    } catch {
      if (s.fresh()) copy.textContent = "Copy the link from your address bar";
    }
  };
  s.rows("loan-facts", [
    ...((l.ended ? [["Ended", date(l.ended)]] : []) as Rows),
    ...((l.deadline ? [["Repayment deadline", date(l.deadline)]] : []) as Rows),
    ...termsRows(t, l.phase),
  ]);
  el("loan-facts").classList.toggle("funded", l.phase === "Active");
  text(
    "archive",
    ended(l) ? "This receipt stays on the network for ever." : "",
  );
  const actions = el("loan-actions");
  actions.replaceChildren(
    node(
      "h2",
      roleOf(l, wallet)
        .map((r) => "You are the " + r.toLowerCase())
        .join(" and ") || (l.maker === wallet ? "Your offer" : "Loan actions"),
    ),
  );
  if (doubt) actions.append(node("p", doubt, "loan-warning"));
  if (l.phase === "Active" && l.deadline > now) {
    const timer = node("div", "", "loan-countdown");
    const digits = node("strong", "");
    digits.setAttribute("role", "timer");
    digits.setAttribute("aria-live", "off");
    timer.append(node("span", "Time left to repay"), digits);
    actions.append(timer);
    s.clock.watch(l.deadline - now, digits);
  }
  actions.append(node("p", loanMessage(l, wallet, now), "loan-risk"));
  if (l.phase === "Open")
    for (const warning of termsWarnings(t))
      actions.append(node("p", warning, "loan-warning"));
  if (!wallet && !ended(l)) actions.append(button("Connect wallet", s.connect));
  for (const op of wallet ? eligible(l, address(wallet), now) : [])
    actions.append(
      button(
        op === "accept"
          ? t.side === "borrower"
            ? "Lend " + amount({ coin: t.coin, amount: t.principal })
            : "Borrow " + amount({ coin: t.coin, amount: t.principal })
          : op === "repay" && l.borrower !== wallet
            ? "Repay for the borrower"
            : titles[op],
        () => s.run(() => submit(s, op, l)),
        op === "cancel" || (op === "repay" && l.borrower !== wallet)
          ? "secondary"
          : "primary",
      ),
    );
  payouts(s, l, rest);
}

export const isLoanRoute = (r: Route) =>
  ["loans", "loan", "myLoans", "newLoan"].includes(r.page);
// A confirmed signature establishes the submitted terms, not the current
// loan phase. Recovery after a reload may only have the loan address.
export type CreationReceipt = { terms?: Terms };
function showCreationReceipt(s: Screen, key: string, receipt: CreationReceipt) {
  const { terms } = receipt;
  text("loan-head", "Loan offer created");
  text("phase", "Confirmed");
  el("phase").dataset.tone = "success";
  el("loan-facts").classList.remove("funded");
  s.rows("loan-facts", terms ? termsRows(terms) : []);
  text("archive", "Your offer was confirmed on devnet.");
  s.rows("loan-parties", []);
  s.rows("loan-technical", [["Loan address", key]]);
  el("confirmed-address").replaceChildren(s.addressLine(key, "loan address"));
  el("loan-actions").replaceChildren();
  el("maintenance").replaceChildren();
  el("loan-progress").hidden = true;
  el("loan-sync").hidden = false;
  el("loan-details").hidden = false;
}

export async function showLoans(
  r: Route,
  s: Screen,
  receipt?: CreationReceipt,
  keepList = false,
) {
  const { wallet, rpc, fresh } = s,
    mine = r.page === "myLoans",
    create = r.page === "newLoan";
  const progress = el("loan-progress"),
    listBox = el("loan-list");
  if (!keepList) {
    configureSort(r);
    listBox.replaceChildren();
    listBox.className = "surface";
    listBox.hidden = true;
  }
  el("loan-sync").hidden = true;
  el("loan-details").hidden = true;
  el("loan-form").hidden = !create;
  if (!create) delete el("loan-form").dataset.wallet;
  el("loan-bar").hidden = create;
  el("loan-intro").hidden = create;
  el("loan-refresh").onclick = s.refresh;
  el("market-link").setAttribute(
    "aria-current",
    r.page === "loans" ? "page" : "false",
  );
  el("mine-link").setAttribute("aria-current", mine ? "page" : "false");
  el("loan-details")
    .querySelectorAll("details")
    .forEach((d) => (d.open = false));
  text("loan-refresh", keepList ? "Updating…" : "Refresh");
  text(
    "loan-intro",
    mine
      ? "Your offers, running loans and receipts."
      : r.page === "loan"
        ? "Check the terms and the addresses before you sign."
        : "Open offers from borrowers and lenders. The first one to accept gets the loan. Offers stay open until they are cancelled.",
  );
  if (receipt && r.page === "loan")
    return showCreationReceipt(s, r.address, receipt);
  progress.hidden = true;
  if (create) {
    setup(s);
    return;
  }
  if (mine && !wallet) {
    text("loan-refresh", "Refresh");
    listBox.hidden = false;
    emptyList(
      s,
      "Find your loans",
      "Connect to see your offers, running loans and receipts.",
      true,
    );
    return;
  }
  progress.hidden = keepList;
  progress.textContent = "Loading from devnet…";
  try {
    if (r.page === "loan") {
      const next = await readAll(rpc, r.address);
      if (!fresh()) return;
      progress.hidden = true;
      detail(s, next);
    } else {
      const found = await discover(rpc, mine ? address(wallet) : undefined);
      if (!fresh()) return;
      progress.hidden = true;
      listBox.className = "surface";
      list(s, found, mine);
    }
  } catch (err) {
    if (!fresh()) return;
    progress.hidden = false;
    progress.replaceChildren(
      node(
        "p",
        (r.page === "loan"
          ? "Could not open this loan. "
          : keepList
            ? "Could not update the list. "
            : "") +
          (err instanceof Error && err.name === "Error"
            ? err.message
            : "Could not verify loan data. Refresh and try again."),
      ),
      button("Try again", s.refresh, "text"),
    );
  } finally {
    if (fresh()) text("loan-refresh", "Refresh");
  }
}
