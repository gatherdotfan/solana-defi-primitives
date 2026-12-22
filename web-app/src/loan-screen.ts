import { activity, archived, loanPages, invitationCount } from "./chain-index";
import {
  sortLoans,
  phaseLabel,
  myLoanOrder,
  offerOrder,
  type LoanOrder,
} from "./loan-sort";
import { address, isAddress, type Address } from "@solana/kit";
import { explorer, SYSTEM } from "./vault";
import { DevnetRpc } from "./rpc";
import { sol, short, type Rows } from "./display";
import {
  LOAN,
  RECOVERY,
  REVENUE,
  USDC,
  ata,
  check,
  fee,
  money,
  symbols,
  units,
  type Loan,
  type Op,
  type Terms,
  type Asset,
} from "./loan-wire";
import {
  discover,
  eligible,
  maintenance,
  newLoan,
  originalTerms,
  planLoan,
  readLoan,
  type Maintenance,
} from "./loan-data";
import { parseRate, formatRate, repaymentFor } from "./loan-interest";
import type { LoanClock } from "./loan-clock";
import type { Route } from "./routes";

export type Plan = Awaited<ReturnType<typeof planLoan>>;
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
  review: (
    plan: Plan,
    title: string,
    values: Rows,
    bps?: bigint,
  ) => Promise<void>;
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
export function date(t: bigint) {
  if (t > 8640000000000n || t < -8640000000000n)
    return t + " seconds since Unix epoch (UTC)";
  return new Date(Number(t * 1000n))
    .toISOString()
    .replace("T", " ")
    .replace(".000Z", " UTC");
}
export function duration(t: bigint) {
  for (const [seconds, unit] of [
    [86400n, "day"],
    [3600n, "hour"],
    [60n, "minute"],
    [1n, "second"],
  ] as const) {
    if (t % seconds === 0n)
      return String(t / seconds) + " " + unit + (t === seconds ? "" : "s");
  }
  throw Error("Invalid duration");
}
const titles: Record<Op, string> = {
  create: "Create loan offer",
  fund: "Fund offer",
  cancel: "Cancel offer",
  expire: "Return collateral",
  repay: "Repay loan",
  claim: "Claim collateral",
  refund: "Refund state rent",
  deliver: "Deliver pending USDC",
  closeCollateral: "Close empty collateral account",
  closePayment: "Close empty repayment account",
  sweepSol: "Sweep surplus SOL",
  sweepCollateral: "Sweep surplus collateral USDC",
  sweepPayment: "Sweep surplus repayment USDC",
};
const completed: Record<Op, string> = {
  create: "Loan offer created.",
  fund: "Offer funded.",
  repay: "Repayment confirmed.",
  cancel: "Offer cancelled. Collateral returned to the borrower.",
  expire: "Expired offer closed. Collateral returned to the borrower.",
  claim: "Collateral sent to the lender.",
  refund: "State rent refunded to the original rent payer.",
  closePayment: "Empty repayment account closed.",
  closeCollateral: "Empty collateral account closed.",
  deliver: "Pending USDC delivered to the lender.",
  sweepSol: "Surplus SOL sent to the recovery treasury.",
  sweepPayment: "Surplus USDC sent to the recovery treasury.",
  sweepCollateral: "Surplus USDC sent to the recovery treasury.",
};

export function loanConfirmation(title: string) {
  const operation = (Object.keys(titles) as Op[]).find(
    (op) => titles[op] === title,
  );
  return operation
    ? completed[operation]
    : "Loan transaction confirmed on devnet.";
}

function rounding(asset: Asset) {
  return (
    "Interest rounds up to the nearest " +
    (asset ? "0.000001 USDC." : "0.000000001 SOL.")
  );
}
const feePolicy =
  "The lender pays 1% on top of the principal, separate from your interest. The fee rounds up to the smallest unit.";

function borrowerRows(
  asset: Asset,
  principal?: bigint,
  bps?: bigint,
  amounts?: ReturnType<typeof repaymentFor>,
): Rows {
  return [
    ["Principal", principal === undefined ? "—" : money(principal, asset)],
    ["Term interest rate", bps === undefined ? "—" : formatRate(bps)],
    ["Interest amount", amounts ? money(amounts.interest, asset) : "—"],
    ["Total repayment", amounts ? money(amounts.repayment, asset) : "—"],
  ];
}
function lenderRows(asset: Asset, principal?: bigint): Rows {
  return [
    [
      "Origination fee · 1%",
      principal === undefined ? "—" : money(fee(principal), asset),
    ],
    [
      "Lender pays",
      principal === undefined ? "—" : money(principal + fee(principal), asset),
    ],
  ];
}
function termsRows(t: Terms, phase: Loan["phase"]): Rows {
  const funded =
    phase === "Active" || phase === "Repaid" || phase === "Defaulted";
  return [
    ["Principal", money(t.principal, t.principalAsset)],
    ["Collateral", money(t.collateral, t.collateralAsset)],
    ["Exact repayment", money(t.repayment, t.principalAsset)],
    ["Lender fee · 1%", money(fee(t.principal), t.principalAsset)],
    [
      funded ? "Lender paid" : "Lender pays",
      money(t.principal + fee(t.principal), t.principalAsset),
    ],
    [
      phase === "Open" ? "Offer expires" : "Original offer expiry",
      date(t.deadline),
    ],
    ["Time to repay", duration(t.duration)],
  ];
}
function role(l: Loan, w: string) {
  return w === l.borrower
    ? "Borrower"
    : w === l.lender
      ? "Lender"
      : l.terms?.allowed === w
        ? "Invited lender"
        : "";
}
const tones = {
  Open: "open",
  Active: "active",
  Cancelled: "closed",
  Expired: "closed",
  Repaid: "success",
  Defaulted: "danger",
  "Offer expired": "warning",
  "Past due": "danger",
  "Delivery pending": "warning",
} as const;

function showPhase(badge: HTMLElement, l: Loan, now: bigint) {
  const label = phaseLabel(l, now);
  badge.textContent = label;
  badge.dataset.tone = tones[label];
}
export async function reviewRows(plan: Plan, archive?: Terms, bps?: bigint) {
  const {
    op,
    state: l,
    rent,
    stateRent,
    owners,
    maintenanceItem: item,
    fallback,
    H,
  } = plan;
  const t = l.terms ?? archive,
    results: Rows = [
      ["Loan", l.address],
      ["Borrower", l.borrower],
    ];
  if (l.lender !== SYSTEM) results.push(["Lender", l.lender]);
  if (t) {
    if (op === "fund")
      results.push([
        "You pay now",
        money(t.principal + fee(t.principal), t.principalAsset),
      ]);
    if (op === "repay")
      results.push(["You pay now", money(t.repayment, t.principalAsset)]);
    if (op === "create") {
      check(bps !== undefined, "Review the full-term interest rate again.");
      const amounts = repaymentFor(t.principal, bps);
      check(
        amounts.repayment === t.repayment,
        "Repayment changed. Review again.",
      );
      results.unshift(
        ["You lock now", money(t.collateral, t.collateralAsset)],
        ...borrowerRows(t.principalAsset, t.principal, bps, amounts),
        ["Rounding", rounding(t.principalAsset)],
        ...lenderRows(t.principalAsset, t.principal),
        ["Fee policy", feePolicy],
        ["Offer expires", date(t.deadline)],
        ["Time to repay", duration(t.duration) + " from funding"],
      );
    } else if ("phase" in l) results.push(...termsRows(t, l.phase));
    results.push([
      "Eligible lender",
      t.allowed === SYSTEM ? "Any eligible wallet" : t.allowed,
    ]);
    if ("maturity" in l && l.maturity)
      results.push(["Repayment deadline", date(l.maturity)]);
    else if (l.terms)
      results.push([
        "Timing",
        "The term starts at funding. Repay once before maturity or the lender may claim collateral.",
      ]);
  } else results.push(["Original terms", "Unavailable from finalized history"]);
  if (op === "create")
    results.push(
      [
        "Collateral destination",
        l.collateralAsset ? await ata(l.address) : l.address,
      ],
      ["Rent payer", l.rentPayer],
      ["Receipt", "Part of the state rent stays locked permanently."],
    );
  if (op === "fund")
    results.push(
      ["Lender", plan.payer],
      [
        "Principal goes to",
        l.principalAsset ? await ata(l.borrower) : l.borrower,
      ],
      ["Fee destination", l.principalAsset ? await ata(REVENUE) : REVENUE],
      [
        "Fee policy",
        "Rounded up to the smallest unit. Repayment is not guaranteed.",
      ],
    );
  if (op === "repay") {
    if (plan.payer !== l.borrower)
      results.push([
        "Payment for another wallet",
        "You pay the full amount. Only the borrower receives the collateral.",
      ]);
    results.push([
      "Payment destination",
      fallback
        ? await ata(H)
        : l.principalAsset
          ? await ata(l.lender)
          : l.lender,
    ]);
    if (fallback)
      results.push(
        [
          "Pending delivery",
          "The lender’s USDC account has a different owner. Payment stays in custody until the lender restores that account. Collateral returns now.",
        ],
        ["Only final destination", await ata(l.lender)],
      );
  }
  if (["repay", "claim", "cancel", "expire"].includes(op)) {
    const dest = op === "claim" ? l.lender : l.borrower;
    results.push(
      ["Collateral goes to", l.collateralAsset ? await ata(dest) : dest],
      ["State rent refund to", l.rentPayer],
    );
  }
  if (item) {
    results.push(
      ["Source", item.source],
      ["Estimated transfer", money(item.amount, item.token ? 1 : 0)],
      ["Fixed destination", item.destination],
    );
    if (op.startsWith("sweep"))
      results.push(
        ["Recovery treasury", RECOVERY],
        [
          "Surplus",
          "Only excess at execution goes to the treasury. It cannot be returned to the sender.",
        ],
      );
    if (op.startsWith("close"))
      results.push([
        "Rent cap",
        "Any lamports above current account rent remain in the loan.",
      ]);
  }
  for (const [owner, account] of owners) {
    const label =
      owner === l.address
        ? "Collateral"
        : owner === H
          ? "Repayment custody"
          : owner === l.borrower
            ? "Borrower"
            : owner === l.lender
              ? "Lender"
              : owner === REVENUE
                ? "Treasury"
                : owner === RECOVERY
                  ? "Recovery"
                  : "Payer";
    results.push([label + " USDC account", account]);
  }
  results.push(
    ["Estimated state rent", sol(stateRent)],
    ["Estimated account rent", sol(rent - stateRent)],
  );
  if (owners.size)
    results.push([
      "Token accounts",
      "You pay rent only for accounts missing at execution. Custody rent goes to the original rent payer when closed.",
    ]);
  return results;
}
export function debit(plan: Plan) {
  const {
    state: { terms: t },
    op,
    rent,
  } = plan;
  if (!t) return rent;
  return (
    rent +
    (op === "create" && !t.collateralAsset
      ? t.collateral
      : op === "fund" && !t.principalAsset
        ? t.principal + fee(t.principal)
        : op === "repay" && !t.principalAsset
          ? t.repayment
          : 0n)
  );
}
async function submit(
  s: Screen,
  op: Op,
  target: Parameters<typeof planLoan>[3],
  {
    item,
    archive,
    bps,
  }: { item?: Maintenance; archive?: Terms; bps?: bigint } = {},
) {
  const plan = await planLoan(s.rpc, op, address(s.wallet), target, item);
  check(s.fresh(), "Page or wallet changed. Review again.");
  await s.review(plan, titles[op], await reviewRows(plan, archive, bps), bps);
}
function localInput(date: Date) {
  return new Date(date.getTime() - date.getTimezoneOffset() * 60000)
    .toISOString()
    .slice(0, 16);
}
function expiryLabel(ms: number) {
  const local = new Date(ms).toLocaleString("en-US", {
    month: "short",
    day: "numeric",
    year: "numeric",
    hour: "numeric",
    minute: "2-digit",
    timeZoneName: "short",
  });
  const utc = date(BigInt(ms) / 1000n).replace(":00 UTC", " UTC");
  return local.endsWith(" UTC") ? local : local + "\n" + utc;
}

function setup(s: Screen) {
  const form = el<HTMLFormElement>("loan-form");
  const keepDraft = form.dataset.borrower === "" && !!s.wallet;
  form.dataset.borrower = s.wallet;
  if (!keepDraft) form.reset();
  const submitButton = el<HTMLButtonElement>("review-offer");
  const choice = (name: string) =>
    (form.elements.namedItem(name) as RadioNodeList).value;
  const syncCustomFields = (name: "term" | "window") => {
    const group = el<HTMLFieldSetElement>("custom-" + name);
    group.disabled = group.hidden = choice(name) !== "custom";
  };
  const cutoff = field("fund-by");
  function pickWindow() {
    if (choice("window") === "custom") return;
    const time =
      Math.ceil(Date.now() / 60000) * 60000 +
      Number(choice("window")) * 86400000;
    cutoff.value = localInput(new Date(time));
    cutoff.dataset.time = String(time);
  }
  if (!keepDraft) pickWindow();
  function expiry() {
    if (choice("window") !== "custom") return Number(cutoff.dataset.time);
    const ms = Date.parse(cutoff.value);
    return Number.isFinite(ms) && localInput(new Date(ms)) === cutoff.value
      ? ms
      : NaN;
  }
  function term() {
    return choice("term") === "custom"
      ? BigInt(field("loan-duration").value) *
          BigInt(field("duration-unit").value)
      : BigInt(choice("term")) * 86400n;
  }
  function pair(source: string) {
    const other =
      source === "principal-asset" ? "collateral-asset" : "principal-asset";
    const selected = field(source).value;
    field(other).value = field("same-asset").checked
      ? selected
      : selected === "SOL"
        ? "USDC"
        : "SOL";
  }
  const kind = (id: string): Asset => (field(id).value === "SOL" ? 0 : 1);
  function summary() {
    const pt = kind("principal-asset"),
      ct = kind("collateral-asset");
    const restricted = choice("audience") === "restricted";
    field("allowed-lender").required = restricted;
    el("lender-field").hidden = !restricted;
    el("public-hint").hidden = restricted;
    syncCustomFields("term");
    syncCustomFields("window");
    const ms = expiry();
    const valid = ms > Date.now();
    cutoff.setCustomValidity(valid ? "" : "Choose a future date and time.");
    text(
      "expires",
      valid ? "Expires " + expiryLabel(ms) : "Choose a future date and time.",
    );
    text("rounding", rounding(pt));
    let principal: bigint | undefined,
      collateral = "—",
      bps: bigint | undefined,
      amounts;
    const rate = field("interest");
    const amount = field("principal");
    const locked = field("collateral");
    amount.setCustomValidity("");
    try {
      const value = units(amount.value, pt);
      fee(value);
      principal = value;
    } catch (error) {
      if (amount.value) amount.setCustomValidity((error as Error).message);
    }
    locked.setCustomValidity("");
    try {
      collateral = money(units(locked.value, ct), ct);
    } catch (error) {
      if (locked.value) locked.setCustomValidity((error as Error).message);
    }
    for (const input of [amount, locked]) {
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
    s.rows("offer-summary", [
      ["Collateral", collateral],
      ...borrowerRows(pt, principal, bps, amounts),
    ]);
    const [origination, funding] = lenderRows(pt, principal);
    text("origination-amount", origination[1]);
    text("funding-total", funding[1]);
    text(
      "mobile-total",
      amounts ? "You’ll repay " + money(amounts.repayment, pt) : "",
    );
  }
  text("fee-policy", feePolicy);
  form.oninput = (event) => {
    const target = event.target as HTMLInputElement;
    if (target.name === "window") pickWindow();
    if (target.id === "principal-asset" || target.id === "collateral-asset")
      pair(target.id);
    if (target.id === "same-asset") pair("principal-asset");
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
      const pt = kind("principal-asset"),
        ct = kind("collateral-asset");
      const restricted = choice("audience") === "restricted";
      const allowed = restricted
        ? field("allowed-lender").value.trim()
        : SYSTEM;
      check(
        isAddress(allowed) && (!restricted || allowed !== SYSTEM),
        "Enter a valid lender address.",
      );
      const principal = units(field("principal").value, pt);
      const bps = parseRate(field("interest").value);
      const { repayment } = repaymentFor(principal, bps);
      const target = await newLoan(s.rpc, address(s.wallet), {
        principalAsset: pt,
        collateralAsset: ct,
        principal,
        collateral: units(field("collateral").value, ct),
        repayment,
        duration: term(),
        deadline: BigInt(expiry()) / 1000n,
        allowed,
      });
      check(s.fresh(), "Wallet changed. Review again.");
      await submit(s, "create", target, { bps });
    });
  };
}
const orders = new Map<string, LoanOrder>();
function configureSort(route: Route) {
  const box = el("sort-control");
  const select = el<HTMLSelectElement>("loan-sort");
  const tab = route.page;
  select.onchange = null;
  box.onchange = null;
  box.hidden = tab !== "loans" && tab !== "loanOffers" && tab !== "myLoans";
  if (box.hidden) return;
  const options = tab === "myLoans" ? myLoanOrder : offerOrder;
  select.replaceChildren(
    ...Object.entries(options).map(([key, label]) => new Option(label, key)),
  );
  const key = "loan-sort-" + tab;
  let saved: string | null | undefined = orders.get(key);
  try {
    saved ??= sessionStorage.getItem(key);
  } catch {
    /* Storage is optional. */
  }
  if (saved && Object.hasOwn(options, saved)) select.value = saved;
  box.onchange = () => {
    orders.set(key, select.value as LoanOrder);
    try {
      sessionStorage.setItem(key, select.value);
    } catch {
      /* Keep the in-memory preference. */
    }
  };
}
function list(s: Screen, loans: Loan[], now: bigint, mine: boolean) {
  const sort = el<HTMLSelectElement>("loan-sort");
  sort.onchange = null;
  const box = el("loan-list");
  box.hidden = false;
  if (!loans.length) {
    box.classList.add("loan-empty");
    box.append(
      node(
        "h2",
        mine
          ? !s.wallet
            ? "Find your loans"
            : "No loans for this wallet"
          : "No public offers right now",
      ),
      node(
        "p",
        mine
          ? !s.wallet
            ? "Connect to see your offers, active loans and receipts."
            : "Loans you create or fund will appear here."
          : "Create an offer or refresh to check for new ones.",
      ),
    );
    box.append(
      mine && !s.wallet
        ? button("Connect wallet", s.connect)
        : button("Refresh loans", s.refresh, "secondary"),
    );
    return;
  }
  watchList(s, loans, now);
  const rows = new Map<Loan, HTMLAnchorElement>();
  for (const l of loans) {
    const row = document.createElement("a");
    row.href = "/loans/" + l.address;
    row.dataset.route = "";
    row.className = "loan-row";
    const t = l.terms;
    const cell = (label: string, value: string) => {
      const span = node("span", "");
      span.append(node("small", label), node("strong", value));
      return span;
    };
    row.append(
      cell(
        mine ? role(l, s.wallet) : "Principal",
        t ? money(t.principal, t.principalAsset) : "Loan receipt",
      ),
      cell(
        t ? "Collateral" : "Loan",
        t ? money(t.collateral, t.collateralAsset) : short(l.address),
      ),
      cell(
        t ? "Repayment" : "Assets",
        t
          ? money(t.repayment, t.principalAsset)
          : symbols[l.principalAsset] + " / " + symbols[l.collateralAsset],
      ),
    );
    const end = node("span", "");
    end.append(
      node(
        "small",
        !t
          ? "Closed"
          : l.maturity
            ? "Repayment due"
            : t.deadline <= now
              ? "Expired"
              : "Offer expires",
      ),
      document.createTextNode(date(l.ended || l.maturity || t!.deadline)),
    );
    const badge = node("span", "", "pill");
    showPhase(badge, l, now);
    if (t)
      end.append(
        node(
          "small",
          duration(t.duration) +
            " to repay" +
            (t.allowed !== SYSTEM ? " · Restricted" : ""),
        ),
      );
    row.append(end, badge);
    rows.set(l, row);
  }
  const reorder = () => {
    const ordered = sortLoans(loans, now, sort.value as LoanOrder);
    box.replaceChildren(...ordered.map((loan) => rows.get(loan)!));
  };
  sort.onchange = reorder;
  reorder();
}
export function loanMessage(l: Loan, wallet: string, now: bigint) {
  const t = l.terms,
    borrower = wallet === l.borrower,
    lender = wallet === l.lender;
  if (t && l.phase === "Open") {
    if (now >= t.deadline)
      return "The offer expired without funding. Anyone can return the collateral to the borrower.";
    if (borrower)
      return (
        (t.allowed === SYSTEM
          ? "Your offer is public."
          : "Share this loan link with your chosen lender.") +
        " You can cancel before funding to get your collateral back."
      );
    if (t.allowed !== SYSTEM && t.allowed !== wallet)
      return wallet
        ? "This wallet is neither the borrower nor the invited lender. Switch to the invited wallet to fund this offer."
        : "Only the invited lender can fund this offer.";
    return (
      (t.allowed === wallet
        ? "You’re invited to fund this offer."
        : "This offer is public.") +
      " The lender pays the principal plus a 1% fee rounded up to the smallest unit. Funding starts the repayment period."
    );
  }
  if (t && l.phase === "Active") {
    const collateral = money(t.collateral, t.collateralAsset);
    const repayment = money(t.repayment, t.principalAsset);
    const deadline = date(l.maturity);
    const other = wallet
      ? "This wallet is neither the borrower nor the lender. "
      : "";
    if (now >= l.maturity) {
      if (lender)
        return `Repayment deadline passed. You can now claim ${collateral}. Claiming settles this loan as defaulted.`;
      return (
        (borrower ? "" : other) +
        `The repayment window has closed. The lender can claim ${collateral}. Anyone can submit the transaction. Only the lender receives the collateral.`
      );
    }
    if (lender)
      return `Waiting for repayment. The borrower must repay ${repayment} by ${deadline}. If unpaid at maturity, you can claim ${collateral}.`;
    if (borrower)
      return `Repay ${repayment} before ${deadline} to recover your ${collateral}.`;
    return (
      other +
      (wallet
        ? `You can pay ${repayment} on the borrower’s behalf before ${deadline}. Only the borrower gets the collateral back.`
        : `The borrower must repay ${repayment} before ${deadline} to recover ${collateral}.`)
    );
  }
  if (l.pending)
    return `Repaid. ${money(l.pending, 1)} is held for the lender. Restore the lender’s canonical USDC account, then submit delivery. Funds stay pending until delivery succeeds.`;
  switch (l.phase) {
    case "Repaid":
      return "Repaid in full. The collateral was returned to the borrower.";
    case "Defaulted":
      return "Defaulted. The collateral was sent to the lender.";
    case "Expired":
      return "Expired without funding. The collateral was returned to the borrower.";
    case "Cancelled":
      return "Cancelled by the borrower. The collateral was returned to the borrower.";
    default:
      throw Error("Missing loan terms.");
  }
}

function deadlineOf(l: Loan) {
  return l.phase === "Open" ? l.terms!.deadline : l.maturity;
}

function watchList(s: Screen, loans: Loan[], now: bigint) {
  for (const loan of loans) s.clock.watch(deadlineOf(loan) - now);
}

type Cleanup = Awaited<ReturnType<typeof maintenance>>;
// Only finalized original terms are immutable. Never cache live state or actions.
let lastReceipt:
  | {
      address: Address;
      history: NonNullable<Awaited<ReturnType<typeof originalTerms>>>;
    }
  | undefined;

async function readInvites(s: Screen, wallet: string, confirmed = false) {
  // Finalization can lag a successful action. Keep confirmed read-after-write semantics.
  const indexed = confirmed ? undefined : await invitationCount(wallet);
  if (indexed) return { ...indexed, loans: undefined };
  const direct = await discover(s.rpc, address(wallet), true);
  return {
    ...direct,
    count: direct.loans.length,
    expires: undefined,
    stale: false,
  };
}
function inviteLabel(
  s: Screen,
  result: Awaited<ReturnType<typeof readInvites>>,
  watch = true,
) {
  text(
    "offers-link",
    "Offers for you (" +
      result.count +
      ")" +
      (result.stale ? " · delayed" : ""),
  );
  if (!watch) return;
  if (result.loans) watchList(s, result.loans, result.now);
  else if (result.expires) s.clock.watch(BigInt(result.expires) - result.now);
}

// Read the next view before touching any of the displayed financial state.
export async function refreshLoanDetail(
  s: Screen,
  key: string,
  confirmed = false,
) {
  const { rpc, wallet } = s;
  const [snapshot, invitations] = await Promise.all([
    readLoan(rpc, address(key)).then(async ({ loan, now }) => ({
      loan,
      now,
      cleanup: await maintenance(rpc, loan),
    })),
    wallet ? readInvites(s, wallet, confirmed) : undefined,
  ]);
  if (!s.fresh()) return;
  const { loan, now, cleanup } = snapshot;
  if (invitations) {
    check(
      loan.phase === "Open" ||
        !invitations.loans?.some((item) => item.address === key),
      "Invitations are still updating.",
    );
    inviteLabel(s, invitations);
  }
  el("loan-progress").hidden = true;
  await detail(s, loan, now, cleanup);
}

async function detail(s: Screen, l: Loan, now: bigint, cleanup?: Cleanup) {
  const { wallet, rpc } = s,
    t = l.terms;
  el("loan-sync").hidden = true;
  el("loan-details").hidden = false;
  showPhase(el("phase"), l, now);
  text(
    "loan-head",
    t ? money(t.principal, t.principalAsset) + " principal" : "Loan receipt",
  );
  const parties: Rows = [["Borrower", l.borrower]];
  if (l.lender !== SYSTEM) parties.push(["Lender", l.lender]);
  if (t && l.phase === "Open")
    parties.push([
      "Eligible lender",
      t.allowed === SYSTEM ? "Any eligible wallet" : t.allowed,
    ]);
  s.rows("loan-parties", parties);
  s.rows("loan-technical", [
    ["Loan address", l.address],
    ["Loan ID", String(l.id)],
    ["Bump", String(l.bump)],
    ["Program", LOAN],
    ["USDC mint", USDC],
    [
      "Asset pair",
      symbols[l.principalAsset] + " / " + symbols[l.collateralAsset],
    ],
  ]);
  s.rows("maintenance-keys", [
    ["Original rent payer", l.rentPayer],
    ["Fixed recovery treasury", RECOVERY],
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
  const times: Rows = l.ended
    ? [["Closed", date(l.ended)]]
    : l.maturity
      ? [
          [
            now < l.maturity
              ? wallet === l.borrower
                ? "Repay before"
                : "Repayment due"
              : "Repayment closed",
            date(l.maturity),
          ],
          ["Funded", date(l.activation)],
        ]
      : [];
  const facts = (terms?: Terms) =>
    s.rows("loan-facts", [
      ...times,
      ...(terms ? termsRows(terms, l.phase).slice(t ? 1 : 0) : []),
    ]);
  el("loan-facts").classList.toggle("funded", l.phase === "Active");
  const saved =
    !t && lastReceipt?.address === l.address ? lastReceipt.history : undefined;
  facts(t ?? saved?.terms);
  const archive = el("archive");
  archive.replaceChildren();
  const actions = el("loan-actions"),
    secondary = el("maintenance");
  actions.replaceChildren(node("h2", role(l, wallet) || "Loan actions"));
  if (!cleanup)
    secondary.replaceChildren(node("p", "Checking available actions…", "hint"));
  const options = wallet ? eligible(l, address(wallet), now) : [];
  const left = deadlineOf(l) - now;
  if (t && left > 0n) {
    const timer = node("div", "", "loan-countdown");
    const digits = node("strong", "");
    digits.setAttribute("role", "timer");
    digits.setAttribute("aria-live", "off");
    timer.append(
      node(
        "span",
        l.phase === "Open"
          ? "Offer closes in"
          : wallet === l.borrower
            ? "Time left to repay"
            : "Time to maturity",
      ),
      digits,
    );
    actions.append(timer);
    s.clock.watch(left, digits);
  }
  actions.append(node("p", loanMessage(l, wallet, now), "loan-risk"));
  if (!wallet && (t || l.pending))
    actions.append(button("Connect wallet", s.connect));
  for (const op of options)
    actions.append(
      button(
        op === "claim" && wallet !== l.lender
          ? "Send collateral to lender"
          : titles[op],
        () => s.run(() => submit(s, op, l)),
      ),
    );
  const evidence = activity("loan-history", l.address, s.fresh);
  const history = saved
    ? Promise.resolve(saved)
    : !t
      ? Promise.resolve(evidence).then(async (page) =>
          page
            ? archived(page, l)
            : await originalTerms(rpc, l).catch(() => undefined),
        )
      : undefined;
  if (history) {
    archive.textContent = "Looking up original terms…";
    void history.then((result) => {
      if (!s.fresh()) return;
      if (!result) {
        archive.textContent =
          "Original terms and funding dates unavailable. This receipt only records the outcome and remaining obligations.";
        return;
      }
      if (!("indexed" in result))
        lastReceipt = { address: l.address, history: result };
      facts(result.terms);
      if (result.terms.allowed !== SYSTEM)
        s.rows("loan-parties", [
          ...parties,
          ["Original permitted lender", result.terms.allowed],
        ]);
      const link = document.createElement("a");
      if (!result.signature) {
        archive.textContent =
          "Terms from finalized account data at slot " +
          ("slot" in result ? result.slot : "unknown") +
          ". Creation transaction unavailable.";
        return;
      }
      link.href = explorer(result.signature, "tx");
      link.textContent = "View creation transaction ↗";
      link.target = "_blank";
      link.rel = "noopener noreferrer";
      archive.replaceChildren(
        "Terms from finalized history. Funding and maturity dates aren’t stored on this receipt. ",
        link,
      );
    });
  }
  try {
    const { items, warnings } = cleanup ?? (await maintenance(rpc, l));
    if (!s.fresh()) return;
    secondary.replaceChildren();
    const remaining = items.filter((item) => item.op !== "deliver");
    if (!l.terms && !items.length && !warnings.length)
      secondary.append(node("p", "All cleanup complete", "cleanup-done"));
    if (remaining.length) {
      const heading = node("div", "", "line");
      const count = node(
        "span",
        remaining.length + (remaining.length === 1 ? " step" : " steps"),
        "pill",
      );
      count.id = "cleanup-state";
      count.dataset.tone = "open";
      heading.append(node("h2", "Loan cleanup"), count);
      secondary.append(heading);
    }
    for (const warning of warnings)
      secondary.append(node("p", warning, "hint"));

    // Keep repayment delivery with the primary loan action. Group cleanup by
    // purpose and destination, even if the rent payer is also the treasury.
    const groups = new Map<string, HTMLElement>();
    for (const item of items) {
      const delivery = item.op === "deliver";
      const amount = money(item.amount, item.token ? 1 : 0);
      let box = actions;
      if (delivery) {
        box.append(
          node("p", amount + " to the lender’s USDC account", "hint"),
          s.addressLine(item.destination, "delivery destination"),
        );
      } else {
        const sweep = item.op.startsWith("sweep");
        const key = (sweep ? "surplus:" : "rent:") + item.destination;
        if (!groups.has(key)) {
          const group = node("div", "", "cleanup-group");
          const destination = sweep
            ? "Fixed recovery treasury" + (item.token ? " · USDC account" : "")
            : "Original rent payer";
          group.append(
            node(
              "p",
              sweep
                ? "Surplus goes to the recovery treasury. The sender won’t receive a refund."
                : "Rent returns to the original rent payer.",
              "hint",
            ),
            s.addressLine(item.destination, destination),
          );
          groups.set(key, group);
          secondary.append(group);
        }
        box = groups.get(key)!;
      }
      if (wallet) {
        const action = button(
          titles[item.op],
          () =>
            s.run(async () => {
              const evidence = await history;
              const result =
                evidence && "indexed" in evidence
                  ? await originalTerms(rpc, l).catch(() => undefined)
                  : evidence;
              check(s.fresh(), "Page changed.");
              await submit(s, item.op, l, { item, archive: result?.terms });
            }),
          delivery ? "primary" : "secondary",
        );
        if (!delivery) action.append(node("span", amount));
        box.append(action);
      } else if (!delivery) {
        box.append(node("p", titles[item.op] + " · " + amount, "hint"));
      }
    }
    if (!wallet && remaining.length && !t && !l.pending)
      secondary.append(button("Connect wallet", s.connect));
  } catch {
    if (s.fresh())
      secondary.replaceChildren(
        node(
          "p",
          "Couldn’t load maintenance options. Refresh to try again.",
          "hint",
        ),
      );
  }
}
export const isLoanRoute = (r: Route) =>
  ["loans", "loan", "myLoans", "loanOffers", "newLoan"].includes(r.page);
// A confirmed signature establishes the submitted terms, not the current
// loan phase. Recovery after a reload may only have the loan address.
export type CreationReceipt = { terms?: Terms };
function showCreationReceipt(s: Screen, key: string, receipt: CreationReceipt) {
  const { terms } = receipt;
  text("loan-head", "Loan offer created");
  text("phase", "Confirmed");
  el("phase").dataset.tone = "success";
  el("loan-facts").classList.remove("funded");
  s.rows("loan-facts", terms ? termsRows(terms, "Open") : []);
  text(
    "archive",
    terms
      ? "Terms submitted at creation."
      : "Your offer was confirmed on devnet.",
  );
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
    offers = r.page === "loanOffers",
    create = r.page === "newLoan";
  const progress = el("loan-progress"),
    listBox = el("loan-list");
  if (!keepList) {
    loanPages.reset();
    configureSort(r);
    lastReceipt = undefined;
    listBox.replaceChildren();
    listBox.className = "surface";
    listBox.hidden = true;
  }
  el("loan-sync").hidden = true;
  el("loan-details").hidden = true;
  el("loan-form").hidden = !create;
  if (!create) delete el("loan-form").dataset.borrower;
  el("loan-bar").hidden = create;
  el("loan-intro").hidden = create;
  el("loan-refresh").onclick = s.refresh;
  el("market-link").setAttribute(
    "aria-current",
    r.page === "loans" ? "page" : "false",
  );
  el("mine-link").setAttribute("aria-current", mine ? "page" : "false");
  el("offers-link").setAttribute("aria-current", offers ? "page" : "false");
  if (!keepList)
    text("offers-link", wallet ? "Offers for you (…)" : "Offers for you");
  el("loan-details")
    .querySelectorAll("details")
    .forEach((d) => (d.open = false));
  text("loan-refresh", keepList ? "Updating…" : "Refresh");
  text(
    "loan-intro",
    offers
      ? "Restricted offers addressed to your connected wallet. Funding costs the principal plus a 1% origination fee."
      : mine
        ? "Offers, active loans and receipts for your connected wallet."
        : r.page === "loan"
          ? "Check the terms and full addresses before signing."
          : "These offers are waiting for a lender. Funding costs the principal plus a 1% origination fee.",
  );
  if (receipt && r.page === "loan")
    return showCreationReceipt(s, r.address, receipt);
  const isList = !create && r.page !== "loan";
  const invitations = wallet && !isList ? readInvites(s, wallet) : undefined;
  void invitations
    ?.then((result) => {
      if (fresh()) {
        inviteLabel(s, result, !create);
      }
    })
    .catch(() => {
      if (fresh()) text("offers-link", "Offers for you (unavailable)");
    });
  progress.hidden = true;
  if (create) {
    setup(s);
    return;
  }
  if ((mine || offers) && !wallet) {
    text("loan-refresh", "Refresh");
    listBox.replaceChildren();
    list(s, [], 0n, true);
    return;
  }
  progress.hidden = keepList;
  progress.textContent = "Loading from devnet…";
  try {
    if (r.page === "loan") {
      const { loan, now } = await readLoan(rpc, address(r.address));
      if (!fresh()) return;
      progress.hidden = true;
      await detail(s, loan, now);
    } else {
      const indexed = await loanPages.loans(
        wallet || "",
        offers ? "offers" : mine ? "mine" : "public",
        fresh,
        s.refresh,
      );
      if (!fresh()) return;
      const directInvites =
        !indexed && wallet ? discover(rpc, address(wallet), true) : undefined;
      if (directInvites && !offers)
        void directInvites
          .then((result) => {
            if (fresh()) {
              text(
                "offers-link",
                "Offers for you (" + result.loans.length + ")",
              );
              watchList(s, result.loans, result.now);
            }
          })
          .catch(() => {
            if (fresh()) text("offers-link", "Offers for you (unavailable)");
          });
      const result =
        indexed ??
        (offers
          ? await directInvites!
          : await discover(rpc, mine ? address(wallet) : undefined));
      if (!fresh()) return;
      progress.hidden = true;
      listBox.replaceChildren();
      listBox.className = "surface";
      list(s, result.loans, result.now, mine);
      if (indexed) {
        loanPages.sort(s.refresh);
        if (indexed.expires)
          s.clock.watch(BigInt(indexed.expires) - result.now);
      }
      if (wallet && (offers || indexed))
        text(
          "offers-link",
          "Offers for you (" +
            (indexed?.invitations ?? result.loans.length) +
            ")",
        );
      if (
        indexed &&
        !result.loans.length &&
        Array.from(
          el("loans-filters").querySelectorAll<HTMLInputElement>(
            "select,input",
          ),
        ).some((e) => e.value)
      ) {
        listBox.querySelector("h2")!.textContent = "No matching loans";
        listBox.querySelector("p")!.textContent =
          "Try a different filter or deadline.";
      } else if (offers && !result.loans.length) {
        el("loan-list").querySelector("h2")!.textContent =
          "No offers for you right now";
        el("loan-list").querySelector("p")!.textContent =
          "Open restricted offers addressed to this wallet will appear here.";
      }
    }
  } catch (err) {
    if (!fresh()) return;
    progress.hidden = false;
    progress.replaceChildren(
      node(
        "p",
        (r.page === "loan" || keepList ? "Checking loan status… " : "") +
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
