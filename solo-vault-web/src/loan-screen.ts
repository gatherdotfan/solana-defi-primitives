import { address, type Address } from "@solana/kit";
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
  balances,
  discover,
  eligible,
  maintenance,
  newLoan,
  originalTerms,
  planLoan,
  readLoan,
  type Maintenance,
} from "./loan-data";
import type { Route } from "./routes";

export type Plan = Awaited<ReturnType<typeof planLoan>>;
type Screen = {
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
function termsRows(t: Terms): Rows {
  return [
    ["Principal", money(t.principal, t.principalAsset)],
    ["Collateral", money(t.collateral, t.collateralAsset)],
    ["Exact repayment", money(t.repayment, t.principalAsset)],
    ["Lender fee · 1%", money(fee(t.principal), t.principalAsset)],
    ["Lender pays", money(t.principal + fee(t.principal), t.principalAsset)],
    ["Fund before", date(t.deadline)],
    ["Term from funding", duration(t.duration)],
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
function phase(l: Loan, now: bigint) {
  if (l.phase === "Open" && l.terms!.deadline <= now)
    return "Unfunded · expired";
  if (l.phase === "Active" && l.maturity <= now) return "Past due";
  return l.pending ? "Delivery pending" : l.phase;
}
export async function reviewRows(plan: Plan, archive?: Terms) {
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
    if (op === "create")
      results.push(["You lock now", money(t.collateral, t.collateralAsset)]);
    results.push(...termsRows(t), [
      "Eligible lender",
      t.allowed === SYSTEM ? "Any eligible wallet" : t.allowed,
    ]);
    if ("maturity" in l && l.maturity)
      results.push(["Maturity", date(l.maturity)]);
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
  item?: Maintenance,
  archive?: Terms,
) {
  const plan = await planLoan(s.rpc, op, address(s.wallet), target, item);
  check(s.fresh(), "Page or wallet changed. Review again.");
  await s.review(plan, titles[op], await reviewRows(plan, archive));
}
function setup(s: Screen) {
  const form = el<HTMLFormElement>("loan-form");
  const keepDraft = form.dataset.borrower === "" && !!s.wallet;
  form.dataset.borrower = s.wallet;
  if (!keepDraft) form.reset();
  const submitButton = el<HTMLButtonElement>("review-offer");
  el("borrower-wallet").replaceChildren(
    s.wallet
      ? s.addressLine(s.wallet, "borrower")
      : node("p", "Connect a wallet to make an offer.", "hint"),
  );
  const today = new Date();
  text(
    "utc-now",
    "Current time · " + date(BigInt(Math.floor(today.getTime() / 1000))),
  );
  if (!keepDraft)
    field("fund-by").value = new Date(today.getTime() + 86400000)
      .toISOString()
      .slice(0, 16);
  const kind = (id: string): Asset => (field(id).value === "SOL" ? 0 : 1);
  function summary() {
    const pt = kind("principal-asset"),
      ct = kind("collateral-asset");
    const restricted = field("audience").value === "restricted";
    field("allowed-lender").required = restricted;
    el("lender-field").hidden = !restricted;
    text("repay-unit", symbols[pt]);
    const shown = (id: string, a: Asset) => {
      try {
        return money(units(field(id).value, a), a);
      } catch {
        return "—";
      }
    };
    let cost = "—";
    try {
      cost = money(fee(units(field("principal").value, pt)), pt);
    } catch {}
    s.rows("offer-summary", [
      ["You receive", shown("principal", pt)],
      ["You lock", shown("collateral", ct)],
      ["You repay", shown("repayment", pt)],
      ["Lender fee", cost],
    ]);
  }
  form.oninput = summary;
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
      const allowed =
        field("audience").value === "restricted"
          ? address(field("allowed-lender").value.trim())
          : SYSTEM;
      check(
        allowed !== SYSTEM || field("audience").value === "public",
        "Select a valid lender.",
      );
      const target = await newLoan(s.rpc, address(s.wallet), {
        principalAsset: pt,
        collateralAsset: ct,
        principal: units(field("principal").value, pt),
        collateral: units(field("collateral").value, ct),
        repayment: units(field("repayment").value, pt),
        duration:
          BigInt(field("loan-duration").value) *
          BigInt(field("duration-unit").value),
        deadline: BigInt(Date.parse(field("fund-by").value + "Z")) / 1000n,
        allowed,
      });
      check(s.fresh(), "Wallet changed. Review again.");
      await submit(s, "create", target);
    });
  };
}
function list(s: Screen, loans: Loan[], now: bigint, mine: boolean) {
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
        t ? money(t.principal, t.principalAsset) : phase(l, now),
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
      node("small", !t ? "Closed" : l.maturity ? "Maturity" : "Fund before"),
      document.createTextNode(date(l.ended || l.maturity || t!.deadline)),
    );
    const badge = node(
      "span",
      mine && t ? phase(l, now) : t ? duration(t.duration) : "Receipt",
      "product-status",
    );
    if (t && t.allowed !== SYSTEM) end.append(node("small", "Restricted"));
    row.append(end, badge);
    box.append(row);
  }
}
async function detail(s: Screen, l: Loan, now: bigint) {
  const { wallet, rpc } = s,
    t = l.terms;
  el("loan-details").hidden = false;
  text("phase", phase(l, now));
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
          ["Funded", date(l.activation)],
          ["Maturity", date(l.maturity)],
        ]
      : [];
  const facts = (terms?: Terms) =>
    s.rows("loan-facts", [
      ...(terms ? termsRows(terms).slice(t ? 1 : 0) : []),
      ...times,
    ]);
  facts(t);
  const archive = el("archive");
  archive.replaceChildren();
  const actions = el("loan-actions"),
    secondary = el("maintenance");
  actions.replaceChildren(node("h2", role(l, wallet) || "Loan actions"));
  secondary.replaceChildren(node("p", "Checking available actions…", "hint"));
  const options = wallet ? eligible(l, address(wallet), now) : [];
  let hint = "";
  if (t && l.phase === "Open") {
    hint =
      now >= t.deadline
        ? "Funding has closed. Anyone can return collateral to the borrower."
        : (t.allowed === SYSTEM
            ? "Public offer. "
            : "Only the specified lender can fund this offer. Share the link directly. ") +
          "The term starts when funding succeeds. The lender pays the principal plus a 1% fee rounded up to the smallest unit.";
  } else if (l.phase === "Active") {
    hint =
      now >= l.maturity
        ? "Repayment has closed. A transaction is required to send the collateral to the lender."
        : "One exact payment before maturity returns collateral to the borrower. After that, the lender can claim it. Settlement is never automatic.";
    if (options.includes("repay") && wallet !== l.borrower)
      hint +=
        " You are paying for another borrower. You won’t receive the collateral.";
  } else
    hint = l.pending
      ? money(l.pending, 1) +
        " is held for the lender. Restore the lender’s canonical USDC account, then submit delivery. Funds stay pending until delivery succeeds."
      : "This loan is closed. Check recovery and maintenance for any remaining refunds.";
  actions.append(node("p", hint, "loan-risk"));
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
  if (wallet && t && !options.length)
    actions.append(
      node("p", "No action available to this wallet right now.", "hint"),
    );
  const history = !t ? originalTerms(rpc, l).catch(() => undefined) : undefined;
  if (history) {
    archive.textContent = "Looking up original terms…";
    void history.then((result) => {
      if (!s.fresh()) return;
      if (!result) {
        archive.textContent =
          "Original terms and funding dates unavailable. This receipt only records the outcome and remaining obligations.";
        return;
      }
      facts(result.terms);
      if (result.terms.allowed !== SYSTEM)
        s.rows("loan-parties", [
          ...parties,
          ["Original permitted lender", result.terms.allowed],
        ]);
      const link = document.createElement("a");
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
    const { items, warnings } = await maintenance(rpc, l);
    if (!s.fresh()) return;
    secondary.replaceChildren();
    if (!wallet && items.some((i) => i.op !== "deliver"))
      secondary.append(button("Connect wallet", s.connect));
    if (!items.length && !warnings.length)
      secondary.append(node("p", "No maintenance needed.", "hint"));
    for (const warning of warnings)
      secondary.append(node("p", warning, "hint"));
    for (const item of items) {
      const box = item.op === "deliver" ? actions : secondary;
      box.append(
        node(
          "p",
          titles[item.op] +
            " · " +
            money(item.amount, item.token ? 1 : 0) +
            " to",
          "hint",
        ),
        s.addressLine(item.destination, "destination"),
      );
      if (wallet)
        box.append(
          button(
            titles[item.op],
            () =>
              s.run(async () => {
                const result = await history;
                check(s.fresh(), "Page changed.");
                await submit(s, item.op, l, item, result?.terms);
              }),
            item.op === "deliver" ? "primary" : "secondary",
          ),
        );
    }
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
  ["loans", "loan", "myLoans", "newLoan"].includes(r.page);
export async function showLoans(r: Route, s: Screen) {
  const { wallet, rpc, fresh } = s,
    mine = r.page === "myLoans",
    create = r.page === "newLoan";
  const progress = el("loan-progress"),
    listBox = el("loan-list");
  listBox.replaceChildren();
  listBox.className = "surface";
  listBox.hidden = true;
  el("loan-details").hidden = true;
  el("loan-form").hidden = !create;
  if (!create) delete el("loan-form").dataset.borrower;
  el("loan-refresh").hidden = create;
  el("loan-refresh").onclick = s.refresh;
  el("market-link").setAttribute(
    "aria-current",
    r.page === "loans" ? "page" : "false",
  );
  el("mine-link").setAttribute("aria-current", mine ? "page" : "false");
  el("loan-details")
    .querySelectorAll("details")
    .forEach((d) => (d.open = false));
  text(
    "loan-intro",
    mine
      ? "Offers, active loans and receipts for your connected wallet."
      : create
        ? "Propose your terms. Review costs and addresses before you sign."
        : r.page === "loan"
          ? "Check the terms and full addresses before signing."
          : "Explore open offers. Lenders pay the principal plus a 1% origination fee.",
  );
  text("loan-balance", "");
  if (wallet) {
    text("loan-balance", "Checking wallet balances…");
    void balances(rpc, address(wallet))
      .then((b) => {
        if (fresh())
          text(
            "loan-balance",
            "Wallet balance · " + sol(b.sol) + " · " + money(b.usdc, 1),
          );
      })
      .catch(() => {
        if (fresh()) text("loan-balance", "Wallet balances unavailable.");
      });
  }
  progress.hidden = true;
  if (create) {
    setup(s);
    return;
  }
  if (mine && !wallet) {
    list(s, [], 0n, true);
    return;
  }
  progress.hidden = false;
  progress.textContent = "Loading from devnet…";
  try {
    if (r.page === "loan") {
      const { loan, now } = await readLoan(rpc, address(r.address));
      if (!fresh()) return;
      progress.hidden = true;
      await detail(s, loan, now);
    } else {
      const result = await discover(rpc, mine ? address(wallet) : undefined);
      if (!fresh()) return;
      progress.hidden = true;
      list(s, result.loans, result.now, mine);
    }
  } catch (err) {
    if (!fresh()) return;
    progress.hidden = false;
    progress.replaceChildren(
      node("p", err instanceof Error ? err.message : "Could not load loans."),
      button("Try again", s.refresh, "text"),
    );
  }
}
