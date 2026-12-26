import type { Rows } from "./display";
import { impliedRate } from "./loan-interest";
import {
  MAX_DURATION,
  fee,
  makerLocks,
  money,
  opposite,
  takerLocks,
  type Amount,
  type Asset,
  type Loan,
  type Terms,
} from "./loan-wire";
import { closesOnly, type Payout } from "./loan-data";

export const amount = (a: Amount) => money(a.amount, a.coin);

export function date(t: bigint) {
  if (t > 8640000000000n || t < -8640000000000n)
    return t + " seconds since Unix epoch (UTC)";
  return new Date(Number(t * 1000n))
    .toISOString()
    .replace("T", " ")
    .replace(".000Z", " UTC");
}
export function duration(t: bigint) {
  if (!t) return "0 seconds";
  const parts: string[] = [];
  let rest = t;
  for (const [seconds, unit] of [
    [86400n, "day"],
    [3600n, "hour"],
    [60n, "minute"],
    [1n, "second"],
  ] as const) {
    const n = rest / seconds;
    rest %= seconds;
    if (n) parts.push(n + " " + unit + (n === 1n ? "" : "s"));
  }
  return parts.join(" ");
}

// The price of 1 SOL at which the collateral is worth exactly the borrowed amount.
export function breakEven(t: Terms) {
  const [lamports, micro] = t.coin
    ? [t.collateral, t.principal]
    : [t.principal, t.collateral];
  if (!lamports || !micro) return;
  const cents = (micro * 1000000000n * 100n) / (lamports * 1000000n);
  if (!cents) return;
  return cents / 100n + "." + String(cents % 100n).padStart(2, "0");
}

// Nothing is borrowed before somebody accepts, and a cancelled offer never pays a fee.
export function termsRows(t: Terms, phase?: Loan["phase"]): Rows {
  const taken = !!phase && phase !== "Open" && phase !== "Cancelled";
  const price = breakEven(t);
  const rate = impliedRate(t.principal, t.repayment);
  return [
    [taken ? "Borrowed" : "Amount", money(t.principal, t.coin)],
    ["Collateral", money(t.collateral, opposite(t.coin))],
    [
      "Repay in one payment",
      money(t.repayment, t.coin) + (rate ? " · " + rate + " interest" : ""),
    ],
    ["Time to repay", duration(t.duration) + " from the accept"],
    ...((phase !== "Cancelled"
      ? [["Lender pays a 1% fee", money(fee(t.principal), t.coin)]]
      : []) as Rows),
    ...(price
      ? ([["Loan equals collateral at", "1 SOL = " + price + " USDC"]] as Rows)
      : []),
  ];
}

export const belowFee =
  "The interest is lower than the 1% fee. The lender gets back less than it pays, even if the loan is repaid.";
// The program accepts any terms. Point out the ones that hurt somebody.
export function termsWarnings(t: Terms) {
  const list: string[] = [];
  if (!t.principal)
    list.push("The borrower receives nothing, but still has to repay.");
  if (!t.collateral)
    list.push("There is no collateral. The lender gets nothing if unpaid.");
  if (t.repayment < t.principal)
    list.push("The lender gets back less than it lends.");
  else if (t.repayment < t.principal + fee(t.principal)) list.push(belowFee);
  else if (t.principal && t.repayment > 2n * t.principal)
    list.push("The borrower must repay more than twice the borrowed amount.");
  if (t.duration < 3600n)
    list.push(
      "Very short: only " +
        duration(t.duration) +
        " to repay. The lender can claim the collateral right after that.",
    );
  if (t.duration > MAX_DURATION)
    list.push(
      "Very long: the lender can only claim after " +
        duration(t.duration) +
        ".",
    );
  return list;
}
// The words for funds that leaves a loan. A payout with this wallet as receiver is named
// by what it is, another one by who gets it.
export function payoutLabel(l: Loan, p: Payout, wallet: string) {
  if (p.to !== wallet)
    return p.op === "refund" ? "Deposit of the maker" : "To " + receiver(l, p);
  if (p.op === "refund") return "Your deposit";
  if (l.phase === "Cancelled")
    return l.terms.side === "borrower" && p.coin === makerLocks(l.terms).coin
      ? "Your collateral"
      : "Your funds";
  return p.coin !== l.terms.coin
    ? "Your collateral"
    : l.phase === "Repaid"
      ? "Your repayment"
      : "Your funds";
}
export const receiver = (l: Loan, p: Payout) =>
  l.phase === "Cancelled"
    ? "the maker of the offer"
    : p.to === l.lender
      ? "the lender"
      : "the borrower";
// Withdraw repayment, Withdraw collateral, Withdraw deposit ...
export function withdrawTitle(l: Loan, payouts: Payout[], wallet: string) {
  const names = payouts
    .filter((p) => p.to === wallet && !closesOnly(p))
    .map((p) => payoutLabel(l, p, wallet).replace("Your ", ""));
  if (names.includes("funds")) return "Withdraw your funds";
  return ("Withdraw " + names.join(" and ")).trim();
}
export const cost = (t: Terms) => amount(takerLocks(t));
export const rounding = (coin: Asset) =>
  "Interest rounds up to the nearest " +
  (coin ? "0.000001 USDC." : "0.000000001 SOL.");
export const feePolicy =
  "The lender pays 1% on top of the borrowed amount when the loan starts. The fee rounds up to the smallest unit and goes to the treasury. If the offer is cancelled, no fee is taken.";
