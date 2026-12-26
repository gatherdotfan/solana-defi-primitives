import { makerLocks, type Loan } from "./loan-wire";

export const offerOrder = {
  largest: "Most funds locked",
  shortest: "Shortest time to repay",
  longest: "Longest time to repay",
  cheapest: "Lowest interest",
  dearest: "Highest interest",
};
export const myLoanOrder = {
  current: "Active & open first",
  recent: "Recently ended",
  status: "Status (A–Z)",
};
export type LoanOrder = keyof typeof offerOrder | keyof typeof myLoanOrder;

// What the reader would do with an offer that somebody else made.
export const offerFilters = {
  all: "All offers",
  "lender-0": "I can lend SOL",
  "lender-1": "I can lend USDC",
  "borrower-0": "I can borrow SOL",
  "borrower-1": "I can borrow USDC",
};
export type OfferFilter = keyof typeof offerFilters;
export function matchesFilter(loan: Loan, filter: OfferFilter) {
  if (filter === "all") return true;
  const wanted = loan.terms.side === "borrower" ? "lender" : "borrower";
  return filter === wanted + "-" + loan.terms.coin;
}

// Overdue is not defaulted: the borrower can still repay until the lender claims.
export function phaseLabel(loan: Loan, now: bigint) {
  return loan.phase === "Active" && loan.deadline <= now
    ? "Overdue"
    : loan.phase;
}

function compare<T extends string | bigint>(a: T, b: T) {
  return a < b ? -1 : a > b ? 1 : 0;
}
// Interest as a fraction, compared without rounding.
function interest(a: Loan, b: Loan) {
  const [x, y] = [a.terms, b.terms];
  if (!x.principal || !y.principal)
    return compare(y.principal ? 1n : 0n, x.principal ? 1n : 0n);
  return compare(x.repayment * y.principal, y.repayment * x.principal);
}

export function sortLoans(
  loans: readonly Loan[],
  now: bigint,
  order: LoanOrder,
) {
  const over = (l: Loan) => l.phase !== "Open" && l.phase !== "Active";
  // SOL and USDC have no common price here. So the largest of both come first, then
  // the second largest of both, and so on.
  const place = new Map<Loan, number>();
  if (order === "largest")
    for (const coin of [0, 1])
      loans
        .filter((l) => makerLocks(l.terms).coin === coin)
        .sort(
          (a, b) =>
            compare(makerLocks(b.terms).amount, makerLocks(a.terms).amount) ||
            compare(a.address, b.address),
        )
        .forEach((l, i) => place.set(l, 2 * i + coin));
  const time = (l: Loan) => (over(l) ? -l.ended : l.deadline);
  return [...loans].sort((a, b) => {
    let first = 0;
    if (order === "largest") first = place.get(a)! - place.get(b)!;
    else if (order === "shortest")
      first = compare(a.terms.duration, b.terms.duration);
    else if (order === "longest")
      first = compare(b.terms.duration, a.terms.duration);
    else if (order === "cheapest") first = interest(a, b);
    else if (order === "dearest") first = interest(b, a);
    else if (order === "status")
      first = compare(phaseLabel(a, now), phaseLabel(b, now));
    else {
      const rank = (l: Loan) =>
        order === "recent"
          ? Number(!over(l))
          : l.phase === "Active"
            ? 0
            : l.phase === "Open"
              ? 1
              : 2;
      first = rank(a) - rank(b);
    }
    return first || compare(time(a), time(b)) || compare(a.address, b.address);
  });
}
