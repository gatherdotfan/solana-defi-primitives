import type { Loan } from "./loan-wire";

export const offerOrder = {
  soonest: "Earliest deadline",
  latest: "Latest deadline",
};
export const myLoanOrder = {
  current: "Active & open first",
  recent: "Recently closed",
  status: "Status (A–Z)",
};
export type LoanOrder = keyof typeof offerOrder | keyof typeof myLoanOrder;

export function phaseLabel(loan: Loan, now: bigint) {
  if (loan.phase === "Open" && loan.terms!.deadline <= now)
    return "Offer expired";
  if (loan.phase === "Active" && loan.maturity <= now) return "Past due";
  if (loan.pending) return "Delivery pending";
  return loan.phase;
}

function compare<T extends string | bigint>(a: T, b: T) {
  return a < b ? -1 : a > b ? 1 : 0;
}

export function sortLoans(
  loans: readonly Loan[],
  now: bigint,
  order: LoanOrder,
) {
  // A past deadline does not close an offer or settle a loan. Only a
  // receipt supplies an actual close timestamp.
  const rank = (loan: Loan) => {
    if (order === "recent") return loan.terms ? 1 : 0;
    if (order !== "current") return 0;
    const label = phaseLabel(loan, now);
    if (label === "Active" || label === "Open") return 0;
    return loan.terms || loan.pending ? 1 : 2;
  };
  const time = (loan: Loan) => {
    if (!loan.terms) return -loan.ended;
    return order === "latest"
      ? -loan.terms.deadline
      : loan.maturity || loan.terms.deadline;
  };
  return [...loans].sort((a, b) => {
    const group =
      order === "status"
        ? compare(phaseLabel(a, now), phaseLabel(b, now))
        : rank(a) - rank(b);
    return group || compare(time(a), time(b)) || compare(a.address, b.address);
  });
}
