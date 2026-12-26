import { sol, type Rows } from "./display";
import {
  check,
  fee,
  makerLocks,
  money,
  opposite,
  type Loan,
} from "./loan-wire";
import { impliedRate } from "./loan-interest";
import { closesOnly, pays, type Plan } from "./loan-data";
import {
  amount,
  date,
  duration,
  payoutLabel,
  termsWarnings,
  withdrawTitle,
} from "./loan-text";

type ReviewSummary = {
  title: string;
  facts: Rows;
  note: string;
  collateralRisk?: boolean;
  rent: bigint;
};

// debit already includes the rent funded by this wallet. Show the total SOL
// movement separately when some SOL is being transferred or locked.
export function solCosts(
  debit: bigint,
  rent: bigint,
  network?: number | null,
): Rows {
  check(debit >= rent && rent >= 0n, "Invalid SOL debit.");
  const known = network != null;
  if (known)
    check(
      Number.isSafeInteger(network) && network >= 0,
      "Invalid network fee.",
    );
  const cost = (amount: bigint) =>
    known ? sol(amount + BigInt(network)) : sol(amount) + " + fee";
  const costs: Rows = [
    ["Network fee", known ? sol(BigInt(network)) : "Check in wallet"],
    ["Account rent", sol(rent)],
    ["Estimated SOL cost", known ? cost(rent) : "Check in wallet"],
  ];
  if (debit > rent) costs.push(["Est. total SOL debit", cost(debit)]);
  return costs;
}

export function loanSummary(plan: Plan): ReviewSummary {
  const { op, state: l, payer, rent, comfort, payouts } = plan;
  const { terms: t } = l;
  const principal = money(t.principal, t.coin);
  const collateral = money(t.collateral, opposite(t.coin));
  const repayment = money(t.repayment, t.coin);
  const rate = impliedRate(t.principal, t.repayment);
  const cost = pays(op, t);
  const summary = (title: string, facts: Rows, note: string) => ({
    title,
    facts,
    note: [...plan.warnings, note].join(" "),
    rent,
  });
  if (op === "create" || op === "accept") {
    check(cost);
    // The person who reviews is the maker for a new offer, and the other side for an accept.
    const lends = (t.side === "lender") === (op === "create");
    const strange = termsWarnings(t);
    const facts: Rows = [
      [
        !lends
          ? "Collateral you lock now"
          : op === "create"
            ? "You lock now"
            : "You pay now",
        amount(cost),
      ],
      ...((lends
        ? [
            ["Lent to the borrower", principal],
            ["Includes 1% fee", money(fee(t.principal), t.coin)],
            ["You get back", repayment + (rate ? " · " + rate : "")],
            ["Or, if unpaid", collateral],
          ]
        : [
            [
              op === "create" ? "You receive when accepted" : "You receive now",
              principal,
            ],
            ["You repay once", repayment + (rate ? " · " + rate : "")],
          ]) as Rows),
      [
        "Time to repay",
        duration(t.duration) +
          (op === "create" ? " from the accept" : " from now"),
      ],
    ];
    if (op === "accept")
      facts.push([t.side === "borrower" ? "Borrower" : "Lender", l.maker]);
    return {
      ...summary(
        op === "create"
          ? lends
            ? "Offer to lend"
            : "Offer to borrow"
          : lends
            ? "Lend to this borrower"
            : "Borrow from this lender",
        facts,
        [
          ...strange,
          op === "create"
            ? "Anyone can accept this offer at any time until you cancel it, also after the price has moved."
            : "",
          lends
            ? "Repayment is not guaranteed. If unpaid at the deadline, you can claim the collateral."
            : "If you miss the deadline, the lender can claim your collateral.",
          op === "create"
            ? "About half of the account rent comes back at the end. The rest stays in the receipt for ever."
            : "",
        ]
          .filter(Boolean)
          .join(" "),
      ),
      collateralRisk: !lends,
    };
  }
  if (op === "cancel")
    return summary(
      "Cancel offer",
      [["You get back", amount(makerLocks(t))]],
      "This closes the offer. After that, you withdraw your funds in a second step.",
    );
  if (op === "repay") {
    check("deadline" in l && l.borrower && l.lender);
    const other = payer !== l.borrower;
    return summary(
      other ? "Repay for another wallet" : "Repay loan",
      [
        ["You pay now", repayment],
        ["Deadline", date(l.deadline)],
        [
          comfort ? "Collateral returned now" : "Collateral returned later",
          collateral,
        ],
        [other ? "Collateral goes to the borrower" : "Borrower", l.borrower],
        ["Lender", l.lender],
      ],
      (other
        ? "You pay the debt of somebody else. Only the borrower gets the collateral. "
        : "") +
        (comfort || plan.warnings.length
          ? "This settles the debt. You owe nothing after it."
          : "This settles the debt. You owe nothing after it. The collateral can be withdrawn in a separate step."),
    );
  }
  if (op === "claim") {
    check(l.lender);
    return summary(
      "Claim collateral",
      [
        [
          comfort ? "You receive now" : "Yours to withdraw after this",
          collateral,
        ],
        ["Lender", l.lender],
      ],
      "This ends the loan as defaulted. It cannot be undone, and the borrower can no longer repay.",
    );
  }
  check("phase" in l);
  const loan = l as Loan;
  const others = payouts.some((p) => p.to !== payer && !closesOnly(p));
  return summary(
    withdrawTitle(loan, payouts, payer),
    payouts.flatMap(
      (p): Rows =>
        closesOnly(p)
          ? [["Close the empty USDC account", "Needed for the deposit"]]
          : [
              [payoutLabel(loan, p, payer), money(p.amount, p.coin)],
              ["Goes to", p.to],
            ],
    ),
    (others
      ? "This also pays the others what is theirs. Those funds come from the loan, not from your wallet. "
      : "") +
      (plan.paysFor
        ? `You also pay for a USDC account, because ${plan.paysFor === loan.borrower ? "the borrower" : "the lender"} has none. `
        : "") +
      "You pay only the SOL costs shown below.",
  );
}
