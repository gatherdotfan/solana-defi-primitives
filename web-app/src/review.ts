import { sol, type Rows } from "./display";
import { SYSTEM } from "./vault";
import { check, fee, money, RECOVERY } from "./loan-wire";
import { formatRate, repaymentFor } from "./loan-interest";
import { date, duration, type Plan } from "./loan-screen";

export type ReviewSummary = {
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

export function loanSummary(plan: Plan, bps?: bigint): ReviewSummary {
  const { op, state: loan, payer, rent, maintenanceItem: item } = plan;
  const { terms: t, borrower, lender } = loan;
  const summary = (title: string, facts: Rows, note: string) => ({
    title,
    facts,
    note,
    rent,
  });
  if (item) {
    const amount = money(item.amount, item.token ? 1 : 0);
    if (op === "deliver")
      return summary(
        "Deliver pending USDC",
        [
          ["From custody", amount],
          ["Lender", lender],
        ],
        "The pending repayment goes to the lender’s USDC account. You pay only the SOL costs.",
      );
    if (op.startsWith("sweep"))
      return summary(
        "Recover surplus",
        [
          ["Estimated surplus", amount],
          ["Fixed recovery treasury", RECOVERY],
        ],
        "Only excess funds go to the treasury. The sender receives no refund. You pay only the SOL costs.",
      );
    check(
      op === "refund" || op === "closeCollateral" || op === "closePayment",
      "Unexpected rent transfer.",
    );
    const title =
      op === "refund"
        ? "Refund loan rent"
        : op === "closeCollateral"
          ? "Close empty collateral account"
          : "Close empty repayment account";
    return summary(
      title,
      [
        ["Rent returned", amount],
        ["Original rent payer", item.destination],
      ],
      "The original payer receives the rent. You pay only the SOL costs.",
    );
  }
  check(t, "Missing loan terms.");
  const principal = money(t.principal, t.principalAsset);
  const collateral = money(t.collateral, t.collateralAsset);
  const repayment = money(t.repayment, t.principalAsset);
  if (op === "create") {
    check(bps !== undefined, "Missing interest rate.");
    const { interest, repayment: total } = repaymentFor(t.principal, bps);
    check(total === t.repayment, "Repayment changed. Review again.");
    const facts: Rows = [
      ["Lock now", collateral],
      ["Receive if funded", principal],
      [
        "Full-term interest",
        formatRate(bps) + " · " + money(interest, t.principalAsset),
      ],
      ["Repay once", repayment],
      ["Repay within", duration(t.duration) + " of funding"],
      ["Fund before", date(t.deadline)],
      ["Lender pays", money(t.principal + fee(t.principal), t.principalAsset)],
      ["Includes 1% fee", money(fee(t.principal), t.principalAsset)],
    ];
    if (t.allowed !== SYSTEM)
      facts.push(["Only this lender can fund", t.allowed]);
    return {
      title:
        t.allowed === SYSTEM
          ? "Create public offer"
          : "Create restricted offer",
      facts,
      note: "Collateral at risk if unpaid",
      collateralRisk: true,
      rent,
    };
  }
  if (op === "fund")
    return summary(
      "Fund loan",
      [
        [
          "You pay now",
          money(t.principal + fee(t.principal), t.principalAsset),
        ],
        ["Principal to borrower", principal],
        ["Origination fee · 1%", money(fee(t.principal), t.principalAsset)],
        ["Repayment due", repayment],
        ["Collateral", collateral],
        ["Term from funding", duration(t.duration)],
        ["Fund before", date(t.deadline)],
        ["Borrower", borrower],
      ],
      "Repayment is not guaranteed. If unpaid at maturity, you can claim the collateral.",
    );
  if (op === "repay") {
    check("maturity" in loan, "Missing repayment deadline.");
    const thirdParty = payer !== borrower;
    const facts: Rows = [
      ["You pay now", repayment],
      ["Repay before", date(loan.maturity)],
      ["Collateral released", collateral],
      ["Lender", lender],
    ];
    if (thirdParty) facts.push(["Borrower you’re paying for", borrower]);
    const release = thirdParty
      ? "You pay the borrower’s debt. Only the borrower gets the collateral."
      : "Your collateral returns to your wallet.";
    return summary(
      thirdParty ? "Repay for another wallet" : "Repay loan",
      facts,
      (plan.fallback
        ? "Pending delivery. USDC stays in custody until the lender restores their USDC account. "
        : "") + release,
    );
  }
  if (op === "claim")
    return summary(
      payer === lender ? "Claim collateral" : "Send collateral to lender",
      [
        ["Collateral to lender", collateral],
        ["Lender", lender],
      ],
      "This permanently settles the loan as defaulted. Only the lender receives the collateral. You pay only the SOL costs.",
    );
  check(op === "cancel" || op === "expire", "Missing transfer details.");
  return summary(
    op === "cancel" ? "Cancel offer" : "Close expired offer",
    [
      ["Return collateral", collateral],
      ["Borrower", borrower],
    ],
    "The offer closes and the collateral returns to the borrower. You pay only the SOL costs.",
  );
}
