import { MAX_U64 } from "./vault";
import { check } from "./loan-wire";

// The rate is a creation input only. Loan instructions store the exact total.
export function parseRate(input: string): bigint {
  check(
    input.length <= 25 && /^\d+(?:\.\d{1,2})?$/.test(input),
    "Enter 0 or a positive percentage with up to two decimal places.",
  );
  const [whole, fraction = ""] = input.split(".");
  return BigInt(whole + fraction.padEnd(2, "0"));
}

export function formatRate(bps: bigint) {
  const decimals = String(bps % 100n)
    .padStart(2, "0")
    .replace(/0+$/, "");
  return String(bps / 100n) + (decimals ? "." + decimals : "") + "%";
}

export function repaymentFor(principal: bigint, bps: bigint) {
  check(principal > 0n && bps >= 0n, "Invalid principal or interest rate.");
  const interest = (principal * bps + 9999n) / 10000n;
  const repayment = principal + interest;
  check(
    repayment <= MAX_U64,
    "Total repayment is too large. Reduce the amount or interest rate.",
  );
  return { interest, repayment };
}
