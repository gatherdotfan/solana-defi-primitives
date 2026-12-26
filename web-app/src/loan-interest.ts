import { MAX_U64 } from "./solana";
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

// Offers made outside this app can hold any amounts. Two decimals, for display only.
export function impliedRate(principal: bigint, repayment: bigint) {
  if (!principal) return undefined;
  const difference = repayment - principal;
  const size = difference < 0n ? -difference : difference;
  const bps = (size * 10000n + principal / 2n) / principal;
  const exact = bps * principal === size * 10000n;
  return (
    (exact ? "" : "≈ ") + (difference < 0n && bps ? "−" : "") + formatRate(bps)
  );
}
