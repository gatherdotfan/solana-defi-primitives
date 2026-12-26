import assert from "node:assert/strict";
import { address } from "@solana/kit";
import { DevnetRpc } from "../src/rpc";
import { LOAN } from "../src/loan-wire";
import {
  discover,
  newLoan,
  outstanding,
  planLoan,
  readLoan,
  revalidatePlan,
} from "../src/loan-data";
// Read-only live checks. No keys are loaded and no transaction is signed or submitted.
const origin = process.env.LOAN_WEB_ORIGIN ?? "http://127.0.0.1:4175";
const url = new URL(origin);
assert.equal(url.origin, origin);
assert(
  url.protocol === "http:" &&
    ["localhost", "127.0.0.1", "[::1]"].includes(url.hostname),
  "Use a locally served production build",
);
const nativeFetch = globalThis.fetch;
globalThis.fetch = async (input, init) => {
  await new Promise((r) => setTimeout(r, 400));
  return nativeFetch(input, {
    ...init,
    headers: { ...init?.headers, Origin: origin },
  });
};
const rpc = new DevnetRpc(origin + "/rpc");
// The treasury holds test SOL and test USDC, so all four offers can be simulated.
const payer = address("7UYjvyr5D4yK1Lsbwbee8mDFymchmQpifoWpDJjSFzE5");
await rpc.assertDevnet(LOAN);
for (const side of ["borrower", "lender"] as const)
  for (const coin of [0, 1] as const) {
    const target = await newLoan(rpc, payer, {
      side,
      coin,
      principal: 10000n,
      collateral: 20000n,
      repayment: 11000n,
      duration: 600n,
    });
    const plan = await planLoan(rpc, "create", payer, target);
    await revalidatePlan(rpc, plan, payer);
    const prepared = await rpc.prepare(payer, plan.instructions, 0, LOAN);
    const simulation = await rpc.simulate(prepared.transaction, false);
    assert.equal(simulation.err, null, JSON.stringify(simulation));
    console.log(
      JSON.stringify({ side, coin, units: simulation.unitsConsumed }),
    );
  }
const { loans } = await discover(rpc);
const { loans: mine } = await discover(rpc, payer);
for (const l of [...loans, ...mine].slice(0, 12)) {
  const now = await readLoan(rpc, l.address);
  const { items } = await outstanding(rpc, now.loan, now.custody);
  console.log(
    l.address,
    now.loan.phase,
    items.map((i) => i.op + " " + i.amount).join(", ") || "nothing to send",
  );
}
console.log(loans.length, "open offers,", mine.length, "loans of the payer");
