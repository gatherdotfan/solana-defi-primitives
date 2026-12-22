import assert from "node:assert/strict";
import { mkdirSync, writeFileSync } from "node:fs";
import { address } from "@solana/kit";
import { DevnetRpc } from "../src/rpc";
import { SYSTEM } from "../src/vault";
import { LOAN } from "../src/loan-wire";
import {
  newLoan,
  planLoan,
  revalidatePlan,
  chainTime,
  readLoan,
  originalTerms,
  discover,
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
  await new Promise((r) => setTimeout(r, 1100));
  return nativeFetch(input, {
    ...init,
    headers: { ...init?.headers, Origin: origin },
  });
};
const rpc = new DevnetRpc(origin + "/rpc");
const payer = address("7WUn1YVXkBmsG1wBg2zpbVRCEqKfLVQXqvKRgtNA7oqq");
await rpc.assertDevnet(LOAN);
const results = [];
for (const pt of [0, 1] as const)
  for (const ct of [0, 1] as const) {
    const target = await newLoan(rpc, payer, {
      principalAsset: pt,
      collateralAsset: ct,
      principal: 10000n,
      collateral: 20000n,
      repayment: 11000n,
      deadline: (await chainTime(rpc)) + 3600n,
      duration: 600n,
      allowed: SYSTEM,
    });
    const plan = await planLoan(rpc, "create", payer, target);
    await revalidatePlan(rpc, plan, payer);
    const prepared = await rpc.prepare(payer, plan.instructions, 0, LOAN);
    const simulation = await rpc.simulate(prepared.transaction, false);
    assert.equal(simulation.err, null, JSON.stringify(simulation));
    results.push({
      principal: pt,
      collateral: ct,
      loan: target.address,
      instructions: plan.instructions.length,
      units: simulation.unitsConsumed,
      simulationPassed: true,
    });
    console.log(JSON.stringify(results.at(-1)));
  }
const receipt = await readLoan(
  rpc,
  address("77Bm2WN7FruonASwCTSVKMeFwVVvXobnZeuNb7uW6ghT"),
);
const history = await originalTerms(rpc, receipt.loan);
assert(history);
assert.equal(history.terms.id, receipt.loan.id);
const publicOffers = await discover(rpc);
mkdirSync("artifacts", { recursive: true });
writeFileSync(
  "artifacts/live-readonly.json",
  JSON.stringify(
    {
      passed: true,
      cluster: "devnet",
      unsignedSimulations: results,
      receipt: receipt.loan.address,
      historySignature: history.signature,
      publicOffers: publicOffers.loans.length,
      transactionsSubmitted: 0,
    },
    null,
    2,
  ),
);
console.log(
  "PASS live public-RPC client simulations and receipt history; no signing or submission",
);
