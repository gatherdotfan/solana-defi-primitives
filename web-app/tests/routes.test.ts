import { test } from "node:test";
import assert from "node:assert/strict";
import { parseRoute } from "../src/routes";
import { reviewCosts, sol } from "../src/display";
import { LOAN } from "../src/loan-wire";

test("direct links open their page and reject invalid paths", () => {
  const route = (path: string) => parseRoute(new URL(path, "http://localhost"));
  assert.deepEqual(route("/"), { page: "home" });
  assert.deepEqual(route("/?from=link"), { page: "home" });
  assert.deepEqual(route("/verify"), { page: "verify" });
  assert.deepEqual(route("/verify/"), { page: "verify" });
  assert.deepEqual(route("/terms"), { page: "terms" });
  assert.deepEqual(route("/loans/new"), { page: "newLoan" });
  // Offers for one wallet no longer exist. Old links open the public list.
  for (const path of ["/loans/offers", "/loans/offers/"])
    assert.deepEqual(route(path), { page: "loans" });
  assert.deepEqual(route("/loans/mine"), { page: "myLoans" });
  assert.deepEqual(route("/loans/" + LOAN), {
    page: "loan",
    address: LOAN,
  });
  assert.deepEqual(route("/loans"), { page: "loans" });
  assert.deepEqual(route("/loans/?wallet=" + LOAN), { page: "loans" });
  for (const path of [
    "/verify/invalid",
    "/loans/invalid",
    "/loans/" + LOAN + "/new",
    // Pages of an earlier version of this site.
    "/vaults",
    "/vaults/new",
    "/vaults/" + LOAN,
    "/other",
  ])
    assert.equal(route(path).page, "missing");
});
test("display preserves lamports and never counts a missing fee as zero", () => {
  assert.equal(sol(0n), "0 SOL");
  assert.equal(sol(10000000000n), "10 SOL");
  assert.equal(sol(10000000001n), "10.000000001 SOL");
  assert.deepEqual(reviewCosts(10n, 5000), [
    ["Estimated network fee", "0.000005 SOL"],
    ["Estimated SOL debit", "0.00000501 SOL"],
  ]);
  assert.equal(reviewCosts(10n, null).length, 1);
  assert.match(reviewCosts(10n)[0][1], /Unavailable/);
  assert.throws(() => reviewCosts(10n, Number.MAX_SAFE_INTEGER + 1));
});
