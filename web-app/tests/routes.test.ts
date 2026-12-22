import { test } from "node:test";
import assert from "node:assert/strict";
import { parseRoute } from "../src/routes";
import { available, decimal, reviewCosts } from "../src/display";
import { PROGRAM } from "../src/vault";

test("direct links keep public lookup separate from signing and reject invalid paths", () => {
  const route = (path: string) => parseRoute(new URL(path, "http://localhost"));
  assert.deepEqual(route("/"), { page: "home" });
  assert.deepEqual(route("/?from=link"), { page: "home" });
  assert.deepEqual(route("/vaults"), { page: "list" });
  assert.deepEqual(route("/vaults/"), { page: "list" });
  assert.deepEqual(route("/vaults?wallet=" + PROGRAM), {
    page: "list",
    wallet: PROGRAM,
  });
  assert.deepEqual(route("/?wallet=" + PROGRAM), {
    page: "list",
    wallet: PROGRAM,
  });
  assert.deepEqual(route("/verify"), { page: "verify" });
  assert.deepEqual(route("/verify/"), { page: "verify" });
  assert.deepEqual(route("/loans/new"), { page: "newLoan" });
  assert.deepEqual(route("/loans/offers"), { page: "loanOffers" });
  assert.deepEqual(route("/loans/mine"), { page: "myLoans" });
  assert.deepEqual(route("/loans/" + PROGRAM), {
    page: "loan",
    address: PROGRAM,
  });
  assert.deepEqual(route("/loans"), { page: "loans" });
  assert.deepEqual(route("/loans/?wallet=" + PROGRAM), { page: "loans" });
  assert.deepEqual(route("/vaults/new/"), { page: "create" });
  assert.deepEqual(route("/vaults/" + PROGRAM), {
    page: "details",
    address: PROGRAM,
  });
  for (const path of [
    "/?wallet=",
    "/?wallet=invalid",
    "/vaults?wallet=invalid",
    "/verify/invalid",
    "/loans/invalid",
    "/vaults/nope",
    "/vaults/" + PROGRAM + "/new",
    "/other",
  ])
    assert.equal(route(path).page, "missing");
});
test("display preserves lamports and never counts a missing fee as zero", () => {
  assert.equal(decimal(0n), "0");
  assert.equal(decimal(10000000000n), "10");
  assert.equal(decimal(10000000001n), "10.000000001");
  assert.equal(available(500n, 600n), 0n);
  assert.deepEqual(reviewCosts(10n, 5000), [
    ["Estimated network fee", "0.000005 SOL"],
    ["Estimated wallet total", "0.00000501 SOL"],
  ]);
  assert.equal(reviewCosts(10n, null).length, 1);
  assert.match(reviewCosts(10n)[0][1], /Unavailable/);
  assert.throws(() => reviewCosts(10n, Number.MAX_SAFE_INTEGER + 1));
});
