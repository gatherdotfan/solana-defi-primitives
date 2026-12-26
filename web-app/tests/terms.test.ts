import { test } from "node:test";
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import type { Op } from "../src/loan-data";
import { mustAgree, TERMS_VERSION } from "../src/terms";

const page = readFileSync(new URL("../index.html", import.meta.url), "utf8");
const terms = /<section id="terms-panel"[\s\S]*?<\/section>/.exec(page)![0];

test("a changed text of the terms needs a new date, so that users are asked again", () => {
  assert(terms.includes(`datetime="${TERMS_VERSION}"`));
  const text = terms
    .replace(/<[^>]*>/g, " ")
    .replace(/\s+/g, " ")
    .trim();
  // After a change: set a new date in index.html and src/terms.ts, then update both values.
  assert.deepEqual(
    [TERMS_VERSION, createHash("sha256").update(text).digest("hex")],
    [
      "2026-12-26",
      "2bde74165cfe96019f6629c625ac744119c9ff5c102eb1c6715d42c106005e90",
    ],
  );
});

test("terms are asked for before an offer or a loan, never before the end of one", () => {
  const ops: Op[] = [
    "create",
    "accept",
    "cancel",
    "repay",
    "claim",
    "payUsdc",
    "paySol",
    "refund",
    "finish",
  ];
  for (const op of ops) {
    assert.equal(mustAgree(TERMS_VERSION, op), false);
    for (const agreed of [null, "2026-01-01"])
      assert.equal(mustAgree(agreed, op), op === "create" || op === "accept");
  }
});
