// No extension or signer. Live mode is explicitly opt-in and limited to two public RPC methods:
// LOAN_EVIDENCE_CHECK=plain for a normal build, rebuilt for "vite build --mode program-evidence",
// which rebuilds the pinned program. BROWSER_DIST names another build folder.
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { existsSync, readFileSync } from "node:fs";
import { resolve } from "node:path";
import { test } from "node:test";
import { chromium } from "playwright-core";
import { address, getAddressEncoder } from "@solana/kit";
import { createAppServer } from "../server/index.mjs";
import { GENESIS, SYSTEM } from "../src/solana.ts";
import { loanRecordURL, loanSourceURL, release } from "../src/loan-release.ts";
import { clock } from "../src/loan-evidence.ts";

// The loan pins cover every byte, so with the built program at hand even the simulated
// network can show the state of a matching release.
const built = new URL(
  "../../solo-loan/program/target/deploy/solo_loan.so",
  import.meta.url,
);
const elf = existsSync(built) ? readFileSync(built) : undefined;
const known =
  elf &&
  createHash("sha256").update(elf).digest("hex") === release.sha256 &&
  elf.length === release.allocation;
const mode = process.env.LOAN_EVIDENCE_CHECK;
const encode = (k) => getAddressEncoder().encode(address(k));
const account = (data, executable = false, owner = release.loader) => ({
  data: [data.toString("base64"), "base64"],
  owner,
  executable,
  lamports: 1,
});
function fixture(minSlot) {
  const p = Buffer.alloc(36),
    d = Buffer.alloc(45 + release.allocation),
    c = Buffer.alloc(40);
  const slot = Math.max(minSlot, release.deployed + 500);
  p.writeUInt32LE(2);
  p.set(encode(release.data), 4);
  d.writeUInt32LE(3);
  d.writeBigUInt64LE(BigInt(release.deployed), 4);
  d[12] = 1;
  d.set(encode(release.authority), 13);
  if (known) d.set(elf, 45);
  c.writeBigUInt64LE(BigInt(slot));
  c.writeBigInt64LE(BigInt(Math.floor(Date.now() / 1000)), 32);
  return {
    context: { slot },
    value: [
      account(p, true),
      account(d),
      account(c, false, "Sysvar1111111111111111111111111111111111111"),
    ],
  };
}
test("Verify the program, navigation, evidence, expiry, failure, independent copy and keyboard/touch", async (t) => {
  assert.ok(!mode || ["plain", "rebuilt"].includes(mode));
  if (!known)
    t.diagnostic(
      "No built loan program found. The matching state is not covered.",
    );
  let state = "initial",
    requests = 0,
    live;
  const server = createAppServer({
    appOrigin: "http://localhost",
    ...(process.env.BROWSER_DIST
      ? { dist: resolve(process.env.BROWSER_DIST) }
      : {}),
    log: () => {},
    fetchImpl: async (url, opts) => {
      const { method, params, id } = JSON.parse(opts.body);
      requests++;
      if (method === "getGenesisHash" && state === "cluster")
        return Response.json({ jsonrpc: "2.0", id, result: "wrong" });
      if (method === "getGenesisHash" && (!mode || state !== "initial"))
        return Response.json({ jsonrpc: "2.0", id, result: GENESIS });
      if (method !== "getGenesisHash") {
        assert.equal(method, "getMultipleAccounts");
        assert.deepEqual(params[0], [release.program, release.data, clock]);
        assert.equal(params[1].commitment, "finalized");
        if (state === "failure") return new Response("", { status: 503 });
        if (!mode || state !== "initial") {
          const result = fixture(params[1].minContextSlot);
          if (state === "changed") {
            const data = Buffer.from(live.value[1].data[0], "base64");
            data[13] ^= 1;
            result.value[1].data[0] = data.toString("base64");
          }
          if (state === "expired") {
            const data = Buffer.from(result.value[2].data[0], "base64");
            data.writeBigInt64LE(1n, 32);
            result.value[2].data[0] = data.toString("base64");
          }
          if (state === "wrong") result.value[0].owner = SYSTEM;
          if (state === "initial") live = result;
          return Response.json({ jsonrpc: "2.0", id, result });
        }
      }
      assert.equal(
        String(url).replace(/\/$/, ""),
        "https://api.devnet.solana.com",
      );
      const response = await fetch(url, opts);
      if (method === "getMultipleAccounts" && response.ok)
        live = (await response.clone().json()).result;
      return response;
    },
  });
  await new Promise((resolve) => server.listen(0, "127.0.0.1", resolve));
  t.after(() => server.close());
  const base = "http://127.0.0.1:" + server.address().port;
  server.prependListener("request", (req) => {
    if (req.headers.host === new URL(base).host) req.headers.host = "localhost";
    if (req.headers.origin === base) req.headers.origin = "http://localhost";
  });
  const browser = await chromium.launch({
    channel: process.env.CHROME_CHANNEL || "chrome",
  });
  t.after(() => browser.close());
  for (const width of [1280, 375]) {
    const mobile = width === 375;
    const page = await browser.newPage({
      viewport: { width, height: 840 },
      hasTouch: mobile,
    });
    await page.clock.install();
    await page.addInitScript(() => {
      Object.defineProperty(navigator, "clipboard", {
        value: {
          writeText: async (text) => {
            if (window.blocked) throw Error();
            window.copied = text;
          },
        },
      });
    });
    const errors = [];
    page.on("pageerror", (e) => errors.push(e.message));
    let loads = 0;
    page.on("request", (r) => {
      if (r.resourceType() === "document") loads++;
    });
    state = "initial";
    requests = 0;
    await page.goto(base);
    await page.locator("#home-panel").waitFor();
    assert.equal(requests, 0);
    assert.equal(await page.locator("#evidence").isVisible(), false);
    assert.deepEqual(await page.locator(".products a").allTextContents(), [
      "Loans",
      "Verify",
    ]);
    const verify = page.locator("#verify-link");
    if (mobile) await verify.tap();
    else await verify.press("Enter");
    await page.locator('#verify-link[aria-current="page"]').waitFor();
    assert.equal(page.url(), base + "/verify");
    assert.equal(
      await page.evaluate(() => document.activeElement.id),
      "page-title",
    );
    await page.goBack();
    await page.locator("#home-panel").waitFor();
    await page.goForward();
    await page.locator("#verify-panel").waitFor();
    assert.equal(loads, 1);
    await page.goto(base + "/verify");
    await page.locator("#verify-panel").waitFor();
    assert.equal(requests, 0);
    const heading = page.locator("#verify-loan .verify-title");
    await heading.waitFor();
    assert.equal(
      await heading.locator("a").getAttribute("href"),
      "https://github.com/gatherdotfan/solana-defi-primitives/tree/main/solo-loan/program",
    );
    const rebuilt = mode === "rebuilt";
    const matches = !!mode || known;
    const open = page.locator("#evidence > summary"),
      copy = page.locator("#audit-copy"),
      status = page.locator("#evidence-status");
    if (mobile) await open.tap();
    else await open.press("Enter");
    const expect = async (kind) =>
      page
        .locator("#evidence-status[data-state=" + kind + "]")
        .waitFor({ timeout: 15000 });
    await expect(rebuilt ? "matched" : matches ? "recorded" : "executable");
    await page.locator("#evidence-technical summary").press("Space");
    const facts = await page.locator("#evidence-facts").textContent();
    for (const value of [
      release.source,
      release.programTree,
      release.sha256,
      release.deployed,
      release.authority,
      release.program,
      release.data,
      release.tools,
      release.lock,
    ])
      assert.ok(facts.includes(String(value)));
    if (rebuilt) assert.equal(facts.split(release.sha256).length, 4);
    else assert.ok(facts.includes("No rebuild in this app"));
    // Without a rebuild the page must never claim that the source was reproduced.
    if (!rebuilt) assert.ok(!/our rebuild/.test(await status.textContent()));
    assert.equal(
      await page.evaluate(
        () => document.documentElement.scrollWidth > innerWidth,
      ),
      false,
    );
    assert.ok(
      (await page.locator("#evidence-authority").textContent()).includes(
        "enabled",
      ),
    );
    const links = await page
      .locator("#evidence-links a")
      .evaluateAll((all) => all.map((a) => a.href));
    assert.equal(links.length, 5);
    for (const url of [loanSourceURL, loanRecordURL])
      assert.ok(links.includes(url), url);
    await page.locator("#evidence-technical summary").click();
    await copy.press("Enter");
    await page
      .locator("#audit-feedback")
      .getByText("Audit request copied.")
      .waitFor();
    const text = await page.evaluate(() => window.copied);
    for (const value of [
      release.authority,
      release.sha256,
      release.source,
      release.command,
      release.lock,
      GENESIS,
      release.program,
      release.data,
      "Never ask",
      "Do not execute",
      "Do not review that one instead",
      "34,453 bytes",
      await status.textContent(),
    ])
      assert.ok(text.includes(value));
    if (mode)
      console.log(
        width,
        await status.textContent(),
        await page.locator("#evidence-time").textContent(),
      );
    if (process.env.EVIDENCE_SHOTS) {
      await page.evaluate(() => window.scrollTo(0, 0));
      await page.screenshot({
        fullPage: true,
        path:
          process.env.EVIDENCE_SHOTS +
          "/verify-" +
          release.directory +
          "-" +
          width +
          ".png",
      });
    }
    await page.evaluate(() => (window.blocked = true));
    await copy.click();
    await page.locator("#audit-manual").waitFor();
    assert.equal(await page.locator("#audit-manual").inputValue(), text);
    assert.ok(
      await page
        .locator("#audit-manual")
        .evaluate(
          (t) =>
            document.activeElement === t && t.selectionEnd === t.value.length,
        ),
    );
    for (const [next, expected] of [
      ["failure", "unavailable"],
      ...(matches ? [["changed", "deployment"]] : []),
      ["expired", "expired"],
      ["wrong", "unavailable"],
      ["cluster", "unavailable"],
      ["different", known ? (rebuilt ? "matched" : "recorded") : "executable"],
    ]) {
      state = next;
      await page.locator("#evidence-check").click();
      await page.waitForFunction(
        () => !document.getElementById("evidence-check").disabled,
      );
      assert.equal(
        await status.getAttribute("data-state"),
        expected,
        next + " " + (await status.textContent()),
      );
      await expect(expected);
      assert.equal(await page.locator("#audit-manual").isVisible(), false);
      if (next === "failure")
        assert.ok(
          !(await page.locator("#evidence-facts").textContent()).includes(
            release.authority,
          ),
        );
    }
    // An open check grows old by itself.
    await page.clock.fastForward(121000);
    await expect("expired");
    await open.click();
    assert.equal(loads, 2);
    assert.deepEqual(errors, []);
    await page.close();
  }
});
