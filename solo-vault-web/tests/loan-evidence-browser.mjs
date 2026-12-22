// No extension or signer. Live mode is explicitly opt-in and limited to two public RPC methods.
import assert from "node:assert/strict";
import { test } from "node:test";
import { chromium } from "playwright-core";
import { address, getAddressEncoder } from "@solana/kit";
import { createAppServer } from "../server/index.mjs";
import { GENESIS, PROGRAM } from "../src/vault.ts";
import {
  release,
  recordURL,
  sourceURL,
  vaultRelease,
  vaultSourceURL,
  vaultRecordURL,
} from "../src/loan-release.ts";
import { clock } from "../src/loan-evidence.ts";

const loanPin = release,
  loanSource = sourceURL,
  loanRecord = recordURL;
const mode = process.env.LOAN_EVIDENCE_CHECK;
const encode = (k) => getAddressEncoder().encode(address(k));
const account = (data, executable = false, owner = release.loader) => ({
  data: [data.toString("base64"), "base64"],
  owner,
  executable,
  lamports: 1,
});
function fixture(minSlot, release) {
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
test("Verify both programs, navigation, evidence, expiry, failure, independent copy and keyboard/touch", async (t) => {
  assert.ok(!mode || ["plain", "rebuilt", "both"].includes(mode));
  let state = "initial",
    requests = 0,
    live = new Map();
  const server = createAppServer({
    appOrigin: "http://localhost",
    log: () => {},
    index: async () => [
      200,
      {
        meta: {
          scope: [GENESIS, PROGRAM, release.program, "v1"].join("/"),
          finality: "finalized",
          clock: String(Math.floor(Date.now() / 1000)),
          total: 0,
          scanned: 0,
        },
        rows: [],
      },
    ],
    fetchImpl: async (url, opts) => {
      const { method, params, id } = JSON.parse(opts.body);
      requests++;
      if (method === "getGenesisHash" && state === "cluster")
        return Response.json({ jsonrpc: "2.0", id, result: "wrong" });
      if (method === "getGenesisHash" && (!mode || state !== "initial"))
        return Response.json({ jsonrpc: "2.0", id, result: GENESIS });
      if (method !== "getGenesisHash") {
        assert.equal(method, "getMultipleAccounts");
        const pin = params[0][0] === PROGRAM ? vaultRelease : release;
        assert.deepEqual(params[0], [pin.program, pin.data, clock]);
        assert.equal(params[1].commitment, "finalized");
        if (state === "failure") return new Response("", { status: 503 });
        if (!mode || state !== "initial") {
          const result = fixture(params[1].minContextSlot, pin);
          if (state === "changed") {
            const data = Buffer.from(
              live.get(pin.program).value[1].data[0],
              "base64",
            );
            data[13] ^= 1;
            result.value[1].data[0] = data.toString("base64");
          }
          if (state === "expired") {
            const data = Buffer.from(result.value[2].data[0], "base64");
            data.writeBigInt64LE(1n, 32);
            result.value[2].data[0] = data.toString("base64");
          }
          if (state === "wrong") result.value[0].owner = PROGRAM;
          return Response.json({ jsonrpc: "2.0", id, result });
        }
      }
      assert.equal(
        String(url).replace(/\/$/, ""),
        "https://api.devnet.solana.com",
      );
      const response = await fetch(url, opts);
      if (method === "getMultipleAccounts" && response.ok)
        live.set(params[0][0], (await response.clone().json()).result);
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
    await page.goto(base + "/loans");
    await page.locator("#loan-list").waitFor();
    assert.equal(requests, 0);
    assert.equal(await page.locator("#evidence").isVisible(), false);
    assert.deepEqual(await page.locator(".products a").allTextContents(), [
      "Vaults",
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
    await page.locator("#loan-list").waitFor();
    await page.goForward();
    await page.locator("#verify-panel").waitFor();
    assert.equal(loads, 1);
    await page.goto(base + "/verify");
    await page.locator("#verify-panel").waitFor();
    assert.equal(requests, 0);
    for (const vault of [false, true]) {
      state = "initial";
      const release = vault ? vaultRelease : loanPin;
      const sourceURL = vault ? vaultSourceURL : loanSource;
      const recordURL = vault ? vaultRecordURL : loanRecord;
      const name = vault ? "vault" : "loan";
      const repo = page.locator("#verify-" + name + " .verify-title a");
      await repo.waitFor();
      assert.equal(
        await repo.getAttribute("href"),
        "https://github.com/gatherdotfan/solana-defi-primitives/tree/main/solo-" +
          name +
          "/program",
      );
      const rebound = vault ? "vault-" : "";
      const rebuilt = mode === "both" || (!vault && mode === "rebuilt");
      const open = page.locator("#" + rebound + "evidence > summary"),
        copy = page.locator("#" + rebound + "audit-copy"),
        status = page.locator("#" + rebound + "evidence-status");
      if (mobile) await open.tap();
      else await open.press("Enter");
      const expect = async (kind) =>
        page
          .locator("#" + rebound + "evidence-status[data-state=" + kind + "]")
          .waitFor({ timeout: 15000 });
      await expect(rebuilt ? "matched" : !!mode ? "recorded" : "executable");
      await page
        .locator("#" + rebound + "evidence-technical summary")
        .press("Space");
      const facts = await page
        .locator("#" + rebound + "evidence-facts")
        .textContent();
      for (const value of [
        release.source,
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
      else if (!!mode) assert.ok(facts.includes("No rebuild"));
      assert.equal(
        await page.evaluate(
          () => document.documentElement.scrollWidth > innerWidth,
        ),
        false,
      );
      assert.ok(
        (
          await page.locator("#" + rebound + "evidence-authority").textContent()
        ).includes("enabled"),
      );
      for (const url of [sourceURL, recordURL])
        await page
          .locator("#" + rebound + "evidence-links a[href='" + url + "']")
          .waitFor();
      await page.locator("#" + rebound + "evidence-technical summary").click();
      await copy.press("Enter");
      await page
        .locator("#" + rebound + "audit-feedback")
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
        vault ? "destination confinement" : "Rust-to-Lean",
        await status.textContent(),
      ])
        assert.ok(text.includes(value));
      if (vault) {
        assert.ok(!text.includes("Solo Loan"));
        for (const value of [
          "16,560",
          "19,984",
          "3,424",
          release.payloadHash,
        ]) {
          assert.ok(text.includes(value));
          if (value !== "16,560" || rebuilt) assert.ok(facts.includes(value));
        }
        if (mode) assert.ok(facts.includes("All zero"));
      } else assert.ok(!text.includes("Solo Vault"));
      if (mode)
        console.log(
          width,
          await status.textContent(),
          await page.locator("#" + rebound + "evidence-time").textContent(),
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
      await page.locator("#" + rebound + "audit-manual").waitFor();
      assert.equal(
        await page.locator("#" + rebound + "audit-manual").inputValue(),
        text,
      );
      assert.ok(
        await page
          .locator("#" + rebound + "audit-manual")
          .evaluate(
            (t) =>
              document.activeElement === t && t.selectionEnd === t.value.length,
          ),
      );
      for (const [next, expected] of [
        ["failure", "unavailable"],
        ...(mode ? [["changed", "deployment"]] : []),
        ["expired", "expired"],
        ["wrong", "unavailable"],
        ["cluster", "unavailable"],
        ["different", "executable"],
      ]) {
        state = next;
        await page.locator("#" + rebound + "evidence-check").click();
        await page.waitForFunction(
          (prefix) =>
            !document.getElementById(prefix + "evidence-check").disabled,
          rebound,
        );
        assert.equal(
          await status.getAttribute("data-state"),
          expected,
          name + " " + next + " " + (await status.textContent()),
        );
        await expect(expected);
        assert.equal(
          await page.locator("#" + rebound + "audit-manual").isVisible(),
          false,
        );
        if (next === "failure")
          assert.ok(
            !(
              await page.locator("#" + rebound + "evidence-facts").textContent()
            ).includes(release.authority),
          );
      }
      if (vault) {
        await page.clock.fastForward(121000);
        await expect("expired");
      }
      await open.click();
      await page.evaluate(() => (window.blocked = false));
    }
    assert.equal(loads, 2);
    assert.deepEqual(errors, []);
    await page.close();
  }
});
