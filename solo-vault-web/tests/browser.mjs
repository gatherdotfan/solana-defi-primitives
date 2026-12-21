// Production HTML, CSP and routing with an in-process RPC fixture.
// Wallet doubles only fill signature slots with dummy bytes. No keys or live RPC.
import assert from "node:assert/strict";
import { test } from "node:test";
import { mkdir } from "node:fs/promises";
import { chromium } from "playwright-core";
import axe from "axe-core";
import {
  getAddressDecoder,
  getAddressEncoder,
  getTransactionDecoder,
  getSignatureFromTransaction,
  getCompiledTransactionMessageDecoder,
} from "@solana/kit";
import { createAppServer } from "../server/index.mjs";
import { deriveVault, PROGRAM, GENESIS, SYSTEM } from "../src/vault.ts";

const [primary, backup, recipient, other] = [17, 35, 69, 105].map((n) =>
  getAddressDecoder().decode(new Uint8Array(32).fill(n)),
);
const reserve = 625725;
async function fixtureVault(id, p, b, r, amount) {
  const [pubkey, bump] = await deriveVault(r, id);
  const bytes = Buffer.alloc(115);
  bytes.write("SOLOVLT1");
  bytes[8] = 1;
  bytes[9] = Number(!!b);
  for (const [key, offset] of [
    [r, 10],
    [p, 42],
    [b, 74],
  ])
    if (key) bytes.set(getAddressEncoder().encode(key), offset);
  bytes.writeBigUInt64LE(id, 106);
  bytes[114] = bump;
  return {
    pubkey,
    account: {
      owner: PROGRAM,
      executable: false,
      lamports: amount + reserve,
      data: [bytes.toString("base64"), "base64"],
    },
    roles: { 10: r, 42: p, 74: b },
  };
}
function providers(keys) {
  window.addEventListener("wallet-standard:app-ready", ({ detail }) => {
    window.approvals = [];
    window.connectionRequests = [];
    keys.forEach(([name, address], i) => {
      const account = {
        address,
        chains: ["solana:devnet"],
        features: ["solana:signTransaction"],
      };
      const wallet = {
        name,
        accounts: sessionStorage.getItem("mock-connect") ? [] : [account],
        features: {
          "standard:connect": {
            connect: async (options) => {
              window.connectionRequests.push({
                name,
                silent: options?.silent === true,
              });
              if (sessionStorage.getItem("mock-connect") === "locked")
                throw new Error("Wallet locked");
              wallet.accounts = [account];
              return { accounts: wallet.accounts };
            },
          },
          "standard:events": {
            on: (_, notify) => {
              if (i === 0)
                window.switchWallet = (address) => {
                  wallet.accounts = address ? [{ ...account, address }] : [];
                  notify({ accounts: wallet.accounts });
                };
              return () => {};
            },
          },
          "solana:signTransaction": {
            supportedTransactionVersions: [0],
            signTransaction: async ({ transaction }) => {
              window.approvals.push(name);
              const slot = window.signatureSlot ?? 0;
              transaction.fill(i + 1, 1 + slot * 64, 65 + slot * 64);
              window.signatureSlot = (slot + 1) % transaction[0];
              return [{ signedTransaction: transaction }];
            },
          },
        },
      };
      detail.register(wallet);
    });
  });
}
const dimensions = { width: 1200, height: 800 },
  mobile = { width: 390, height: 844 };
test("Vault browser journey with simulated wallets and network", async (t) => {
  const records = await Promise.all([
    fixtureVault(1n, primary, backup, recipient, 1250000000),
    fixtureVault(2n, backup, primary, other, 450000000),
    fixtureVault(3n, other, null, primary, 10000000),
  ]);
  const [first] = records;
  let failList = false,
    failDetail = false,
    slow = false,
    sends = 0,
    failPoll = false;
  const errors = [];
  const server = createAppServer({
    appOrigin: "http://localhost",
    log: () => {},
    rateLimit: 1000,
    fetchImpl: async (_, init) => {
      const { method, params, id } = JSON.parse(init.body);
      let result;
      switch (method) {
        case "getGenesisHash":
          result = GENESIS;
          break;
        case "getAccountInfo":
          if (failDetail && params[0] === first.pubkey)
            return new Response("", { status: 503 });
          result = {
            value:
              params[0] === PROGRAM
                ? { executable: true }
                : (records.find((v) => v.pubkey === params[0])?.account ??
                  null),
          };
          break;
        case "getMinimumBalanceForRentExemption":
          result = reserve;
          break;
        case "getProgramAccounts": {
          const { offset, bytes } = params[1].filters[1].memcmp;
          if (failList) return new Response("", { status: 503 });
          if (slow && bytes === primary)
            await new Promise((r) => setTimeout(r, 700));
          result = records.filter((v) => v.roles[offset] === bytes);
          break;
        }
        case "getMultipleAccounts":
          result = { value: [null, null] };
          break;
        case "getLatestBlockhash":
          result = { value: { blockhash: SYSTEM, lastValidBlockHeight: 200 } };
          break;
        case "getBlockHeight":
          result = 100;
          break;
        case "simulateTransaction":
          result = {
            value: {
              err: null,
              logs: [],
              fee: Buffer.from(params[0], "base64")[0] * 5000,
            },
          };
          break;
        case "sendTransaction": {
          sends++;
          const tx = getTransactionDecoder().decode(
            Buffer.from(params[0], "base64"),
          );
          const msg = getCompiledTransactionMessageDecoder().decode(
            tx.messageBytes,
          );
          const [ix, create] = msg.instructions;
          const amount = Number(
            Buffer.from(ix.data).readBigUInt64LE(
              create || ix.data.length === 12 ? 4 : 1,
            ),
          );
          if (create) {
            const vault = await fixtureVault(
              Buffer.from(create.data).readBigUInt64LE(1),
              primary,
              backup,
              recipient,
              amount - reserve,
            );
            records.push(vault);
          } else {
            const target = records.find((v) =>
              msg.staticAccounts.includes(v.pubkey),
            );
            target.account.lamports += ix.data.length === 12 ? amount : -amount;
          }
          result = getSignatureFromTransaction(tx);
          break;
        }
        case "getSignatureStatuses":
          if (failPoll) return new Response("", { status: 503 });
          result = { value: [{ confirmationStatus: "confirmed", err: null }] };
          break;
        default:
          errors.push(method);
          throw Error(method);
      }
      return Response.json({ jsonrpc: "2.0", id, result });
    },
  });
  // Set Host and Origin to the loopback test origin for the proxy checks.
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
  const context = await browser.newContext({ viewport: dimensions });
  await context.addInitScript(providers, [
    ["Phantom", primary],
    ["Solflare", backup],
    ["Backpack", recipient],
  ]);
  const p = await context.newPage();
  p.on("pageerror", (error) => errors.push(error.message));
  p.setDefaultTimeout(5000);
  const visible = (selector) =>
    p.locator(selector).first().waitFor({ state: "visible" });
  const text = (selector) => p.locator(selector).innerText();
  const click = (selector) => p.locator(selector).click();
  const expectText = async (selector, value) =>
    p
      .locator(selector)
      .filter({ hasText: value })
      .first()
      .waitFor({ state: "visible" });
  const shot = async (name, scan = true) => {
    await p.evaluate(() => document.fonts.ready);
    assert(
      await p.evaluate(
        () => document.documentElement.scrollWidth <= innerWidth,
      ),
      "Overflow: " + name,
    );
    if (process.env.VAULT_SCREENSHOTS) {
      await mkdir(process.env.VAULT_SCREENSHOTS, { recursive: true });
      const viewport = p.viewportSize();
      if (!name.includes("review")) {
        await p.evaluate(() => window.scrollTo(0, 0));
        const height = await p.evaluate(
          () => document.documentElement.scrollHeight,
        );
        if (height > viewport.height)
          await p.setViewportSize({ ...viewport, height });
      }
      await p.screenshot({
        path: process.env.VAULT_SCREENSHOTS + "/" + name + ".png",
        animations: "disabled",
      });
      await p.setViewportSize(viewport);
    }
    if (scan) {
      await p.evaluate(axe.source);
      const violations = await p.evaluate(async () =>
        (
          await window.axe.run(document, {
            runOnly: {
              type: "tag",
              values: ["wcag2a", "wcag2aa", "wcag21a", "wcag21aa"],
            },
          })
        ).violations.map((v) => [v.id, v.nodes.map((n) => n.target)]),
      );
      assert.deepEqual(
        violations,
        [],
        name + " accessibility: " + JSON.stringify(violations),
      );
    }
  };
  const connect = async () => {
    await click("#wallet-open");
    await click(".wallet-phantom");
    await visible("#view-context, #vault-info, #primary-address code");
  };
  const row = 'a[href="/vaults/' + first.pubkey + '"].vault-row';
  const publicPageRequests = [];
  p.on("request", (request) => {
    if (
      ["/", "/loans"].includes(new URL(p.url()).pathname) &&
      new URL(request.url()).pathname === "/rpc"
    )
      publicPageRequests.push(request.method());
  });
  await p.goto(base);
  await visible("#home-panel");
  assert.equal(
    await p
      .getByRole("heading", {
        level: 1,
        name: "DeFi made simple. For everyone.",
      })
      .count(),
    1,
  );
  await expectText(".loan-preview", "Coming soon");
  await expectText("#open-vaults", "devnet");
  assert.equal(await p.locator("main :is(form,input):visible").count(), 0);
  assert(!(await p.isVisible("#list-panel")));
  assert(!(await p.isVisible("#new")));
  await shot("home");
  await p.setViewportSize(mobile);
  await shot("mobile-home");
  await p.setViewportSize({ width: 320, height: 680 });
  await shot("narrow-home");
  await p.setViewportSize({ width: 768, height: 900 });
  await shot("tablet-home");
  await p.setViewportSize(dimensions);
  await click("#open-vaults");
  await visible("#discover");
  assert.equal(new URL(p.url()).pathname, "/vaults");
  await p.reload();
  await visible("#discover");
  await click("#home-link");
  await visible("#home-panel");
  await p.keyboard.press("Tab");
  assert.equal(
    await p.evaluate(() => document.activeElement.id),
    "open-vaults",
  );
  await p.keyboard.press("Tab");
  await p.keyboard.press("Enter");
  await visible("#loans-panel");
  assert.equal(new URL(p.url()).pathname, "/loans");
  await p.goBack();
  await visible("#home-panel");
  await p.goForward();
  await visible("#loans-panel");
  await p.goto(base + "/loans");
  await visible("#loans-panel");
  await p.reload();
  await expectText("#loan-status", "Coming soon");
  assert.equal(await p.getByRole("heading", { level: 1 }).innerText(), "Loans");
  assert.equal(await text("#wallet-open"), "Connect wallet");
  assert.equal(
    await p.locator("main :is(form,button,input,a):visible").count(),
    0,
  );
  await shot("loans");
  await p.setViewportSize(mobile);
  await shot("mobile-loans");
  await p.setViewportSize({ width: 768, height: 900 });
  await shot("tablet-loans");
  await p.setViewportSize({ width: 320, height: 680 });
  await shot("narrow-loans", false);
  await visible("#vault-link");
  await visible("#loans-link");
  await click("#vault-link");
  await visible("#discover");
  await p.goBack();
  await visible("#loans-panel");
  await p.goForward();
  await visible("#discover");
  await p.setViewportSize(dimensions);
  await connect();
  await visible(row);
  await click("#home-link");
  await visible("#home-panel");
  assert.equal(await p.inputValue("#account"), primary);
  await click("#loans-link");
  await visible("#loans-panel");
  assert.equal(await p.inputValue("#account"), primary);
  await click("#wallet-open");
  await click(".wallet-solflare");
  await click("#wallet-open");
  await p.selectOption("#account", backup);
  assert.equal(await p.inputValue("#account"), backup);
  assert.equal(new URL(p.url()).pathname, "/loans");
  assert.deepEqual(await p.evaluate(() => window.approvals), []);
  assert.deepEqual(publicPageRequests, []);
  await p.reload();
  await p.waitForFunction(
    (key) => document.querySelector("#account").value === key,
    backup,
  );
  assert.deepEqual(await p.evaluate(() => window.connectionRequests), []);
  assert.deepEqual(await p.evaluate(() => window.approvals), []);
  assert.equal(new URL(p.url()).pathname, "/loans");
  await click("#wallet-open");
  await click(".wallet-phantom");
  await click("#vault-link");
  await expectText("#view-wallet", backup);
  await expectText(row + " .role", "Backup");
  await click("#wallet-open");
  await p.selectOption("#account", primary);
  await expectText(row + " .role", "Primary");

  // Old public bookmarks keep their address and never select a signer.
  await p.goto(base + "/?wallet=" + primary);
  await visible(row);
  assert.equal(p.url(), base + "/vaults?wallet=" + primary);
  await expectText("#view-label", "read only");
  await click("#exit-view");
  assert.equal(p.url(), base + "/vaults");

  // Disconnect is persistent, even while the provider still exposes accounts.
  await click("#wallet-open");
  await click("#disconnect");
  // Start the single-wallet Vault journey with a fresh document.
  await p.goto(base + "/vaults");
  await visible("#discover");
  assert(!(await p.isVisible("#setup")));
  await shot("01-vaults-disconnected");
  await p.setViewportSize(mobile);
  await shot("mobile-vaults-disconnected");
  await p.setViewportSize({ width: 320, height: 680 });
  await shot("narrow-vaults-disconnected", false);
  await p.setViewportSize(dimensions);
  await p.keyboard.press("Tab");
  assert.equal(
    await p.evaluate(() => document.activeElement.className),
    "brand",
  );
  await p.keyboard.press("Tab");
  assert.equal(await p.evaluate(() => document.activeElement.id), "vault-link");
  await p.keyboard.press("Tab");
  assert.equal(await p.evaluate(() => document.activeElement.id), "loans-link");
  await p.keyboard.press("Enter");
  await visible("#loans-panel");
  assert.equal(await p.evaluate(() => document.activeElement.id), "page-title");
  await visible('#loans-link[aria-current="page"]');
  await p.keyboard.press("Shift+Tab");
  assert.equal(
    await p.evaluate(() => document.activeElement.id),
    "wallet-open",
  );
  await p.keyboard.press("Shift+Tab");
  await p.keyboard.press("Shift+Tab");
  await p.keyboard.press("Enter");
  await visible("#discover");
  await p.keyboard.press("Tab");
  assert.equal(await p.evaluate(() => document.activeElement.id), "new");
  await p.keyboard.press("Enter");
  await visible("#setup");
  assert.equal(new URL(p.url()).pathname, "/vaults/new");
  assert.equal(await p.evaluate(() => document.activeElement.id), "page-title");
  await p.reload();
  await visible("#setup");
  await p.goBack();
  await visible("#discover");
  await p.goForward();
  await visible("#setup");
  await click("#back");
  await click("#discover");
  await shot("02-providers");
  await p.keyboard.press("Escape");
  await click("#lookup summary");
  await p.fill("#list-address", primary);
  await click("#find");
  await visible(row);
  assert.equal(p.url(), base + "/vaults?wallet=" + primary);
  await expectText("#view-label", "read only");
  assert.equal(await text("#wallet-open"), "Connect wallet");
  await click("#exit-view");
  slow = true;
  await connect();
  await expectText("#list-status", "Finding");
  await shot("loading", false);
  await p.evaluate((key) => window.switchWallet(key), SYSTEM);
  await expectText("#list-status", "No vaults");
  await p.waitForTimeout(800);
  assert.equal(await p.locator(".vault-row").count(), 0);
  await shot("empty", false);
  slow = false;
  failList = true;
  await p.evaluate((key) => window.switchWallet(key), primary);
  await visible("#list-retry");
  await shot("error", false);
  failList = false;
  await click("#list-retry");
  await visible(row);
  await click("#new");
  await p.goBack();
  await visible(row);
  await shot("03-vaults");
  await p.setViewportSize({ width: 768, height: 900 });
  await shot("tablet-vaults", false);
  await p.setViewportSize(mobile);
  await shot("mobile-vaults");
  await p.setViewportSize(dimensions);
  await click(row);
  await visible("#vault-info");
  await shot("04-deposit");
  await p.setViewportSize({ width: 768, height: 900 });
  await shot("tablet-deposit", false);
  await p.setViewportSize(dimensions);
  assert.equal(await text("#metric-spendable"), "1.25");
  await click("#withdraw-choice");
  await expectText("#fixed-address", recipient);
  assert(!(await p.isVisible("#config")));
  await click("#full");
  await p.waitForFunction(
    () => document.querySelector("#amount").value === "1.25",
  );
  await shot("05-withdraw");
  await p.setViewportSize(mobile);
  await p.goBack();
  await visible(row);
  await click(row);
  await visible("#vault-info");
  assert(
    await p
      .locator("#withdraw-choice")
      .evaluate((el) => el.getBoundingClientRect().bottom <= innerHeight),
  );
  await click("#withdraw-choice");
  await click("#full");
  await p.waitForFunction(
    () => document.querySelector("#amount").value === "1.25",
  );
  await shot("mobile-withdraw");
  await p.setViewportSize(dimensions);
  await click("#review-action");
  await visible("#review");
  assert((await text("#review")).includes(recipient));
  const second = await context.newPage();
  second.setDefaultTimeout(5000);
  await second.goto(base + "/vaults/" + first.pubkey);
  await second.locator("#role").filter({ hasText: "Primary" }).waitFor();
  await second.fill("#amount", "0.1");
  await second.click("#confirm-config");
  await second.click("#review-action");
  await second.locator("#status").filter({ hasText: "Another tab" }).waitFor();
  assert.equal(await second.isVisible("#review"), false);
  assert.equal(sends, 0);
  await second.close();
  await p.keyboard.press("Escape");
  await expectText("#status", "Cancelled");
  assert.equal(sends, 0);
  await click("#review-action");
  await visible("#review");
  await p.evaluate((key) => window.switchWallet(key), recipient);
  await expectText("#role", "Recipient");
  assert(!(await p.isVisible("#operation")));
  assert(!(await p.isVisible("#review")));
  await p.evaluate((key) => window.switchWallet(key), primary);
  await expectText("#role", "Primary");
  await p.fill("#amount", "0.1");
  await click("#review-action");
  await visible("#review button[value=confirm]");
  await click("#review button[value=confirm]");
  await expectText("#metric-spendable", "1.15");
  assert.equal(sends, 1);
  await click("#deposit-choice");
  await click("#access summary");
  await expectText("#vault-details", primary);
  await p.fill("#amount", "0.1");
  await click("#confirm-config");
  await click("#review-action");
  await visible("#review");
  failDetail = true;
  await click("#review button[value=confirm]");
  await expectText("#status", "balance refresh failed");
  failDetail = false;
  await click("#load");
  await expectText("#metric-spendable", "1.25");
  await p.reload();
  await expectText("#role", "Primary");
  assert.deepEqual(await p.evaluate(() => window.approvals), []);
  await click("#back");
  await visible(row);
  await click("#new");
  const recipientField = p.getByLabel("Recipient address", { exact: true });
  assert(
    await recipientField.evaluate((field) =>
      field.matches('input[type="text"]'),
    ),
  );
  await recipientField.click();
  assert.equal(
    await recipientField.evaluate(
      (field) => getComputedStyle(field).outlineStyle,
    ),
    "solid",
  );
  const checkAmountFocus = async (selector) => {
    const styles = await p.locator(selector).evaluate((field) => ({
      focused: document.activeElement === field,
      inner: getComputedStyle(field).outlineStyle,
      outer: getComputedStyle(field.closest(".amount")).outlineStyle,
    }));
    assert.deepEqual(styles, { focused: true, inner: "none", outer: "solid" });
  };
  await p.keyboard.press("Tab");
  await checkAmountFocus("#initial");
  await recipientField.fill(recipient);
  await click("#initial");
  await checkAmountFocus("#initial");
  await p.fill("#initial", "0.0000000001");
  await click("#confirm-recipient");
  await click("#create");
  assert.equal(await p.evaluate(() => document.activeElement.id), "initial");
  assert(!(await p.isVisible("#review")));
  await p.fill("#initial", "0.5");
  await click("#confirm-recipient");
  await click("#confirm-recipient");
  await p.fill("#recipient", other);
  assert(!(await p.isChecked("#confirm-recipient")));
  await p.fill("#recipient", recipient);
  await shot("06-create");
  await p.setViewportSize(mobile);
  assert.equal(await recipientField.inputValue(), recipient);
  await shot("mobile-create");
  await p.setViewportSize(dimensions);
  await click("#backup-panel summary");
  await click("#wallet-add");
  await click(".wallet-solflare");
  await p.selectOption("#backup", backup);
  await click("#confirm-recipient");
  await click("#create");
  await visible("#review");
  for (const key of [primary, backup, recipient, "0.500635725 SOL"])
    assert((await text("#review-text")).includes(key));
  await shot("07-review");
  await p.setViewportSize(mobile);
  await shot("mobile-review");
  await p.locator("#review button[value=confirm]").scrollIntoViewIfNeeded();
  assert(await p.locator("#review button[value=confirm]").isVisible());
  await p.setViewportSize({ width: 320, height: 640 });
  assert(
    await p
      .locator("#review")
      .evaluate((el) => el.scrollWidth <= el.clientWidth),
  );
  await p.setViewportSize(dimensions);
  failList = true;
  await click("#review button[value=confirm]");
  await visible("#created");
  assert(!(await p.isVisible("#notice")));
  await visible("#created-tx");
  await expectText("#list-status", "Only the list refresh failed");
  assert.equal(new URL(p.url()).pathname, "/vaults");
  assert.equal(sends, 3);
  assert.deepEqual(await p.evaluate(() => window.approvals.slice(-2)), [
    "Phantom",
    "Solflare",
  ]);
  await shot("08-confirmed-refresh-failed");
  failList = false;
  await click("#list-retry");
  await visible(".fresh");
  await shot("09-created");
  await click("#open-created");
  await expectText("#metric-spendable", "0.5");
  await click("#amount");
  await checkAmountFocus("#amount");
  await p.fill("#amount", "0.01");
  await click("#confirm-config");
  await click("#review-action");
  failPoll = true;
  await click("#review button[value=confirm]");
  await expectText("#status", "Check its status");
  await p.reload();
  await visible("#check-pending");
  await expectText("#role", "Primary");
  assert.deepEqual(await p.evaluate(() => window.approvals), []);
  await p.fill("#amount", "0.01");
  await click("#confirm-config");
  await click("#review-action");
  await expectText("#status", "previous transaction is unresolved");
  assert(!(await p.isVisible("#review")));
  assert.equal(sends, 4);
  failPoll = false;
  await click("#check-pending");
  await expectText("#status", "Transaction confirmed");
  await expectText("#metric-spendable", "0.51");
  assert.equal(sends, 4);
  // All supported providers preserve selection on reload, including when a
  // silent authorization request is needed. No signatures are requested.
  await p.goto(base + "/");
  for (const [name, key] of [
    ["Phantom", primary],
    ["Solflare", backup],
    ["Backpack", recipient],
  ]) {
    await click("#wallet-open");
    await click(".wallet-" + name.toLowerCase());
    await click("#wallet-open");
    await p.selectOption("#account", key);
    await p.reload();
    await p.waitForFunction(
      (key) => document.querySelector("#account").value === key,
      key,
    );
    assert.deepEqual(await p.evaluate(() => window.connectionRequests), []);
    await p.evaluate(() => sessionStorage.setItem("mock-connect", "silent"));
    await p.reload();
    await p.waitForFunction(
      (key) => document.querySelector("#account").value === key,
      key,
    );
    assert.deepEqual(await p.evaluate(() => window.connectionRequests), [
      { name, silent: true },
    ]);
    assert.deepEqual(await p.evaluate(() => window.approvals), []);
    await p.evaluate(() => sessionStorage.removeItem("mock-connect"));
  }
  await p.evaluate(() => sessionStorage.setItem("mock-connect", "locked"));
  await p.reload();
  await p.waitForFunction(() => window.connectionRequests.length === 1);
  assert.equal(await text("#wallet-open"), "Connect wallet");
  assert.deepEqual(await p.evaluate(() => window.approvals), []);
  await p.evaluate(() => sessionStorage.removeItem("mock-connect"));
  await p.reload();
  await p.waitForFunction(
    (key) => document.querySelector("#account").value === key,
    recipient,
  );
  const peer = await context.newPage();
  await peer.goto(base + "/");
  await peer.waitForFunction(
    (key) => document.querySelector("#account").value === key,
    recipient,
  );
  await click("#wallet-open");
  await click("#disconnect");
  await peer.waitForFunction(
    () =>
      document.querySelector("#wallet-open").textContent === "Connect wallet",
  );
  await p.reload();
  assert.equal(await text("#wallet-open"), "Connect wallet");
  assert.deepEqual(await p.evaluate(() => window.connectionRequests), []);
  await peer.close();
  assert.deepEqual(errors, []);
});
