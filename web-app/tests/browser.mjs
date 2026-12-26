// Production HTML, CSP and routing with an in-process devnet fixture.
// Test-only, ephemeral signers and mocked RPC. No external wallets or network.
//
// Needs a build. BROWSER_DIST names its folder, the default is dist. One part alone:
// node --import tsx --test --test-name-pattern="new offers" tests/browser.mjs
import assert from "node:assert/strict";
import { test } from "node:test";
import { mkdir } from "node:fs/promises";
import { resolve } from "node:path";
import { chromium } from "playwright-core";
import axe from "axe-core";
import {
  generateKeyPairSigner,
  partiallySignTransaction,
  getTransactionEncoder,
  getTransactionDecoder,
} from "@solana/kit";
import { createAppServer } from "../server/index.mjs";
import { PENDING_KEY } from "../src/pending.ts";
import { TERMS_KEY, TERMS_VERSION } from "../src/terms.ts";
import {
  LOAN,
  TREASURY,
  USDC,
  ata,
  assertMessage,
  decodeMessage,
  devnet,
  feeOf,
  instructions as ix,
  loanAddress,
  providers,
  rent,
} from "./wallet-fixture.mjs";

const signers = await Promise.all(
  Array.from({ length: 5 }, () => generateKeyPairSigner()),
);
const [primary, partner, recipient, other, stranger] = signers.map(
  (s) => s.address,
);
const dimensions = { width: 1200, height: 800 },
  mobile = { width: 390, height: 844 },
  narrow = { width: 320, height: 680 },
  tablet = { width: 768, height: 900 };

const SOL = 1_000_000_000n,
  COIN = 1_000_000n,
  DAY = 86400;
// Who makes the offer (side) and what is borrowed (kind).
const [BORROWER, LENDER] = [0, 1];
const [IN_SOL, IN_USDC] = [0, 1];
const borrowSol = {
  side: BORROWER,
  kind: IN_SOL,
  P: 2n * SOL,
  C: 240n * COIN,
  R: 2_100_000_000n,
  T: 2 * DAY,
};
const borrowUsdc = {
  side: BORROWER,
  kind: IN_USDC,
  P: 125n * COIN,
  C: 3n * SOL,
  R: 132n * COIN,
  T: 7 * DAY,
};
const lendSol = {
  side: LENDER,
  kind: IN_SOL,
  P: 10n * SOL,
  C: 1500n * COIN,
  R: 11n * SOL,
  T: 14 * DAY,
};
const lendUsdc = {
  side: LENDER,
  kind: IN_USDC,
  P: 500n * COIN,
  C: 5n * SOL,
  R: 510n * COIN,
  T: 30 * DAY,
};

// Everybody has money. A test takes it away where it matters.
async function funded() {
  const net = devnet();
  for (const key of [primary, partner, recipient, other, TREASURY]) {
    net.fund(key, 100n * SOL);
    await net.usdc(key, 5000n * COIN);
  }
  return net;
}

async function open(t, net, agreed = TERMS_VERSION) {
  const errors = [];
  // Every message that a wallet was asked to sign.
  const asked = [];
  const server = createAppServer({
    ...(process.env.BROWSER_DIST
      ? { dist: resolve(process.env.BROWSER_DIST) }
      : {}),
    rpcUrl: "https://devnet.helius-rpc.com/",
    appOrigin: "http://localhost",
    log: () => {},
    // One simulated journey spans many wallets, pages and deadlines.
    rateLimit: 2000,
    globalRateLimit: 2000,
    offerCacheMs: 0,
    fetchImpl: net.fetchImpl,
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
  await context.exposeBinding(
    "signFixture",
    async ({ frame }, address, chain, wire) => {
      assert.equal(new URL(frame.url()).origin, base);
      assert.equal(chain, "solana:devnet");
      const signer = signers.find((s) => s.address === address);
      const transaction = getTransactionDecoder().decode(new Uint8Array(wire));
      asked.push({
        signer: address,
        ...decodeMessage(transaction.messageBytes),
      });
      const signed = await partiallySignTransaction(
        [signer.keyPair],
        transaction,
      );
      return Array.from(getTransactionEncoder().encode(signed));
    },
  );
  await context.addInitScript(providers, [
    ["Phantom", primary],
    ["Solflare", partner],
    ["Backpack", recipient],
  ]);
  // Most journeys start after the terms were accepted. Set them only once.
  await context.addInitScript(
    ([key, version]) => {
      if (version && localStorage.getItem(key) === null)
        localStorage.setItem(key, version);
    },
    [TERMS_KEY, agreed],
  );
  const p = await context.newPage();
  p.on("pageerror", (error) => errors.push(error.message));
  // Check document identity across every SPA interaction, including Back/Forward.
  // Only test-directed hard reloads and direct URL visits may replace it.
  let documentHandle,
    expectedDocuments = 0,
    loads = 0;
  const documentRequests = [];
  p.on("load", () => loads++);
  p.on("request", (req) => {
    if (req.isNavigationRequest() && req.frame() === p.mainFrame())
      documentRequests.push(req.url());
  });
  const sameDocument = async () => {
    assert.equal(
      documentRequests.length,
      expectedDocuments,
      JSON.stringify(documentRequests),
    );
    assert.equal(loads, expectedDocuments, "Unexpected document load");
    assert(
      await documentHandle.evaluate((doc) => doc === document),
      "Document replaced",
    );
  };
  const visit = async (url) => {
    if (documentHandle) {
      await sameDocument();
      await documentHandle.dispose();
    }
    expectedDocuments++;
    if (url) await p.goto(url);
    else await p.reload();
    documentHandle = await p.evaluateHandle(() => document);
    await sameDocument();
  };
  await p.addInitScript(() => {
    window.routeWrites = [];
    for (const method of ["pushState", "replaceState"]) {
      const original = history[method].bind(history);
      history[method] = (...args) => {
        original(...args);
        window.routeWrites.push([method, location.pathname]);
      };
    }
  });
  const traceRoutes = () =>
    p.evaluate(() => {
      window.routeWrites = [];
      window.gaps = [];
      window.watchCreation?.disconnect();
      if (location.pathname !== "/loans/new") return;
      // Inspect every transition between the form, confirmation and live view,
      // including while a failed RPC read is being retried.
      window.watchCreation = new MutationObserver(() => {
        const creating = location.pathname === "/loans/new";
        const panel = document.querySelector(
          creating ? "#loan-form" : "#loan-details",
        );
        if (
          !panel.getClientRects().length ||
          (!creating && !document.querySelector("#loan-form").hidden)
        )
          window.gaps.push(location.pathname);
      });
      window.watchCreation.observe(document.querySelector("#loans-panel"), {
        subtree: true,
        attributes: true,
        attributeFilter: ["hidden"],
      });
    });
  const expectRoutes = async (...writes) => {
    await sameDocument();
    assert.deepEqual(await p.evaluate(() => window.routeWrites), writes);
    assert.deepEqual(
      await p.evaluate(
        (done) => {
          if (done) window.watchCreation?.disconnect();
          return window.gaps;
        },
        writes.length && !(await p.isVisible("#loan-sync")),
      ),
      [],
    );
  };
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
  const checkHelp = async (id) => {
    await visible("#" + id);
    assert(
      await p.evaluate((id) => {
        const trigger = document
          .querySelector('[aria-controls="' + id + '"]')
          .getBoundingClientRect();
        const panel = document.getElementById(id).getBoundingClientRect();
        const gap = Math.min(
          Math.abs(panel.top - trigger.bottom),
          Math.abs(panel.bottom - trigger.top),
        );
        return (
          gap < 8 &&
          panel.top >= 0 &&
          panel.bottom <= innerHeight &&
          panel.left >= 0 &&
          panel.right <= innerWidth
        );
      }, id),
      "Help should open beside the button within the viewport: " + id,
    );
  };
  const compact = async (title, ...checks) => {
    await expectText("#review-title", title);
    assert(!(await p.isVisible("#review-text")));
    await expectText("#review-costs", "Network fee");
    await expectText("#review-costs", "Account rent");
    await expectText("#review-costs", "Estimated SOL cost");
    await expectText("#review-meta", "Upgrade authority enabled");
    const visibleText = await text("#review");
    for (const value of checks)
      assert(visibleText.includes(value), value + " in " + visibleText);
    assert(
      await p
        .locator("#review-body")
        .evaluate((body) => body.scrollWidth <= body.clientWidth),
    );
    await expectText("#review button[value=confirm]", "Continue in wallet");
  };
  const fullDetails = async (...checks) => {
    const toggle = p.locator("#review-details summary");
    await toggle.focus();
    await p.keyboard.press("Enter");
    await visible("#review-text");
    const details = await text("#review-text");
    for (const check of checks)
      assert(details.includes(check), check + " in " + details);
    await visible('#review-text button[aria-label^="Copy "]');
    await p.keyboard.press("Space");
    assert(!(await p.isVisible("#review-text")));
    await p.locator("#review-title").focus();
    await p.locator("#review-body").evaluate((body) => (body.scrollTop = 0));
  };
  const shot = async (name, scan = true) => {
    await p.evaluate(() => document.fonts.ready);
    assert(
      await p.evaluate(
        () => document.documentElement.scrollWidth <= innerWidth,
      ),
      "Overflow: " + name,
    );
    if (process.env.BROWSER_SHOTS) {
      await mkdir(process.env.BROWSER_SHOTS, { recursive: true });
      const viewport = p.viewportSize();
      if (!name.includes("review") && !name.includes("manage-wallets")) {
        await p.evaluate(() => window.scrollTo(0, 0));
        const height = await p.evaluate(
          () => document.documentElement.scrollHeight,
        );
        if (height > viewport.height)
          await p.setViewportSize({ ...viewport, height });
      }
      await p.screenshot({
        path: process.env.BROWSER_SHOTS + "/" + name + ".png",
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
  const account = (key) =>
    p.waitForFunction(
      (key) => document.querySelector("#account").value === key,
      key,
    );
  const connect = async () => {
    await click("#wallet-open");
    await click(".wallet-phantom");
    await account(primary);
  };
  const switchTo = async (key) => {
    await p.evaluate((key) => window.switchWallet(key), key);
    await account(key);
  };
  // Opens a loan page with this account of the first wallet.
  const openLoan = async (key, wallet) => {
    await visit(base + "/loans/" + key);
    if (!wallet) return visible("#loan-details");
    if (!(await p.inputValue("#account"))) await connect();
    if (wallet !== primary) await switchTo(wallet);
    await visible("#loan-details");
    await expectText("#loan-refresh", "Refresh");
  };
  const press = (name, exact = true) =>
    p.getByRole("button", { name, exact }).click();
  const confirm = () => click("#review button[value=confirm]");
  const cancelReview = async () => {
    await click("#review button[value=cancel]");
    await expectText("#status", "Cancelled.");
  };
  const values = (id) => p.locator(id + " dd").allInnerTexts();
  const prompts = () => p.evaluate(() => window.approvals.length);
  const pendingRaw = () =>
    p.evaluate((key) => localStorage.getItem(key), PENDING_KEY);
  // Review, sign, and compare what the wallet was asked to sign with the guide of the program.
  const signs = async (signer, ...expected) => {
    const [before, sent] = [asked.length, net.sends];
    await visible("#review");
    await confirm();
    await expectText('#notice .pill[data-tone="success"]', "Confirmed");
    assert.equal(asked.length, before + 1, "One signature request");
    assert.equal(net.sends, sent + 1, "One transaction");
    assert.equal(asked.at(-1).signer, signer);
    const list =
      typeof expected[0] === "function" ? await expected[0]() : expected;
    assertMessage(asked.at(-1), signer, await Promise.all(list));
  };
  const done = async () => {
    await sameDocument();
    assert.deepEqual(errors, []);
    assert.deepEqual(net.unexpected, []);
  };
  return {
    account,
    asked,
    base,
    cancelReview,
    checkHelp,
    click,
    compact,
    confirm,
    connect,
    context,
    done,
    expectRoutes,
    expectText,
    fullDetails,
    openLoan,
    p,
    pendingRaw,
    press,
    prompts,
    sameDocument,
    shot,
    signs,
    switchTo,
    text,
    traceRoutes,
    values,
    visible,
    visit,
  };
}
test("home page, navigation, wallet choice and Phantom account changes", async (t) => {
  const net = await funded();
  const first = await net.offer(primary, 71n, borrowUsdc);
  await net.offer(other, 72n, borrowSol);
  const {
    base,
    click,
    connect,
    done,
    expectText,
    p,
    sameDocument,
    shot,
    text,
    visible,
    visit,
  } = await open(t, net);
  // What the loan page offers to the maker of the offer, to others, and without a wallet.
  const isMaker = () => expectText("#loan-actions button", "Cancel offer");
  const isOther = () => expectText("#loan-actions button", "Lend 125 USDC");
  const isNobody = () => expectText("#loan-actions button", "Connect wallet");
  const publicPageRequests = [];
  p.on("request", (request) => {
    if (
      new URL(p.url()).pathname === "/" &&
      new URL(request.url()).pathname === "/rpc"
    )
      publicPageRequests.push(request.method());
  });
  await visit(base);
  await visible("#home-panel");
  assert.equal(
    await p
      .getByRole("heading", {
        level: 1,
        name: "Peer-to-peer loans, secured by collateral.",
      })
      .count(),
    1,
  );
  await expectText(".hero", "Devnet only");
  assert.equal(await text("#home-link"), "DeFi Primitives");
  assert.match(await p.title(), /^DeFi Primitives · /);
  for (const words of [
    "Minimal",
    "Secure by design",
    "It has had no independent outside audit",
    "Open source",
    "Offers stay open.",
    "Loans are the first of our DeFi primitives.",
  ])
    await expectText("#home-panel", words);
  assert.equal(await p.locator("main :is(form,input):visible").count(), 0);
  assert(!(await p.isVisible("#loans-panel")));
  await shot("home");
  await p.setViewportSize(mobile);
  await shot("mobile-home");
  await p.setViewportSize({ width: 320, height: 680 });
  await shot("narrow-home");
  await p.setViewportSize({ width: 768, height: 900 });
  await shot("tablet-home");
  await p.setViewportSize(dimensions);
  assert.deepEqual(publicPageRequests, []);
  await click("#home-verify");
  await visible("#verify-panel");
  assert.equal(new URL(p.url()).pathname, "/verify");
  await click("#home-link");
  await visible("#home-panel");
  await p.keyboard.press("Tab");
  assert.equal(
    await p.evaluate(() => document.activeElement.id),
    "browse-offers",
  );
  await p.keyboard.press("Tab");
  assert.equal(await p.evaluate(() => document.activeElement.id), "make-offer");
  await p.keyboard.press("Enter");
  await visible("#loan-form");
  assert.equal(new URL(p.url()).pathname, "/loans/new");
  await click("#home-link");
  await visible("#home-panel");
  await click("#browse-offers");
  await visible("#loans-panel");
  assert.equal(new URL(p.url()).pathname, "/loans");
  await p.goBack();
  await visible("#home-panel");
  await p.goForward();
  await visible("#loans-panel");
  await visit(base + "/loans");
  await visible("#loans-panel");
  await visit();
  await visible(".loan-row");
  assert.equal(await p.getByRole("heading", { level: 1 }).innerText(), "Loans");
  assert.equal(await text("#wallet-open"), "Connect wallet");
  assert.equal(await p.locator("main :is(form,input):visible").count(), 0);
  await shot("loans");
  await p.setViewportSize(mobile);
  await shot("mobile-loans");
  await p.setViewportSize({ width: 768, height: 900 });
  await shot("tablet-loans");
  await p.setViewportSize({ width: 320, height: 680 });
  await shot("narrow-loans", false);
  await visible("#loans-link");
  await click("#verify-link");
  await visible("#verify-panel");
  await p.goBack();
  await visible("#loans-panel");
  await p.setViewportSize(dimensions);
  // A wrong address, also one of an older version, shows the page for that.
  const lost = { headers: { Accept: "text/html" } };
  assert.equal((await fetch(base + "/vaults", lost)).status, 404);
  await visit(base + "/vaults");
  await visible("#missing");
  assert.equal(await text("#page-title"), "Page not found");
  await visit(base + "/loans/" + "1".repeat(44));
  await visible("#missing");
  await shot("missing");
  await click("#back-loans");
  await visible(".loan-row");
  await connect();
  await click("#home-link");
  await visible("#home-panel");
  assert.equal(await p.inputValue("#account"), primary);
  await click("#loans-link");
  await visible("#loans-panel");
  assert.equal(await p.inputValue("#account"), primary);
  await click("#mine-link");
  await expectText("#loan-list", "Your offer");
  await click("#market-link");
  await visible(".loan-row");
  await click("#wallet-open");
  await click(".wallet-solflare");
  await p.waitForSelector("#wallet-dialog", { state: "hidden" });
  assert.equal(
    await p.inputValue("#account"),
    partner,
    "Selecting Solflare should switch the active wallet immediately",
  );
  assert.equal(new URL(p.url()).pathname, "/loans");
  await click("#mine-link");
  await expectText("#loan-list", "No loans for this wallet");
  const changeProvider = (name, keys, emit = true) =>
    p.evaluate(
      ([name, keys, emit]) => window.setProviderAccounts[name](keys, emit),
      [name, keys, emit],
    );
  await changeProvider("Solflare", [primary]);
  await expectText("#loan-list", "Your offer");
  await changeProvider("Phantom", [recipient]); // inactive provider
  assert.equal(await p.inputValue("#account"), primary);
  // A late answer for the previous wallet must not fill the list of the next one.
  net.slowSearch = primary;
  await click("#loan-refresh");
  const start = Date.now();
  while (!net.heldSearches && Date.now() - start < 3000)
    await p.waitForTimeout(20);
  assert(net.heldSearches);
  await changeProvider("Solflare", [partner]);
  await expectText("#loan-list", "No loans for this wallet");
  await p.waitForTimeout(700);
  await expectText("#loan-list", "No loans for this wallet");
  assert.equal(await p.locator(".loan-row").count(), 0);
  net.slowSearch = undefined;
  await click("#market-link");
  assert.deepEqual(await p.evaluate(() => window.approvals), []);
  // Public browsing never opens a signing request.
  await visit();
  await p.waitForFunction(
    (key) => document.querySelector("#account").value === key,
    partner,
  );
  assert.deepEqual(await p.evaluate(() => window.connectionRequests), []);
  assert.deepEqual(await p.evaluate(() => window.approvals), []);
  assert.equal(new URL(p.url()).pathname, "/loans");
  await click("#wallet-open");
  await click(".wallet-phantom");
  await click('a.loan-row[href="/loans/' + first.key + '"]');
  await isMaker();
  await click("#wallet-open");
  await p.selectOption("#account", partner);
  await isOther();
  await click("#loan-actions button");
  await visible("#review");
  await changeProvider("Solflare", [partner]);
  await p.evaluate(() => window.dispatchEvent(new Event("focus")));
  assert(await p.isVisible("#review"));
  // A missed account event is reconciled on focus, invalidating the old review.
  await changeProvider("Solflare", [primary], false);
  await p.evaluate(() => {
    const panel = document.querySelector("#loan-details");
    window.walletPanelObserver = new MutationObserver((records) => {
      if (records.length) window.loanHidden = true;
    });
    window.walletPanelObserver.observe(panel, {
      attributes: true,
      attributeFilter: ["hidden"],
    });
    window.dispatchEvent(new Event("focus"));
  });
  assert(!(await p.isVisible("#review")));
  await isMaker();
  assert.equal(await p.inputValue("#account"), primary);
  await p.setViewportSize(mobile);
  await click("#wallet-open");
  await click(".wallet-backpack");
  await isOther();
  assert.match(await p.getAttribute("#wallet-open", "title"), /Backpack/);
  await changeProvider("Backpack", [primary]);
  await isMaker();
  await changeProvider("Backpack", []);
  await isNobody();
  assert.equal(await p.inputValue("#account"), "");
  await changeProvider("Backpack", [recipient]);
  await isOther();
  await expectText("#loan-refresh", "Refresh");
  assert(
    await p.evaluate(() => {
      window.walletPanelObserver.disconnect();
      return !window.loanHidden;
    }),
    "Changing accounts must not hide the loan",
  );
  await shot("mobile-wallet-switch");
  await click("#wallet-open");
  const activeProvider = p.getByRole("combobox", {
    name: /Active wallet.*Pays transaction fees/,
  });
  assert.equal(
    await activeProvider.locator("option:checked").textContent(),
    "Backpack",
  );
  assert.equal(await text("#active-address code"), recipient);
  assert.equal(await p.locator("#wallet-dialog code").count(), 1);
  assert(
    await p
      .locator("#wallet-dialog")
      .evaluate((el) => el.scrollWidth <= el.clientWidth),
  );
  await shot("mobile-manage-wallets");
  await p.setViewportSize(dimensions);
  await expectText(".wallet-backpack", "Active");
  await expectText(".wallet-phantom", "Switch wallet");
  await shot("manage-wallets");
  await p.evaluate(() => {
    Object.defineProperty(navigator, "clipboard", {
      configurable: true,
      value: {
        writeText: async (key) => {
          window.copiedAddress = key;
        },
      },
    });
  });
  await p
    .getByRole("button", { name: "Copy active wallet", exact: true })
    .focus();
  await p.keyboard.press("Enter");
  await expectText("#active-address .copy-feedback", "Copied");
  assert.equal(
    await p.evaluate(() => {
      delete navigator.clipboard;
      return window.copiedAddress;
    }),
    recipient,
  );
  await p.keyboard.press("Escape");
  await p.waitForSelector("#wallet-dialog", { state: "hidden" });
  await click("#wallet-open");
  await click(".wallet-phantom");
  await isMaker();
  assert.equal(await p.inputValue("#account"), primary);
  assert.equal(net.sends, 0);
  assert.deepEqual(await p.evaluate(() => window.approvals), []);
  await sameDocument();

  // Old public bookmarks open the home page and never select a signer.
  await visit(base + "/?wallet=" + other);
  await visible("#home-panel");
  assert.equal(await p.inputValue("#account"), primary);

  // Disconnect is persistent, even while the provider still exposes accounts.
  await click("#wallet-open");
  await click("#disconnect");
  await p.evaluate((key) => {
    window.switchWallet(key); // stale callback after unsubscribe
    window.dispatchEvent(new Event("focus"));
  }, primary);
  assert.equal(await p.inputValue("#account"), "");
  assert.equal(await text("#wallet-open"), "Connect wallet");
  // Phantom's selected publicKey can change independently of the accounts
  // authorized through Wallet Standard. Exercise the two APIs separately.
  await visit(base + "/loans/" + first.key);
  await p.evaluate((key) => {
    const listeners = new Map();
    const publicKey = (value) => (value ? { toBase58: () => value } : null);
    const provider = {
      isPhantom: true,
      publicKey: publicKey(key),
      async connect(options) {
        window.trustedChecks.push(options);
        const value = window.trustedKey;
        if (window.trustMode === "hold")
          await new Promise((resolve) => {
            window.releaseTrust = resolve;
          });
        if (value === null) throw new Error("DO_NOT_LOG_PROVIDER_DETAILS");
        if (value === undefined) return { publicKey: this.publicKey };
        if (window.trustMode === "events") {
          this.publicKey = publicKey(value);
          listeners.get("connect")?.(this.publicKey);
          // Standard can publish after the trusted response, as in Chrome.
          setTimeout(() => {
            window.setProviderAccounts.Phantom([value]);
            window.publishedChanges++;
          }, 20);
        }
        return { publicKey: publicKey(value) };
      },
      on(event, fn) {
        listeners.set(event, fn);
      },
      off(event, fn) {
        if (fn === listeners.get(event)) listeners.delete(event);
      },
    };
    window.trustedChecks = [];
    window.publishedChanges = 0;
    window.phantom = { solana: provider };
    window.phantomListeners = listeners;
    window.choosePhantom = (value, emit = true, publish = true) => {
      if (publish) provider.publicKey = publicKey(value);
      if (emit) listeners.get("accountChanged")?.(publicKey(value));
    };
  }, primary);
  const phantomChange = (key, emit = true, publish = true) =>
    p.evaluate(
      ([key, emit, publish]) => window.choosePhantom(key, emit, publish),
      [key, emit, publish],
    );
  await click("#wallet-open");
  await click(".wallet-phantom");
  await isMaker();
  assert.deepEqual(await p.evaluate(() => window.trustedChecks), []);
  // Real Phantom sequence: the getters stay stale until a trusted
  // connect refreshes the native key, followed by Wallet Standard.
  const resumePhantom = (key, mode = "events") =>
    p.evaluate(
      ([key, mode]) => {
        window.trustedKey = key;
        window.trustMode = mode;
        window.dispatchEvent(new Event("focus"));
        document.dispatchEvent(new Event("visibilitychange"));
        window.dispatchEvent(new Event("focus"));
      },
      [key, mode],
    );
  const waitOnTrust = async (key) => {
    await resumePhantom(key, "hold");
    await p.waitForFunction(() => !!window.releaseTrust);
  };
  const finishTrust = () =>
    p.evaluate(() => {
      window.releaseTrust();
      delete window.releaseTrust;
    });
  await resumePhantom(recipient);
  await isOther();
  await p.waitForTimeout(720);
  assert.equal(
    await p.evaluate(() => window.trustedChecks.length),
    1,
    "One refresh, no loop from connect or settled events",
  );
  await resumePhantom(primary);
  await isMaker();
  await click("#loan-actions button");
  await visible("#review");
  await resumePhantom(primary);
  await p.waitForFunction(() => window.publishedChanges === 3);
  assert.equal(await p.evaluate(() => window.trustedChecks.length), 3);
  assert(await p.isVisible("#review"));
  // A delayed refresh blocks approval and cannot restore a previous
  // account after Phantom supplies a newer explicit selection.
  await waitOnTrust(primary);
  await click("#review button[value=confirm]");
  await p.waitForTimeout(160);
  assert.deepEqual(await p.evaluate(() => window.approvals), []);
  await phantomChange(recipient);
  await changeProvider("Phantom", [recipient]);
  await finishTrust();
  await isOther();
  assert.deepEqual(await p.evaluate(() => window.approvals), []);
  await resumePhantom(primary);
  await isMaker();
  await p.evaluate(() => {
    window.trustedKey = undefined;
    window.trustMode = undefined;
  });

  await changeProvider("Phantom", [primary, recipient]);
  await click("#loan-actions button");
  await visible("#review");
  await phantomChange(primary);
  assert(await p.isVisible("#review"));
  await phantomChange(recipient, true, false);
  await p.evaluate(() => window.dispatchEvent(new Event("focus")));
  await isOther();
  assert(!(await p.isVisible("#review")));
  await phantomChange(recipient, false);
  await p.evaluate(() => window.dispatchEvent(new Event("focus")));
  await phantomChange(primary, false);
  await isMaker();
  // Native notification first, with stale authorizations. Clear the old
  // signer immediately. Only activate the new key once it is authorized.
  await changeProvider("Phantom", [primary]);
  await phantomChange(recipient);
  await visible("#wallet-reconnect");
  assert.equal(await p.inputValue("#account"), "");
  await changeProvider("Phantom", [recipient]);
  await isOther();
  assert(!(await p.isVisible("#wallet-reconnect")));
  await click("#loans-link");
  await click("#mine-link");
  await expectText("#loan-list", "No loans for this wallet");
  await changeProvider("Phantom", [primary, recipient]);
  await phantomChange(primary);
  await expectText("#loan-list", "Your offer");
  await phantomChange(null, true, false);
  await p.evaluate(() => window.dispatchEvent(new Event("focus")));
  await visible("#wallet-reconnect");
  await p.setViewportSize(mobile);
  await shot("mobile-phantom-reconnect");
  await p.setViewportSize(dimensions);
  assert.equal(await p.inputValue("#account"), "");
  assert.deepEqual(await p.evaluate(() => window.connectionRequests), [
    { name: "Phantom", silent: false },
  ]);
  await p.evaluate(() => {
    window.reconnectPhantom = true;
  });
  await click("#reconnect-phantom");
  await p.waitForSelector("#wallet-dialog", { state: "hidden" });
  await expectText("#loan-list", "Your offer");
  assert.equal(await p.inputValue("#account"), primary);
  assert.equal(await p.evaluate(() => window.connectionRequests.length), 2);
  // Rejection cannot be undone by stale getters, focus or delayed notifications.
  await resumePhantom(null, "reject");
  await visible("#wallet-reconnect");
  assert(!(await text("body")).includes("DO_NOT_LOG_PROVIDER_DETAILS"));
  await p.evaluate(() => window.dispatchEvent(new Event("focus")));
  await p.waitForTimeout(700);
  assert.equal(await p.inputValue("#account"), "");
  assert.equal(await p.evaluate(() => window.connectionRequests.length), 2);
  await click("#reconnect-phantom");
  await expectText("#loan-list", "Your offer");
  // A return value alone cannot override two unchanged signer sources.
  await resumePhantom(recipient, "return-only");
  await visible("#wallet-reconnect");
  assert.equal(await p.inputValue("#account"), "");
  await click("#reconnect-phantom");
  await expectText("#loan-list", "Your offer");
  // Even a late success after the bounded timeout needs explicit recovery.
  await waitOnTrust(primary);
  await p
    .locator("#wallet-reconnect")
    .waitFor({ state: "visible", timeout: 7000 });
  await finishTrust();
  await p.evaluate(() => window.dispatchEvent(new Event("focus")));
  assert.equal(await p.inputValue("#account"), "");
  await click("#reconnect-phantom");
  await expectText("#loan-list", "Your offer");
  await p.evaluate(() => {
    window.trustedKey = undefined;
    window.trustMode = undefined;
  });
  // A new injected object cannot inherit the original provider's pairing.
  await p.evaluate(() => {
    window.originalPhantom = window.phantom.solana;
    window.phantom.solana = { ...window.originalPhantom };
    window.dispatchEvent(new Event("focus"));
  });
  assert.equal(await p.inputValue("#account"), "");
  await p.evaluate(() => {
    window.phantom.solana = window.originalPhantom;
    window.dispatchEvent(new Event("focus"));
  });
  assert.equal(await p.inputValue("#account"), primary);
  await waitOnTrust(null);
  await click("#wallet-open");
  await click(".wallet-solflare");
  await finishTrust();
  await phantomChange(recipient);
  assert.equal(await p.inputValue("#account"), partner);
  await click("#wallet-open");
  await click(".wallet-phantom");
  await expectText("#loan-list", "Your offer");
  await waitOnTrust(recipient);
  await click("#wallet-open");
  await click("#disconnect");
  await finishTrust();
  assert.equal(await p.inputValue("#account"), "");
  assert(
    await p.evaluate(() =>
      window.trustedChecks.every(
        (opts) => opts.onlyIfTrusted === true && Object.keys(opts).length === 1,
      ),
    ),
  );
  assert.equal(await p.evaluate(() => window.phantomListeners.size), 0);
  assert.deepEqual(await p.evaluate(() => window.approvals), []);
  assert.equal(net.sends, 0);
  await sameDocument();
  await done();
});
test("keyboard, review, unavailable checks and recovery after a lost answer", async (t) => {
  const net = await funded();
  const offer = await net.offer(other, 81n, borrowSol);
  const next = await net.offer(other, 82n, borrowSol);
  const {
    base,
    cancelReview,
    click,
    compact,
    confirm,
    connect,
    context,
    done,
    expectText,
    fullDetails,
    openLoan,
    p,
    pendingRaw,
    press,
    prompts,
    shot,
    text,
    visible,
    visit,
  } = await open(t, net);
  const focused = (id) =>
    p.waitForFunction((id) => document.activeElement.id === id, id);
  await visit(base + "/loans");
  await visible(".loan-row");
  await p.keyboard.press("Tab");
  await focused("home-link");
  await p.keyboard.press("Tab");
  await focused("loans-link");
  await p.keyboard.press("Tab");
  await focused("verify-link");
  await p.keyboard.press("Enter");
  await visible("#verify-panel");
  await focused("page-title");
  await visible('#verify-link[aria-current="page"]');
  await p.keyboard.press("Shift+Tab");
  await focused("wallet-open");
  await p.keyboard.press("Shift+Tab");
  await focused("verify-link");
  await p.keyboard.press("Shift+Tab");
  await focused("loans-link");
  await p.keyboard.press("Enter");
  await visible("#loans-panel");
  await focused("page-title");
  await p.keyboard.press("Tab");
  await focused("new-loan");
  await p.keyboard.press("Enter");
  await visible("#loan-form");
  assert.equal(new URL(p.url()).pathname, "/loans/new");
  await focused("page-title");
  await visit();
  await visible("#loan-form");
  await p.goBack();
  await visible(".loan-row");
  await p.goForward();
  await visible("#loan-form");
  // The whole amount field shows the focus, not the input inside it.
  await p.locator('input[name="side"]:checked').focus();
  await p.keyboard.press("Tab");
  await focused("principal");
  assert.deepEqual(
    await p.locator("#principal").evaluate((field) => ({
      inner: getComputedStyle(field).outlineStyle,
      outer: getComputedStyle(field.closest(".amount")).outlineStyle,
    })),
    { inner: "none", outer: "solid" },
  );

  await connect();
  await openLoan(offer.key, primary);
  await press("Lend 2 SOL");
  await visible("#review");
  await compact("Lend to this borrower", "2.02 SOL");
  await fullDetails(primary, other);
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
  // One transaction at a time, also between two tabs.
  const tab = await context.newPage();
  tab.setDefaultTimeout(5000);
  await tab.goto(base + "/loans/" + offer.key);
  await tab.getByRole("button", { name: "Lend 2 SOL", exact: true }).click();
  await tab.locator("#status").filter({ hasText: "Another tab" }).waitFor();
  assert.equal(await tab.isVisible("#review"), false);
  await tab.close();
  await p.keyboard.press("Escape");
  await expectText("#status", "Cancelled");
  await press("Lend 2 SOL");
  await visible("#review");
  await cancelReview();
  assert.equal(net.sends, 0);

  // Without the second server nothing can be signed.
  for (const configured of [false, true]) {
    await p.route(
      "**/witness",
      (route) =>
        route.fulfill({
          status: 503,
          headers: configured ? {} : { "X-Solo-Verification": "unconfigured" },
          body: "fixture diagnostic",
        }),
      { times: 1 },
    );
    await press("Lend 2 SOL");
    await expectText(
      "#status",
      configured ? "unavailable right now" : "Browsing only",
    );
    assert(!(await text("#status")).includes("fixture diagnostic"));
    assert(!(await p.isVisible("#review")));
  }
  assert.equal(await prompts(), 0);
  assert.equal(net.sends, 0);

  // A lost answer after sending. The record survives a reload and blocks every
  // new transaction until the network gives a clear answer.
  await press("Lend 2 SOL");
  await visible("#review");
  net.fail.poll = true;
  await confirm();
  await expectText("#status", "Check its status");
  await visit();
  await visible("#check-pending");
  const saved = await pendingRaw();
  assert.equal(JSON.parse(saved).summary, "Accept offer\nLoan: " + offer.key);
  await expectText("#pending-context", "Loan");
  assert((await text("#announcement")).includes("Check pending transaction"));
  await p.locator("#check-pending").focus();
  await p.keyboard.press("Enter");
  await expectText("#status", "Could not verify");
  assert.equal(await pendingRaw(), saved);
  await click("#dismiss-notice");
  await focused("check-pending");
  await openLoan(next.key, primary);
  await press("Lend 2 SOL");
  await expectText("#status", "previous transaction is unresolved");
  assert(!(await p.isVisible("#review")));
  net.fail.poll = false;
  // The two servers disagree about the transaction.
  net.fail.status = true;
  await click("#check-pending");
  await expectText("#status", "still unresolved");
  assert.equal(await pendingRaw(), saved);
  net.fail.status = false;
  await click("#check-pending");
  await expectText('#notice .pill[data-tone="success"]', "Confirmed");
  assert.equal(await pendingRaw(), null);
  assert.equal(net.sends, 1);
  assert.equal(await prompts(), 0);
  await openLoan(offer.key, primary);
  await expectText("#phase", "Active");
  await done();
});

test("wallet sessions: slow and failed connections, reload, lock and disconnect", async (t) => {
  const net = await funded();
  const { account, base, click, context, done, expectText, p, text, visit } =
    await open(t, net);
  await visit(base + "/loans");
  await click("#wallet-open");
  await p.evaluate(() => {
    window.delayConnect = true;
  });
  await click(".wallet-phantom");
  await expectText("#wallet-help", "Waiting for wallet approval");
  assert.equal(
    await p.evaluate(() => document.activeElement.id),
    "wallet-close",
  );
  // An approval that arrives after closing the dialog connects nothing.
  await p.keyboard.press("Escape");
  await click("#wallet-open");
  await p.evaluate(() => {
    window.delayConnect = false;
    window.completeConnect();
    window.failConnect = true;
  });
  assert(await p.isVisible("#wallet-dialog"));
  assert.equal(await p.inputValue("#account"), "");
  await click(".wallet-solflare");
  await expectText("#wallet-error", "Could not connect");
  assert(
    !(await text("#wallet-error")).includes("CONNECTION_PROVIDER_INTERNAL"),
  );
  assert.equal(await text("#wallet-open"), "Connect wallet");
  assert.equal(await p.inputValue("#account"), "");
  await p.evaluate(() => {
    window.failConnect = false;
  });
  await p.keyboard.press("Escape");

  // All supported providers keep the selection on reload, including when a
  // silent authorization request is needed. No signatures are requested.
  await visit(base + "/");
  for (const [name, key] of [
    ["Phantom", primary],
    ["Solflare", partner],
    ["Backpack", recipient],
  ]) {
    await click("#wallet-open");
    await click(".wallet-" + name.toLowerCase());
    await account(key);
    await visit();
    await account(key);
    assert.deepEqual(await p.evaluate(() => window.connectionRequests), []);
    await p.evaluate(() => sessionStorage.setItem("mock-connect", "silent"));
    await visit();
    await account(key);
    assert.deepEqual(await p.evaluate(() => window.connectionRequests), [
      { name, silent: true },
    ]);
    assert.deepEqual(await p.evaluate(() => window.approvals), []);
    await p.evaluate(() => sessionStorage.removeItem("mock-connect"));
  }
  await p.evaluate(() => sessionStorage.setItem("mock-connect", "locked"));
  await visit();
  await p.waitForFunction(() => window.connectionRequests.length === 1);
  assert.equal(await text("#wallet-open"), "Connect wallet");
  assert.deepEqual(await p.evaluate(() => window.approvals), []);
  await p.evaluate(() => sessionStorage.removeItem("mock-connect"));
  await visit();
  await account(recipient);
  // Disconnect works in every tab and after a reload.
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
  await visit();
  assert.equal(await text("#wallet-open"), "Connect wallet");
  assert.deepEqual(await p.evaluate(() => window.connectionRequests), []);
  await peer.close();
  assert.equal(net.sends, 0);
  await done();
});
const rows = (p) =>
  p
    .locator(".loan-row")
    .evaluateAll((all) => all.map((r) => r.pathname.split("/").pop()));
const unusual = {
  side: BORROWER,
  kind: IN_SOL,
  P: SOL,
  C: 100n * COIN,
  R: 3n * SOL,
  T: 60,
};

test("open offers: filter, order, loading, errors and incomplete servers", async (t) => {
  const net = await funded();
  const {
    base,
    click,
    connect,
    done,
    expectText,
    p,
    press,
    shot,
    text,
    visible,
    visit,
  } = await open(t, net);
  const list = p.locator("#loan-list");

  // Nothing on the network yet.
  net.slowSearch = true;
  await visit(base + "/loans");
  await expectText("#loan-progress", "Loading from devnet…");
  await shot("loans-loading", false);
  net.slowSearch = undefined;
  await expectText("#loan-list", "No open offers right now");
  await shot("loans-empty");

  const a = await net.offer(primary, 71n, borrowUsdc);
  const b = await net.offer(other, 72n, borrowSol);
  const c = await net.offer(other, 73n, lendUsdc);
  const d = await net.offer(partner, 74n, lendSol);
  const e = await net.offer(other, 75n, unusual);
  const running = await net.offer(other, 76n, borrowSol);
  await running.accept(partner);
  const gone = await net.offer(other, 77n, borrowSol);
  await gone.cancel();
  // Anybody can make accounts like these. They must not hide the real offers.
  net.set(stranger, { owner: LOAN, data: Buffer.alloc(129) });
  const broken = Buffer.from(a.data);
  broken[119] ^= 1;
  net.set(recipient, { owner: LOAN, data: broken });

  await press("Refresh loans");
  await visible(".loan-row");
  assert.equal(await p.getByRole("heading", { level: 1 }).innerText(), "Loans");
  assert.equal(await text("#wallet-open"), "Connect wallet");
  assert.equal(await p.locator("main :is(form,input):visible").count(), 0);
  const order = p.getByRole("combobox", { name: "Sort by" });
  const filter = p.getByRole("combobox", { name: "Show" });
  const shows = async (...loans) =>
    assert.deepEqual(
      await rows(p),
      loans.map((l) => l.key),
    );
  assert.equal(await order.inputValue(), "largest");
  assert.equal(await filter.inputValue(), "all");
  // SOL and USDC take turns: 10.1 SOL, 505 USDC, 3 SOL, 240 USDC, then the rest.
  await shows(d, c, a, b, e);
  await order.selectOption("shortest");
  await shows(e, b, a, d, c);
  const row = (loan) =>
    p.locator('.loan-row[href="/loans/' + loan.key + '"]').innerText();
  const facts = async (loan, ...parts) => {
    const shown = (await row(loan)).replace(/\s+/g, " ");
    for (const part of parts)
      assert(shown.includes(part), part + " in " + shown);
  };
  await facts(
    a,
    "Wants to borrow 125 USDC",
    "Collateral 3 SOL",
    "Repayment · 5.6% 132 USDC",
    "Time to repay 7 days",
    "Open",
  );
  await facts(b, "Wants to borrow 2 SOL", "Collateral 240 USDC", "2 days");
  await facts(c, "Wants to lend 500 USDC", "Collateral 5 SOL", "2% 510 USDC");
  await facts(d, "Wants to lend 10 SOL", "10% 11 SOL", "14 days");
  await facts(e, "200% 3 SOL", "1 minute", "Unusual terms. Check them.");
  assert(!(await row(a)).includes("Unusual"));

  // Order and filter only change the view. They read nothing.
  const searches = net.searches;
  await order.focus();
  await p.keyboard.press("l"); // Native select typeahead for Longest time.
  assert.equal(await order.inputValue(), "longest");
  await shows(c, d, a, b, e);
  await order.selectOption({ label: "Lowest interest" });
  await shows(c, b, a, d, e);
  await order.selectOption({ label: "Highest interest" });
  await shows(e, d, a, b, c);
  await filter.selectOption({ label: "I can lend SOL" });
  await shows(e, b);
  await filter.selectOption({ label: "I can lend USDC" });
  await shows(a);
  await filter.selectOption({ label: "I can borrow SOL" });
  await shows(d);
  await filter.selectOption({ label: "I can borrow USDC" });
  await shows(c);
  assert.equal(net.searches, searches);
  await c.cancel();
  await click("#loan-refresh");
  await expectText("#loan-list", "No matching offers");
  await expectText("#loan-list", "Choose another filter");
  await filter.selectOption("all");
  await shows(e, d, a, b);

  // The choice survives a refresh, a reload and another page.
  await filter.selectOption("lender-0");
  await click("#loan-refresh");
  await expectText("#loan-refresh", "Refresh");
  await shows(e, b);
  await visit();
  await visible(".loan-row");
  assert.equal(await order.inputValue(), "dearest");
  assert.equal(await filter.inputValue(), "lender-0");
  await shows(e, b);
  await click("#mine-link");
  await expectText("#loan-list", "Find your loans");
  assert(!(await filter.isVisible()));
  await click("#market-link");
  await visible(".loan-row");
  await shows(e, b);
  await filter.selectOption("all");
  await order.selectOption("shortest");
  await shot("loans");
  await p.setViewportSize(mobile);
  await shot("mobile-loans");
  await p.setViewportSize(tablet);
  await shot("tablet-loans");
  await p.setViewportSize(narrow);
  await shot("narrow-loans", false);
  await p.setViewportSize(dimensions);

  // One server that does not know a loan, or does not answer, hides nothing.
  const refresh = async () => {
    await click("#loan-refresh");
    await expectText("#loan-refresh", "Refresh");
  };
  for (const server of ["rpc", "witness"]) {
    net.missing[server].add(b.key);
    await refresh();
    await shows(e, b, a, d);
    net.missing[server].clear();
    net.fail.search = server;
    await refresh();
    await shows(e, b, a, d);
    await expectText("#loan-intro", "One server did not answer.");
    net.fail.search = undefined;
  }
  await p.route(
    "**/witness",
    (route) =>
      route.fulfill({
        status: 503,
        headers: { "X-Solo-Verification": "unconfigured" },
      }),
    { times: 1 },
  );
  await refresh();
  await shows(e, b, a, d);
  // A second server that was never set up is no failure.
  assert(!(await text("#loan-intro")).includes("did not answer"));

  // No server answers: the old list stays, with a reason and a way to try again.
  net.fail.search = true;
  await click("#loan-refresh");
  await expectText("#loan-progress", "Devnet RPC returned HTTP");
  await shows(e, b, a, d);
  await shot("loans-error");
  await visit();
  await expectText("#loan-progress", "Try again");
  assert.equal(await list.isVisible(), false);
  net.fail.search = undefined;
  await press("Try again");
  await visible(".loan-row");
  assert(!(await p.isVisible("#loan-progress")));
  net.fail.network = true;
  await click("#loan-refresh");
  await expectText("#loan-progress", "not Solana devnet");
  net.fail.network = false;
  await press("Try again");
  await expectText("#loan-refresh", "Refresh");

  // More loans than one request may read.
  await net.usdc(other, 50_000n * COIN);
  for (let id = 100n; id < 122n; id++) await net.offer(other, id, borrowSol);
  await refresh();
  assert.equal(await p.locator(".loan-row").count(), 26);

  // The own offer is marked, and a row opens the loan.
  await connect();
  await expectText('.loan-row .pill[data-tone="active"]', "Your offer");
  await facts(a, "Your offer");
  assert.equal(
    await p
      .locator(".loan-row .pill")
      .filter({ hasText: "Your offer" })
      .count(),
    1,
  );
  await p.locator('.loan-row[href="/loans/' + d.key + '"]').focus();
  await p.keyboard.press("Enter");
  await expectText("#loan-head", "Offer to lend 10 SOL");
  assert.equal(new URL(p.url()).pathname, "/loans/" + d.key);

  // The loan page while it loads, and when it cannot load.
  net.slowClock = 600;
  await visit();
  await expectText("#loan-progress", "Loading from devnet…");
  assert(!(await p.isVisible("#loan-details")));
  await expectText("#loan-head", "Offer to lend 10 SOL");
  net.slowClock = 0;
  net.fail.clock = true;
  await visit();
  await expectText("#loan-progress", "Could not open this loan.");
  await expectText("#loan-progress", "Devnet RPC returned HTTP");
  assert(!(await p.isVisible("#loan-details")));
  await p.setViewportSize(mobile);
  await shot("mobile-loan-error");
  await p.setViewportSize(dimensions);
  net.fail.clock = false;
  await press("Try again");
  await expectText("#loan-head", "Offer to lend 10 SOL");
  await p.evaluate(() => {
    Object.defineProperty(navigator, "clipboard", {
      configurable: true,
      value: {
        writeText: async (value) => {
          window.copiedLink = value;
        },
      },
    });
  });
  await click("#copy-loan");
  await expectText("#copy-loan", "Loan link copied");
  assert.equal(
    await p.evaluate(() => window.copiedLink),
    base + "/loans/" + d.key,
  );

  // Old links to offers for one wallet show all offers.
  await visit(base + "/loans/offers");
  await visible(".loan-row");
  assert.deepEqual(await p.evaluate(() => window.approvals), []);

  // Direct links to something that is not a loan.
  await visit(base + "/loans/" + stranger);
  await expectText("#loan-progress", "Invalid Solo Loan account");
  assert(!(await p.isVisible("#loan-details")));
  await visit(base + "/loans/" + partner);
  await expectText("#loan-progress", "No loan of Solo Loan v2");
  await done();
});

test("my loans: roles, states, order and phone width", async (t) => {
  const net = await funded();
  const {
    base,
    click,
    done,
    expectRoutes,
    expectText,
    p,
    press,
    shot,
    switchTo,
    traceRoutes,
    visible,
    visit,
  } = await open(t, net);
  const now = net.now;
  await net.offer(primary, 1n, borrowUsdc);
  const active = await net.offer(primary, 2n, borrowSol);
  await active.accept(partner);
  const lent = await net.offer(other, 3n, lendUsdc);
  net.now = now - 40n * 86400n;
  const overdue = await net.offer(primary, 4n, lendSol);
  await overdue.accept(partner);
  const defaulted = await net.offer(primary, 5n, borrowSol);
  await defaulted.accept(partner);
  net.now = now - 3n * 86400n;
  await defaulted.claim();
  net.now = now - 2n * 86400n;
  const repaid = await net.offer(primary, 6n, borrowSol);
  await repaid.accept(partner);
  await repaid.repay(primary);
  await net.act(
    ix.payUsdc(repaid.key, primary),
    ix.paySol(repaid.key, partner),
    ix.refund(repaid.key, primary),
  );
  const cancelled = await net.offer(primary, 7n, lendUsdc);
  net.now = now - 86400n;
  await cancelled.cancel();
  // One wallet on both sides is allowed.
  net.now = now;
  const both = await net.offer(primary, 8n, borrowUsdc);
  await both.accept(primary);

  await visit(base + "/loans/mine");
  await visible(".loan-empty");
  const order = p.getByRole("combobox", { name: "Sort by" });
  assert.equal(await order.inputValue(), "current");
  await click(".loan-empty button");
  await click(".wallet-phantom");
  await visible(".loan-row");
  await order.selectOption("recent");
  for (const [label, tone] of [
    ["Open", "open"],
    ["Active", "active"],
    ["Overdue", "danger"],
    ["Defaulted", "danger"],
    ["Repaid", "success"],
    ["Cancelled", "closed"],
  ])
    await expectText('.loan-row .pill[data-tone="' + tone + '"]', label);
  const row = async (loan) =>
    (
      await p.locator('.loan-row[href="/loans/' + loan.key + '"]').innerText()
    ).replace(/\s+/g, " ");
  assert.match(await row(active), /^Borrower 2 SOL .*Repayment due 20/);
  assert.match(await row(overdue), /^Lender 10 SOL /);
  assert.match(await row(both), /^Borrower and Lender /);
  // The borrower kept the loan, and the collateral belongs to the lender.
  assert(!(await row(defaulted)).includes("ready to withdraw"));
  assert.match(await row(cancelled), /Your funds are ready to withdraw/);
  assert(!(await row(repaid)).includes("ready to withdraw"));
  assert.equal(await p.locator(".loan-row").count(), 7);
  assert(!(await rows(p)).includes(lent.key));

  const statuses = () => p.locator(".loan-row .pill").allTextContents();
  assert.deepEqual((await statuses()).slice(0, 3), [
    "Cancelled",
    "Repaid",
    "Defaulted",
  ]);
  await order.selectOption("current");
  assert.deepEqual(await statuses(), [
    "Overdue",
    "Active",
    "Active",
    "Open",
    "Cancelled",
    "Repaid",
    "Defaulted",
  ]);
  await order.selectOption("status");
  const byStatus = await statuses();
  assert.deepEqual(byStatus, [...byStatus].sort());
  await click("#loan-refresh");
  await expectText("#loan-refresh", "Refresh");
  assert.deepEqual(await statuses(), byStatus);
  await shot("loan-statuses");
  await p.setViewportSize(mobile);
  await shot("mobile-loan-statuses");
  await p.setViewportSize(narrow);
  await shot("narrow-loan-statuses");
  await p.setViewportSize(dimensions);

  // A refresh keeps the rows on screen, and the same link does not load again.
  await traceRoutes();
  await click("#mine-link");
  await expectRoutes();
  assert(
    await p.evaluate(() => {
      document.querySelector("#loan-refresh").click();
      return (
        !document.querySelector("#loan-list").hidden &&
        !!document.querySelector(".loan-row")
      );
    }),
  );
  await expectText("#loan-refresh", "Refresh");
  await visit();
  await visible(".loan-row");
  assert.equal(await order.inputValue(), "status");

  // The other side of the same loans, also when one server knows none of them.
  for (const l of [active, overdue, defaulted, repaid])
    net.missing.rpc.add(l.key);
  await switchTo(partner);
  await p.waitForFunction(
    () => document.querySelectorAll(".loan-row").length === 4,
  );
  assert.match(await row(active), /^Lender /);
  assert.match(await row(overdue), /^Borrower /);
  net.missing.rpc.clear();
  await switchTo(recipient);
  await expectText("#loan-list", "No loans for this wallet");
  net.fail.search = true;
  await switchTo(primary);
  await expectText("#loan-progress", "Devnet RPC returned HTTP");
  assert.equal(await p.locator(".loan-row").count(), 0);
  net.fail.search = undefined;
  await press("Try again");
  await visible(".loan-row");
  assert.deepEqual(await p.evaluate(() => window.approvals), []);
  await done();
});

test("an order chosen before the wallet connects stays", async (t) => {
  const net = await funded();
  const { base, click, done, p, visible, visit } = await open(t, net);
  await net.offer(primary, 1n, borrowUsdc);
  await visit(base + "/loans/mine");
  await visible(".loan-empty");
  const order = p.getByRole("combobox", { name: "Sort by" });
  await order.selectOption("recent");
  await click(".loan-empty button");
  await click(".wallet-phantom");
  await visible(".loan-row");
  assert.equal(await order.inputValue(), "recent");
  await done();
});

// The id of a new loan is random, so take it from the signed message.
async function createdLoan(asked, maker, terms) {
  const create = asked.at(-1).instructions.at(-1);
  const id = create.data.readBigUInt64LE(1);
  const [key] = await loanAddress(maker, id);
  return Object.assign(
    [ix.createAta(maker, key), ix.create(maker, id, terms)],
    { key },
  );
}

test("four kinds of new offers with the exact signed message", async (t) => {
  const net = await funded();
  const {
    asked,
    base,
    click,
    compact,
    connect,
    done,
    expectRoutes,
    expectText,
    fullDetails,
    p,
    signs,
    text,
    traceRoutes,
    values,
    visible,
    visit,
  } = await open(t, net);
  await visit(base + "/loans/new");
  await connect();
  const deposit = rent(129) + rent(165);
  const ids = new Set();
  for (const offer of [
    {
      side: "borrower",
      coin: "SOL",
      amount: "0.1",
      collateral: "25",
      interest: "5",
      term: "7",
      terms: {
        side: BORROWER,
        kind: IN_SOL,
        P: SOL / 10n,
        C: 25n * COIN,
        R: 105_000_000n,
        T: 7 * DAY,
      },
      summary: ["25 USDC", "0.1 SOL", "25 USDC", "5% · 0.005 SOL", "0.105 SOL"],
      costs: ["0.001 SOL", "0.101 SOL"],
      title: "Offer to borrow",
      facts: [
        "Collateral you lock now\n25 USDC",
        "You receive when accepted\n0.1 SOL",
        "You repay once\n0.105 SOL · 5%",
        "7 days from the accept",
        "If you miss the deadline, the lender can claim your collateral.",
      ],
      head: "Offer to borrow 0.1 SOL",
    },
    {
      side: "borrower",
      coin: "USDC",
      amount: "125.000001",
      collateral: "3.000000001",
      interest: "2.35",
      term: "14",
      terms: {
        side: BORROWER,
        kind: IN_USDC,
        P: 125_000_001n,
        C: 3_000_000_001n,
        // Interest and fee round up to the next unit.
        R: 125_000_001n + 2_937_501n,
        T: 14 * DAY,
      },
      summary: [
        "3.000000001 SOL",
        "125.000001 USDC",
        "3.000000001 SOL",
        "2.35% · 2.937501 USDC",
        "127.937502 USDC",
      ],
      costs: ["1.250001 USDC", "126.250002 USDC"],
      title: "Offer to borrow",
      facts: [
        "Collateral you lock now\n3.000000001 SOL",
        "14 days from the accept",
      ],
      head: "Offer to borrow 125.000001 USDC",
    },
    {
      side: "lender",
      coin: "SOL",
      amount: "10",
      collateral: "1500",
      interest: "10",
      term: "30",
      terms: {
        side: LENDER,
        kind: IN_SOL,
        P: 10n * SOL,
        C: 1500n * COIN,
        R: 11n * SOL,
        T: 30 * DAY,
      },
      summary: ["10.1 SOL", "10 SOL", "1500 USDC", "10% · 1 SOL", "11 SOL"],
      costs: ["0.1 SOL", "10.1 SOL"],
      title: "Offer to lend",
      facts: [
        "You lock now\n10.1 SOL",
        "Lent to the borrower\n10 SOL",
        "Includes 1% fee\n0.1 SOL",
        "You get back\n11 SOL · 10%",
        "Or, if unpaid\n1500 USDC",
        "Repayment is not guaranteed.",
      ],
      head: "Offer to lend 10 SOL",
    },
    {
      side: "lender",
      coin: "USDC",
      amount: "500",
      collateral: "5",
      interest: "0",
      term: "custom",
      duration: ["36", "3600"],
      terms: {
        side: LENDER,
        kind: IN_USDC,
        P: 500n * COIN,
        C: 5n * SOL,
        R: 500n * COIN,
        T: 36 * 3600,
      },
      summary: ["505 USDC", "500 USDC", "5 SOL", "0% · 0 USDC", "500 USDC"],
      costs: ["5 USDC", "505 USDC"],
      title: "Offer to lend",
      facts: ["You lock now\n505 USDC", "1 day 12 hours from the accept"],
      head: "Offer to lend 500 USDC",
    },
  ]) {
    const { terms } = offer;
    const usdcBefore = await net.usdcOf(primary),
      solBefore = net.solOf(primary);
    await click('input[name="side"][value="' + offer.side + '"]');
    await p.selectOption("#principal-asset", offer.coin);
    await p.fill("#principal", offer.amount);
    await p.fill("#collateral", offer.collateral);
    await p.fill("#interest", offer.interest);
    await click('input[name="term"][value="' + offer.term + '"]');
    if (offer.duration) {
      await p.fill("#loan-duration", offer.duration[0]);
      await p.selectOption("#duration-unit", offer.duration[1]);
    }
    assert.deepEqual(await values("#offer-summary"), offer.summary);
    assert.deepEqual(await values("#lender-summary"), offer.costs);
    const lends = offer.side === "lender";
    assert.equal(
      await text("#principal-label"),
      lends ? "Amount to lend" : "Amount to borrow",
    );
    await expectText(
      "#form-risk",
      lends ? "Repayment is not guaranteed" : "the lender can claim your",
    );
    await click("#review-offer");
    await visible("#review");
    const locked = lends ? terms.P + feeOf(terms.P) : terms.C;
    const inSol = lends === (terms.kind === IN_SOL);
    const total = deposit + 5000n + (inSol ? locked : 0n);
    const decimal = (n) =>
      (n / SOL + "." + String(n % SOL).padStart(9, "0")).replace(/\.?0+$/, "");
    await compact(
      offer.title,
      ...offer.facts,
      "until you cancel it",
      "Account rent",
      decimal(deposit) + " SOL",
      ...(inSol ? ["Est. total SOL debit", decimal(total) + " SOL"] : []),
    );
    // Only the person who can lose the collateral gets this explanation.
    assert.equal(await p.isVisible("#risk-info"), !lends);
    await fullDetails(primary, "Only when somebody accepts it", "receipt");
    await traceRoutes();
    await signs(primary, () => createdLoan(asked, primary, terms));
    const loan = await createdLoan(asked, primary, terms);
    await expectText("#status", "Loan offer created.");
    await expectRoutes(["replaceState", "/loans/" + loan.key]);
    await expectText("#loan-head", offer.head);
    await expectText('#phase[data-tone="open"]', "Open");
    await expectText("#loan-actions", "Your offer is open.");
    assert.equal(p.url(), base + "/loans/" + loan.key);
    assert.deepEqual(await p.locator("#loan-actions button").allInnerTexts(), [
      "Cancel offer",
    ]);
    // What the network holds now.
    assert.equal(net.solOf(primary), solBefore - total);
    assert.equal(await net.usdcOf(primary), usdcBefore - (inSol ? 0n : locked));
    assert.equal(await net.usdcOf(loan.key), inSol ? 0n : locked);
    ids.add(loan.key);
    await click("#market-link");
    await click("#new-loan");
    assert.equal(await p.inputValue("#principal"), "");
  }
  assert.equal(ids.size, 4);
  await click("#back-loans");
  await visible(".loan-row");
  assert.equal(await p.locator(".loan-row").count(), 4);
  await done();
});

test("offer form: help, wrong values, limits and layout", async (t) => {
  const net = await funded();
  const {
    account,
    base,
    cancelReview,
    checkHelp,
    click,
    done,
    expectText,
    p,
    prompts,
    shot,
    text,
    values,
    visible,
    visit,
  } = await open(t, net);
  await visit(base + "/loans/new");
  await visible("#loan-form");
  assert(!(await p.isVisible("#sort-control")));
  // Values typed before connecting stay.
  assert.equal(await text("#review-offer"), "Connect wallet");
  await p.fill("#principal", "45");
  await click("#review-offer");
  await click(".wallet-phantom");
  await account(primary);
  assert.equal(await p.inputValue("#principal"), "45");
  assert.equal(await text("#review-offer"), "Review offer");
  assert(!(await text("#loan-form")).includes(primary));

  const info = p.getByRole("button", { name: "How full-term interest works" });
  assert(!(await p.isVisible("#interest-help")));
  await info.focus();
  await p.keyboard.press("Enter");
  await expectText("#interest-help", "not an annual rate");
  await checkHelp("interest-help");
  await expectText("#rounding", "0.000000001 SOL");
  await visible('[aria-controls="interest-help"][aria-expanded="true"]');
  await p.keyboard.press("Escape");
  await visible('[aria-controls="interest-help"][aria-expanded="false"]');
  assert(await info.evaluate((b) => document.activeElement === b));
  await p.fill("#principal", "1.000000001");
  await p.fill("#collateral", "220");
  await p.fill("#interest", "5");
  await expectText("#lender-summary", "0.010000001 SOL");
  await expectText("#offer-summary", "1.050000002 SOL");

  // The two coins are always different.
  await p.selectOption("#principal-asset", "USDC");
  assert.equal(await p.inputValue("#collateral-asset"), "SOL");
  await p.selectOption("#collateral-asset", "USDC");
  assert.equal(await p.inputValue("#principal-asset"), "SOL");
  await p.selectOption("#collateral-asset", "SOL");
  assert.equal(await p.inputValue("#principal-asset"), "USDC");
  // More decimals than USDC has.
  await expectText("#principal-error", "at most 6 decimal places");
  await click("#review-offer");
  assert(!(await p.isVisible("#review")));
  await p.fill("#principal", "0.000001");
  await p.fill("#interest", "0.01");
  await expectText("#offer-summary", "0.000002 USDC");
  await click('[aria-controls="interest-help"]');
  await expectText("#rounding", "0.000001 USDC");
  await p.keyboard.press("Escape");
  for (const bad of ["-1", "1.234", "1e3", "9999999999999999999999"]) {
    await p.fill("#interest", bad);
    await visible("#interest-error");
    assert.equal((await values("#offer-summary")).at(-1), "—");
    await click("#review-offer");
    assert.equal(await p.isVisible("#review"), false);
    assert.equal(
      await p.locator("#interest").evaluate((e) => e.validity.customError),
      true,
    );
  }
  await p.fill("#interest", "5");
  for (const [id, bad] of [
    ["principal", "0"],
    ["principal", "abc"],
    // The fee no longer fits next to this amount.
    ["principal", "18364758544493"],
    ["collateral", "0"],
    ["collateral", "-3"],
  ]) {
    const good = await p.inputValue("#" + id);
    await p.fill("#" + id, bad);
    await visible("#" + id + "-error");
    await click("#review-offer");
    assert(!(await p.isVisible("#review")), id + " " + bad);
    await p.fill("#" + id, good);
    assert(!(await p.isVisible("#" + id + "-error")));
  }

  // The time to repay.
  await p.selectOption("#principal-asset", "SOL");
  await p.fill("#principal", "0.1");
  await p.fill("#collateral", "25");
  const term = (value) => click('input[name="term"][value="' + value + '"]');
  await expectText("#term-hint", "starts when somebody accepts");
  await term("custom");
  await p.fill("#loan-duration", "59");
  await p.selectOption("#duration-unit", "60");
  await expectText("#term-hint", "very short");
  await p.fill("#loan-duration", "60");
  await p.waitForFunction(
    () => !document.querySelector("#term-hint").textContent.includes("short"),
  );
  await p.selectOption("#duration-unit", "86400");
  for (const bad of ["366", "0", "1.5", ""]) {
    await p.fill("#loan-duration", bad);
    await click("#review-offer");
    assert(!(await p.isVisible("#review")), "days " + bad);
  }
  await p.fill("#loan-duration", "365");
  await click("#review-offer");
  await visible("#review");
  await expectText("#review-summary", "365 days from the accept");
  await click("#risk-info");
  await checkHelp("risk-help");
  await expectText("#risk-help", "lender can claim it");
  await p.keyboard.press("Escape");
  assert(await p.isVisible("#review"));
  await cancelReview();
  await p.locator('input[name="term"]:checked').press("ArrowLeft");
  assert(await p.isChecked('input[name="term"][value="30"]'));
  assert(!(await p.isVisible("#loan-duration")));

  await shot("loan-create");
  for (const [size, name] of [
    [mobile, "mobile-loan-create"],
    [narrow, "narrow-loan-create"],
    [tablet, "tablet-loan-create"],
  ]) {
    await p.setViewportSize(size);
    await shot(name);
  }
  await p.setViewportSize(mobile);
  await expectText("#mobile-total", "You’ll repay 0.105 SOL");
  for (const [help, says] of [
    ["fee-policy", "goes to the treasury"],
    ["collateral-help", "You lock this amount now"],
    ["interest-help", "applies once over the entire loan term"],
  ]) {
    await click('[aria-controls="' + help + '"]');
    await expectText("#" + help, says);
    await checkHelp(help);
    await p.keyboard.press("Escape");
  }
  await click('input[name="side"][value="lender"]');
  await expectText("#mobile-total", "You’ll get back 0.105 SOL");
  await click('[aria-controls="collateral-help"]');
  await expectText("#collateral-help", "The borrower locks this amount");
  await p.keyboard.press("Escape");
  await shot("mobile-loan-create-lend");
  await click("#review-offer");
  await visible("#review");
  await shot("mobile-loan-review");
  await click('[aria-controls="rent-help"]');
  await expectText("#rent-help", "Solana locks SOL");
  await checkHelp("rent-help");
  await p.keyboard.press("Escape");
  assert(await p.isVisible("#review"));
  await click("#review-details summary");
  await p.locator("#review-text").scrollIntoViewIfNeeded();
  await shot("mobile-loan-review-details");
  await p.setViewportSize({ width: 320, height: 640 });
  assert(
    await p
      .locator("#review")
      .evaluate((el) => el.scrollWidth <= el.clientWidth),
  );
  await p.setViewportSize(dimensions);
  await cancelReview();
  assert.equal(await prompts(), 0);
  assert.equal(net.sends, 0);
  await done();
});

test("a new offer is only sent as reviewed, and never twice", async (t) => {
  const net = await funded();
  await net.usdc(primary, 5n * COIN);
  const {
    account,
    base,
    click,
    confirm,
    connect,
    done,
    expectRoutes,
    expectText,
    p,
    pendingRaw,
    prompts,
    shot,
    switchTo,
    text,
    traceRoutes,
    visible,
    visit,
  } = await open(t, net);
  await visit(base + "/loans/new");
  await connect();
  await p.fill("#principal", "0.1");
  await p.fill("#collateral", "25");
  await p.fill("#interest", "5");
  await click('input[name="term"][value="30"]');
  await click("#review-offer");
  await expectText("#status", "Not enough devnet USDC. This needs 25 USDC.");
  await expectText("#status", "Add 20 USDC");
  await net.usdc(primary, 300n * COIN);
  net.fund(primary, rent(129));
  await click("#retry-action");
  await expectText("#status", "Keep enough SOL for deposits and network fees");
  net.fund(primary, 100n * SOL);
  await net.usdc(primary, 300n * COIN, { frozen: true });
  await click("#retry-action");
  await expectText("#status", "Your USDC account is frozen");
  await net.usdc(primary, 300n * COIN);
  net.fail.simulation = { InstructionError: [0, { Custom: 8 }] };
  await click("#retry-action");
  await expectText("#status", "Simulation failed");
  net.fail.simulation = undefined;
  assert(!(await p.isVisible("#review")));
  assert.equal(await prompts(), 0);

  const review = async () => {
    await click("#review-offer");
    await visible("#review");
  };
  const noSend = async (reason) => {
    await confirm();
    await expectText("#status", reason);
    assert.equal(net.sends, 0);
    assert.equal(await pendingRaw(), null);
  };
  // The wallet refuses. The form keeps its values.
  await click("#retry-action");
  await visible("#review");
  await p.evaluate(() => {
    window.rejectLoan = true;
  });
  await noSend("Wallet rejected the signature request. Nothing was sent.");
  assert(!(await text("#status")).includes("SIGNER_INTERNAL"));
  await expectText("#retry-action", "Review again");
  assert.equal(await p.inputValue("#interest"), "5");
  assert.equal(await p.inputValue("#principal"), "0.1");
  assert(!(await p.isVisible("#transaction")));
  await p.evaluate(() => {
    window.rejectLoan = false;
  });
  // The page, the form or the network differs from what was reviewed.
  const before = await prompts();
  await review();
  await p.evaluate(() => {
    document.querySelector("#review-summary dd").textContent = "0 USDC";
  });
  await noSend("Review details changed");
  await review();
  await p.evaluate(() => {
    document.querySelector("#principal").value = "0.2";
  });
  await noSend("action changed");
  await p.fill("#principal", "0.1");
  await review();
  net.fail.network = true;
  await noSend("not Solana devnet");
  net.fail.network = false;
  await review();
  net.fail.blockhash = true;
  await noSend("blockhash could not be verified");
  net.fail.blockhash = false;
  assert.equal(await prompts(), before);
  // The wallet returns something else.
  for (const [mode, error] of [
    ["alterMessage", "changed the transaction message"],
    ["invalidSignature", "Could not verify the wallet signature"],
  ]) {
    await review();
    await p.evaluate((mode) => {
      window[mode] = true;
    }, mode);
    await noSend(error);
    await p.evaluate((mode) => {
      window[mode] = false;
    }, mode);
  }
  const hold = async () => {
    await p.evaluate(() => {
      window.pauseApproval = true;
    });
    await confirm();
    await p.waitForFunction(() => !!window.releaseApproval);
    await expectText("#status", "Awaiting wallet approval");
  };
  const release = () =>
    p.evaluate(() => {
      window.pauseApproval = false;
      window.releaseApproval();
      delete window.releaseApproval;
    });
  const idle = () =>
    p.waitForFunction(() => !document.querySelector("#wallet-open").disabled);
  await review();
  await hold();
  net.fail.network = true;
  await release();
  await expectText("#status", "not Solana devnet");
  net.fail.network = false;
  assert.equal(net.sends, 0);

  // A signature that returns after the page or the account changed is thrown away.
  await review();
  await hold();
  await click("#back-loans");
  await expectText("#loan-list", "No open offers");
  await release();
  await idle();
  assert.equal(p.url(), base + "/loans");
  const fill = async () => {
    await p.fill("#principal", "0.12");
    await p.fill("#collateral", "10");
    await p.fill("#interest", "3");
  };
  await click("#new-loan");
  await fill();
  await review();
  await hold();
  await p.evaluate((key) => window.switchWallet(key), other);
  await release();
  await idle();
  await account(other);
  assert.equal(net.sends, 0);
  assert.equal(await pendingRaw(), null);
  await switchTo(primary);

  // Without storage a lost answer could never be checked, so nothing starts.
  await fill();
  const asks = await p.evaluate(() => {
    const setItem = Storage.prototype.setItem;
    window.restoreStorage = () => {
      Storage.prototype.setItem = setItem;
    };
    Storage.prototype.setItem = () => {
      throw Error("STORAGE_INTERNAL");
    };
    return window.approvals.length;
  });
  await click("#review-offer");
  await expectText("#status", "Allow site storage");
  assert(!(await text("#status")).includes("STORAGE_INTERNAL"));
  assert(!(await p.isVisible("#review")));
  assert.equal(await prompts(), asks);
  assert.equal(await p.inputValue("#principal"), "0.12");
  await p.evaluate(() => window.restoreStorage());
  await click("#dismiss-notice");

  // Lost answer after sending: check the same signature, never send again before the
  // outcome is known.
  await p.setViewportSize(mobile);
  net.fail.submission = true;
  await traceRoutes();
  await review();
  await confirm();
  await expectText("#status", "Confirmation is uncertain");
  await visible("#check-pending");
  assert.equal(net.sends, 1);
  await expectRoutes();
  assert.equal(await p.inputValue("#principal"), "0.12");
  assert(!(await p.isVisible("#retry-action")));
  await shot("mobile-pending-review");
  await click("#review-offer");
  await expectText("#status", "previous transaction is unresolved");
  await click("#check-pending");
  await expectText("#status", "Previous transaction failed");
  assert.equal(net.sends, 1);
  net.fail.submission = false;
  await p.setViewportSize(dimensions);
  await done();
});

test("after a new offer: failed reading, reload, recovery and Back", async (t) => {
  const net = await funded();
  const {
    asked,
    base,
    click,
    confirm,
    connect,
    done,
    expectRoutes,
    expectText,
    p,
    pendingRaw,
    shot,
    traceRoutes,
    visible,
    visit,
  } = await open(t, net);
  await visit(base + "/loans");
  await connect();
  await click("#new-loan");
  await p.fill("#principal", "0.1");
  await p.fill("#collateral", "25");
  await p.fill("#interest", "5");
  await p.evaluate(() => {
    document.querySelector("#review-offer").click();
    document.querySelector("#review-offer").click();
  });
  await visible("#review");
  await traceRoutes();
  await p.evaluate(() => {
    window.pauseApproval = true;
  });
  await confirm();
  await p.waitForFunction(() => !!window.releaseApproval);
  // The wallet reports the same account again. That is no change.
  await p.evaluate((key) => {
    window.switchWallet(key);
    window.pauseApproval = false;
    window.releaseApproval();
    delete window.releaseApproval;
  }, primary);
  await expectText("#announcement", "Submitted.");
  await expectRoutes();
  assert.equal(await p.inputValue("#principal"), "0.1");
  net.fail.clock = true;
  await expectText("#status", "Transaction confirmed; updating details.");
  await visible("#retry-details");
  const { key } = await createdLoan(asked, primary, {
    ...borrowSol,
    P: SOL / 10n,
  });
  await expectRoutes(["replaceState", "/loans/" + key]);
  assert(!(await p.isVisible("#loan-form")));
  await expectText("#loan-head", "Loan offer created");
  await expectText("#phase", "Confirmed");
  await expectText("#loan-facts", "0.105 SOL");
  await expectText("#confirmed-address", key);
  await expectText("#sync-message", "without signing again");
  assert.equal(await p.inputValue("#account"), primary);
  assert.equal(await p.locator("#loan-actions button").count(), 0);
  assert.equal(net.sends, 1);
  const explorerLink = await p.getAttribute("#transaction", "href");
  assert.match(explorerLink, /explorer.solana.com\/tx\/.*cluster=devnet/);
  await shot("creation-read-failure");
  await p.setViewportSize(mobile);
  await shot("mobile-creation-read-failure");
  net.fail.clock = false;
  await click("#retry-details");
  await expectText("#status", "Loan offer created.");
  assert.equal(await p.getAttribute("#transaction", "href"), explorerLink);
  await p.setViewportSize(dimensions);
  await expectRoutes(["replaceState", "/loans/" + key]);
  await expectText('#phase[data-tone="open"]', "Open");
  await expectText("#loan-actions", "Cancel offer");
  await shot("loan-created");
  assert.equal(net.sends, 1);
  await p.goBack();
  await visible(".loan-row");
  assert.equal(p.url(), base + "/loans");
  await p.goForward();
  await expectText("#loan-actions", "Cancel offer");
  await visit();
  await expectText("#loan-actions", "Cancel offer");

  // A saved creation can be checked from another page without a forced redirect.
  const signature = "1".repeat(64);
  net.status(signature);
  await visit(base + "/loans/mine");
  await visible(".loan-row");
  await p.evaluate(
    ([key, record]) => localStorage.setItem(key, JSON.stringify(record)),
    [
      PENDING_KEY,
      {
        signature,
        lastValidBlockHeight: 100,
        summary: "Create loan offer\nLoan: " + key,
      },
    ],
  );
  await visit();
  await expectText("#pending-context", "Loan");
  const requests = await p.evaluate(() => window.connectionRequests.length);
  assert.equal(requests, 0);
  await click("#check-pending");
  await expectText("#recovered", "Open loan");
  assert.equal(await p.getAttribute("#recovered", "href"), "/loans/" + key);
  assert.equal(p.url(), base + "/loans/mine");
  assert.equal(await pendingRaw(), null);
  await click("#recovered");
  await visible("#loan-details");
  assert.equal(new URL(p.url()).pathname, "/loans/" + key);
  assert.equal(net.sends, 1);
  assert.deepEqual(await p.evaluate(() => window.approvals), []);
  await done();
});

test("accept offers as lender and as borrower with the exact signed message", async (t) => {
  const net = await funded();
  const {
    click,
    compact,
    done,
    expectText,
    fullDetails,
    openLoan,
    p,
    press,
    shot,
    signs,
    text,
    visible,
  } = await open(t, net);
  const start = net.now;

  // As lender, SOL. The loan runs from the accept, not from the offer.
  const sol = await net.offer(primary, 1n, borrowSol);
  net.now = start + 500n;
  await openLoan(sol.key);
  await expectText("#loan-head", "Offer to borrow 2 SOL");
  await expectText("#loan-actions", "You can lend to this borrower.");
  await expectText(
    "#loan-actions",
    "You pay 2.02 SOL (the loan and the 1% fee)",
  );
  await expectText("#loan-actions", "get 2.1 SOL back, or the collateral");
  assert.deepEqual(await p.locator("#loan-actions button").allInnerTexts(), [
    "Connect wallet",
  ]);
  await shot("offer-disconnected");
  await openLoan(sol.key, partner);
  const terms = await text("#loan-facts");
  for (const part of [
    "2 SOL",
    "240 USDC",
    "2.1 SOL · 5% interest",
    "2 days from the accept",
    "0.02 SOL",
    "1 SOL = 120.00 USDC",
  ])
    assert(terms.includes(part), part);
  assert(!terms.includes("Repayment deadline"));
  const treasury = net.solOf(TREASURY),
    borrower = net.solOf(primary),
    lender = net.solOf(partner);
  await press("Lend 2 SOL");
  await visible("#review");
  await compact(
    "Lend to this borrower",
    "You pay now\n2.02 SOL",
    "Lent to the borrower\n2 SOL",
    "Includes 1% fee\n0.02 SOL",
    "You get back\n2.1 SOL · 5%",
    "Or, if unpaid\n240 USDC",
    "2 days from now",
    primary,
    "Est. total SOL debit\n2.020005 SOL",
    "Repayment is not guaranteed",
  );
  await fullDetails(primary, partner, TREASURY, "Fee goes to");
  await shot("accept-review");
  await signs(partner, ix.accept(partner, sol.key, borrowSol, primary));
  await expectText("#status", "Offer accepted. The loan is running.");
  await expectText('#phase[data-tone="active"]', "Active");
  await expectText("#loan-head", "Loan of 2 SOL");
  await expectText("#loan-actions", "You are the lender");
  await expectText("#loan-actions", "Waiting for 2.1 SOL by");
  assert.equal(await p.locator("#loan-actions button").count(), 0);
  assert.equal(net.solOf(primary), borrower + 2n * SOL);
  assert.equal(net.solOf(TREASURY), treasury + SOL / 50n);
  assert.equal(net.solOf(partner), lender - 2_020_005_000n);
  const due = new Date(Number(start + 500n + 172800n) * 1000)
    .toISOString()
    .slice(0, 19)
    .replace("T", " ");
  await expectText("#loan-facts", due + " UTC");

  // As lender, USDC. The borrower closed its USDC account, so the lender pays for a new one.
  const usdc = await net.offer(primary, 2n, borrowUsdc);
  net.delete(await ata(primary));
  await openLoan(usdc.key, partner);
  await press("Lend 125 USDC");
  await compact(
    "Lend to this borrower",
    "You pay now\n126.25 USDC",
    "Includes 1% fee\n1.25 USDC",
    "Account rent",
    "0.000754475 SOL",
  );
  assert(!(await text("#review-costs")).includes("total SOL debit"));
  await fullDetails(await ata(primary), await ata(TREASURY));
  await signs(
    partner,
    ix.createAta(partner, primary),
    ix.accept(partner, usdc.key, borrowUsdc, primary),
  );
  assert.equal(await net.usdcOf(primary), 125n * COIN);
  await expectText("#phase", "Active");

  // As borrower, USDC, without a USDC account.
  const lentUsdc = await net.offer(other, 3n, lendUsdc);
  net.delete(await ata(partner));
  await openLoan(lentUsdc.key, partner);
  await expectText("#loan-actions", "You can borrow from this lender.");
  await expectText("#loan-actions", "You lock 5 SOL and receive 500 USDC");
  await press("Borrow 500 USDC");
  await compact(
    "Borrow from this lender",
    "Collateral you lock now\n5 SOL",
    "You receive now\n500 USDC",
    "You repay once\n510 USDC · 2%",
    other,
    "If you miss the deadline, the lender can claim your collateral.",
  );
  assert(await p.isVisible("#risk-info"));
  await signs(
    partner,
    ix.createAta(partner, partner),
    ix.accept(partner, lentUsdc.key, lendUsdc, partner),
  );
  assert.equal(await net.usdcOf(partner), 500n * COIN);
  await expectText("#loan-actions", "You are the borrower");
  await expectText("#loan-actions", "to get your 5 SOL back");
  await expectText("#loan-actions button", "Repay loan");

  // As borrower, SOL. The collateral is USDC, and there is not enough of it.
  const lentSol = await net.offer(other, 4n, lendSol);
  await p.setViewportSize(mobile);
  await openLoan(lentSol.key, partner);
  await press("Borrow 10 SOL");
  await expectText("#status", "Not enough devnet USDC. This needs 1500 USDC.");
  await expectText("#status", "Add 1000 USDC");
  await net.usdc(partner, 1500n * COIN);
  await click("#retry-action");
  await compact("Borrow from this lender", "1500 USDC", "11 SOL · 10%");
  await shot("mobile-accept-review");
  await signs(partner, ix.accept(partner, lentSol.key, lendSol, partner));
  assert.equal(await net.usdcOf(partner), 0n);
  assert.equal(await net.usdcOf(lentSol.key), 1500n * COIN);
  await expectText("#phase", "Active");
  await shot("mobile-loan-active");
  await p.setViewportSize(dimensions);
  await shot("loan-active");
  await done();
});

test("warnings on unusual terms and on offers that cannot work", async (t) => {
  const net = await funded();
  const {
    cancelReview,
    click,
    compact,
    done,
    expectText,
    openLoan,
    p,
    press,
    prompts,
    shot,
  } = await open(t, net);
  const warnings = () =>
    p.locator("#loan-actions .loan-warning").allInnerTexts();
  const strange = await net.offer(primary, 1n, unusual);
  await openLoan(strange.key, partner);
  const twice = "The borrower must repay more than twice the borrowed amount.";
  const short =
    "Very short: only 1 minute to repay. The lender can claim the collateral right after that.";
  assert.deepEqual(await warnings(), [twice, short]);
  await p.setViewportSize(mobile);
  await shot("mobile-unusual-terms");
  await press("Lend 1 SOL");
  await compact("Lend to this borrower", twice, short);
  await cancelReview();
  await p.setViewportSize(dimensions);
  // The program takes any terms, so an offer from elsewhere can hold these.
  const empty = await net.offer(primary, 2n, { ...borrowSol, C: 0n });
  await openLoan(empty.key, partner);
  assert.deepEqual(await warnings(), [
    "There is no collateral. The lender gets nothing if unpaid.",
  ]);
  await press("Lend 2 SOL");
  await compact("Lend to this borrower", "There is no collateral.");
  await cancelReview();
  const nothing = await net.offer(primary, 3n, {
    ...lendSol,
    P: 0n,
    T: 4294967295,
  });
  await openLoan(nothing.key, partner);
  assert.deepEqual(await warnings(), [
    "The borrower receives nothing, but still has to repay.",
    "Very long: the lender can only claim after 49710 days 6 hours 28 minutes 15 seconds.",
  ]);
  const loss = await net.offer(primary, 4n, { ...lendSol, R: SOL });
  await openLoan(loss.key, partner);
  assert.deepEqual(await warnings(), [
    "The lender gets back less than it lends.",
  ]);
  const normal = await net.offer(primary, 5n, borrowUsdc);
  await openLoan(normal.key, partner);
  assert.deepEqual(await warnings(), []);

  // USDC accounts that are frozen, or that were given to somebody else.
  await net.usdc(primary, 0n, { frozen: true });
  await press("Lend 125 USDC");
  await expectText("#status", "The borrower’s USDC account is frozen");
  await net.usdc(primary, 0n, { holder: other });
  await click("#retry-action");
  await expectText("#status", "now belongs to somebody else");
  await net.usdc(primary, 0n);
  await net.usdc(partner, 5000n * COIN, { frozen: true });
  await click("#retry-action");
  await expectText("#status", "Your USDC account is frozen");
  await net.usdc(partner, 5000n * COIN);
  await net.usdc(normal.key, 0n, { frozen: true });
  await click("#retry-action");
  await expectText("#status", "This offer cannot be used safely");
  assert(!(await p.isVisible("#review")));
  assert.equal(await prompts(), 0);
  assert.equal(net.sends, 0);
  await done();
});

test("wrong wallet, wallet change and a loan that changes before signing", async (t) => {
  const net = await funded();
  const {
    click,
    confirm,
    done,
    expectText,
    openLoan,
    p,
    pendingRaw,
    press,
    prompts,
    shot,
    switchTo,
    visible,
    visit,
  } = await open(t, net);
  const loan = await net.offer(primary, 1n, borrowSol);
  await openLoan(loan.key, primary);
  // The maker cannot take its own offer here, only cancel it.
  assert.deepEqual(await p.locator("#loan-actions button").allInnerTexts(), [
    "Cancel offer",
  ]);
  await switchTo(partner);
  await expectText("#loan-actions button", "Lend 2 SOL");
  assert.equal(await p.locator("#loan-actions button").count(), 1);

  // A server that answers with other terms than the page shows.
  const data = Buffer.from(loan.data);
  loan.data.writeBigUInt64LE(SOL, 19);
  await press("Lend 2 SOL");
  await expectText("#status", "Loan changed since you opened it");
  assert(!(await p.isVisible("#review")));
  net.set(loan.key, { ...net.get(loan.key), data: Buffer.from(data) });
  await press("Refresh details");
  await expectText("#loan-refresh", "Refresh");
  await press("Lend 2 SOL");
  await visible("#review");
  loan.data.writeBigUInt64LE(SOL, 19);
  await confirm();
  await expectText("#status", "Loan changed since you opened it");
  assert.equal(await prompts(), 0);
  net.set(loan.key, { ...net.get(loan.key), data: Buffer.from(data) });
  await press("Refresh details");

  // Another account during the review closes it.
  await expectText("#loan-refresh", "Refresh");
  await press("Lend 2 SOL");
  await visible("#review");
  await switchTo(primary);
  await expectText("#loan-actions", "Cancel offer");
  assert(!(await p.isVisible("#review")));
  await switchTo(partner);
  // Another account while the wallet asks: the old signature is thrown away.
  await press("Lend 2 SOL");
  await visible("#review");
  await p.evaluate(() => {
    window.pauseApproval = true;
  });
  await confirm();
  await expectText("#status", "Awaiting wallet approval");
  await p.waitForFunction(() => !!window.releaseApproval);
  await shot("loan-approval");
  await p.evaluate((key) => {
    window.switchWallet(key);
    window.pauseApproval = false;
    window.releaseApproval();
    delete window.releaseApproval;
  }, primary);
  await expectText("#loan-actions", "Cancel offer");
  await p.waitForFunction(
    () => !document.querySelector("#wallet-open").disabled,
  );
  assert.equal(net.sends, 0);
  assert(!(await p.isVisible("#transaction")));
  await switchTo(partner);
  await press("Lend 2 SOL");
  await visible("#review");
  await p.evaluate(() => {
    window.rejectLoan = true;
  });
  await confirm();
  await expectText("#status", "Wallet rejected the signature request");
  await p.evaluate(() => {
    window.rejectLoan = false;
  });
  assert.equal(net.sends, 0);

  // Somebody else is faster between review and signature.
  const asks = await prompts();
  await click("#retry-action");
  await visible("#review");
  await loan.accept(other);
  await confirm();
  await expectText("#status", "Loan changed since you opened it");
  assert.equal(await prompts(), asks);
  await press("Refresh details");
  await expectText("#phase", "Active");
  await expectText("#loan-parties", other);
  await expectText("#loan-actions", "Anyone can pay 2.1 SOL for the borrower");
  // Or the maker cancels while the page is open.
  const second = await net.offer(primary, 2n, borrowSol);
  await openLoan(second.key, partner);
  await second.cancel();
  await press("Lend 2 SOL");
  await expectText("#status", "Loan changed since you opened it");
  await press("Refresh details");
  await expectText('#phase[data-tone="closed"]', "Cancelled");
  assert(!(await p.isVisible("#loan-actions button")));

  // Or in the last moment, when the transaction is already on its way.
  const third = await net.offer(primary, 3n, borrowSol);
  await openLoan(third.key, partner);
  await press("Lend 2 SOL");
  await visible("#review");
  net.fail.landing = { InstructionError: [0, { Custom: 105 }] };
  await confirm();
  await expectText("#status", "Transaction failed on devnet");
  assert.equal(await pendingRaw(), null);
  assert.equal(net.sends, 1);
  net.fail.landing = undefined;

  // No answer about a sent transaction: check the same one, after a reload too.
  await click("#retry-action");
  await visible("#review");
  net.fail.poll = true;
  await confirm();
  await expectText("#status", "Check its status");
  assert.equal(net.sends, 2);
  await expectText("#pending-context", "Loan");
  assert.equal(
    JSON.parse(await pendingRaw()).summary,
    "Accept offer\nLoan: " + third.key,
  );
  await visit();
  await visible("#check-pending");
  net.fail.poll = false;
  await click("#check-pending");
  await expectText("#status", "Offer accepted. The loan is running.");
  await expectText('#phase[data-tone="active"]', "Active");
  assert.equal(net.sends, 2);
  assert.equal(await prompts(), 0);
  await done();
});

test("a first server that shows a false loan gets no signature", async (t) => {
  const net = await funded();
  const {
    base,
    click,
    done,
    expectText,
    openLoan,
    p,
    press,
    prompts,
    shot,
    switchTo,
    visible,
    visit,
  } = await open(t, net);
  const offer = await net.offer(primary, 1n, borrowSol);
  const loan = await net.offer(primary, 2n, borrowSol);
  await loan.accept(partner);
  net.now += 8n * 86400n;
  // The page shows other terms than the network has: 0.1 SOL more to repay.
  const lie = ({ key }) => {
    const account = net.get(key);
    const data = Buffer.from(account.data);
    data.writeBigUInt64LE(data.readBigUInt64LE(19) + SOL / 10n, 19);
    net.lies.set(key, { ...account, data });
  };
  lie(offer);
  lie(loan);
  const refused = async (button) => {
    await press(button);
    await expectText("#status", "show different states of this loan");
    assert(!(await p.isVisible("#review")));
  };
  await openLoan(offer.key, primary);
  await expectText("#loan-actions", "Do not rely on this page");
  await visit(base + "/loans/mine");
  await expectText("#loan-intro", "The two servers do not agree");
  await openLoan(offer.key, primary);
  await refused("Cancel offer");
  await openLoan(loan.key, partner);
  await expectText("#loan-actions", "Do not rely on this page");
  await refused("Claim collateral");
  await shot("servers-disagree");
  assert.equal(await prompts(), 0);
  assert.equal(net.sends, 0);

  // Deposits and fees that are too low are not shown either.
  net.lies.clear();
  const third = await net.offer(primary, 3n, borrowSol);
  const costs = async () => {
    await openLoan(third.key, partner);
    await press("Lend 2 SOL");
    await visible("#review");
    const shown = await p.locator("#review-costs").innerText();
    await click("#review button[value=cancel]");
    await expectText("#status", "Cancelled.");
    return shown;
  };
  const honest = await costs();
  net.fail.costs = true;
  assert.equal(await costs(), honest);
  net.fail.costs = false;
  await openLoan(loan.key, partner);

  // With the true loan the same claim goes on to its review.
  net.lies.clear();
  await click("#loan-refresh");
  await expectText("#loan-refresh", "Refresh");
  await expectText("#loan-actions", "You can claim 240 USDC now.");
  assert(
    !(await p.locator("#loan-actions").innerText()).includes("Do not rely"),
  );
  await press("Claim collateral");
  await expectText("#review-title", "Claim collateral");
  await click("#review button[value=cancel]");
  await switchTo(primary);
  await done();
});

test("repay, late repay, claim and their payouts with the exact signed messages", async (t) => {
  const net = await funded();
  const {
    asked,
    click,
    compact,
    confirm,
    done,
    expectRoutes,
    expectText,
    fullDetails,
    openLoan,
    p,
    press,
    shot,
    signs,
    switchTo,
    text,
    traceRoutes,
    visible,
  } = await open(t, net);
  const buttons = () => p.locator("#loan-actions button").allInnerTexts();
  const running = async (id, terms, maker = primary, taker = partner) =>
    (await net.offer(maker, id, terms)).accept(taker);

  // The borrower repays SOL and gets its USDC back in the same transaction.
  const one = await running(1n, borrowSol);
  await openLoan(one.key, primary);
  await expectText("#loan-actions", "You are the borrower");
  await expectText("#loan-actions", "to get your 240 USDC back");
  assert.deepEqual(await buttons(), ["Repay loan"]);
  const usdc = await net.usdcOf(primary);
  await p.setViewportSize(mobile);
  const tech = "#loan-details details:last-of-type";
  await click(tech + " summary");
  await traceRoutes();
  await p.evaluate(() => {
    window.beforeLoan = document.querySelector("#loan-details");
    const action = document.querySelector("#loan-actions button");
    action.scrollIntoView({ block: "center" });
    action.click();
    action.click();
  });
  await visible("#review");
  await compact(
    "Repay loan",
    "You pay now\n2.1 SOL",
    "Collateral returned now\n240 USDC",
    partner,
    "Est. total SOL debit\n2.100005 SOL",
  );
  await fullDetails(primary, await ata(primary), "Collateral goes now to");
  const scroll = await p.evaluate(() => scrollY);
  assert(scroll > 0);
  net.fail.confirmation = true;
  await confirm();
  await expectText("#announcement", "Submitted.");
  assert.equal(await p.getAttribute("#announcement", "role"), "status");
  assert.equal(await p.getAttribute("#announcement", "aria-atomic"), "true");
  await p.waitForTimeout(2300);
  // Not final yet, so nothing changes on the page.
  assert.equal(await text("#phase"), "Active");
  assert.equal(await p.evaluate(() => scrollY), scroll);
  net.fail.clock = true;
  net.fail.confirmation = false;
  await expectText("#status", "Transaction confirmed; updating details.");
  await visible("#retry-details");
  await expectText("#phase", "Active");
  assert(await p.locator("#loan-actions").evaluate((e) => e.inert));
  net.fail.clock = false;
  // The retry only reads. State and actions change together, in place.
  await expectText("#phase", "Repaid");
  await expectText("#status", "Repayment confirmed.");
  await expectRoutes();
  assert(
    await p.evaluate(
      () => window.beforeLoan === document.querySelector("#loan-details"),
    ),
  );
  assert(await p.isVisible(tech + "[open]"));
  assert.equal(net.sends, 1);
  assertMessage(
    asked.at(-1),
    primary,
    await Promise.all([
      ix.repay(primary, one.key, borrowSol, primary),
      ix.payUsdc(one.key, primary),
    ]),
  );
  assert.equal(await net.usdcOf(primary), usdc + 240n * COIN);
  await expectText("#archive", "This receipt stays on the network for ever.");
  assert.equal(await p.locator("#loan-actions button").count(), 0);
  // The borrower is done. The money of the lender is never shown as a task.
  await expectText("#loan-actions", "You owe nothing");
  await expectText("#maintenance", "Your deposit · 0.000754475 SOL");
  await expectText(
    "#maintenance",
    "Nothing left to pay. Your deposit comes back when the lender withdraws 2.1 SOL.",
  );
  assert.deepEqual(await p.locator("#maintenance button").allInnerTexts(), [
    "Withdraw deposit",
  ]);
  assert.equal(await p.locator("#maintenance button.primary").count(), 0);
  await shot("mobile-loan-repaid");
  await p.setViewportSize(dimensions);
  await shot("loan-repaid");
  await switchTo(partner);
  await expectText("#loan-actions", "Repaid in full. You get 2.1 SOL.");
  await expectText("#maintenance", "Your repayment · 2.1 SOL");
  await shot("loan-withdraw");
  const lender = net.solOf(partner),
    maker = net.solOf(primary);
  await press("Withdraw repayment");
  await compact(
    "Withdraw repayment",
    "Your repayment\n2.1 SOL",
    "Deposit of the maker\n0.000754475 SOL",
    "Those funds come from the loan, not from your wallet.",
  );
  await signs(
    partner,
    ix.paySol(one.key, partner),
    ix.refund(one.key, primary),
  );
  await expectText("#status", "Withdrawal confirmed.");
  await expectText("#maintenance", "Everything is paid out");
  assert.equal(await p.locator("#maintenance button").count(), 0);
  assert.equal(net.solOf(partner), lender + 2_100_000_000n - 5000n);
  assert.equal(net.solOf(primary), maker + rent(165));
  assert.equal(net.solOf(one.key), rent(129));

  // Somebody else pays late for a borrower. Only the borrower gets the collateral.
  const two = await running(2n, borrowUsdc);
  net.now += 8n * 86400n;
  await openLoan(two.key, other);
  await expectText('#phase[data-tone="danger"]', "Overdue");
  await expectText("#loan-actions", "A late repayment still works until then.");
  assert.deepEqual(await buttons(), ["Repay for the borrower"]);
  await press("Repay for the borrower");
  await compact(
    "Repay for another wallet",
    "You pay now\n132 USDC",
    "Collateral returned now\n3 SOL",
    primary,
    partner,
    "Only the borrower gets the collateral.",
  );
  const collateral = net.solOf(primary);
  await signs(
    other,
    ix.repay(other, two.key, borrowUsdc, primary),
    ix.paySol(two.key, primary),
  );
  await expectText("#phase", "Repaid");
  assert.equal(net.solOf(primary), collateral + 3n * SOL);
  await expectText("#maintenance", "132 USDC waits for the lender.");
  assert.equal(await p.locator("#maintenance button").count(), 0);

  // The borrower can also be late, until the lender claims.
  const three = await running(3n, borrowSol);
  net.now += 3n * 86400n;
  net.delete(await ata(primary));
  await openLoan(three.key, primary);
  await expectText(
    "#loan-actions",
    "The lender can claim your collateral at any moment. You can still repay 2.1 SOL",
  );
  await press("Repay loan");
  await signs(
    primary,
    ix.repay(primary, three.key, borrowSol, primary),
    ix.createAta(primary, primary),
    ix.payUsdc(three.key, primary),
  );
  await expectText("#phase", "Repaid");
  assert.equal(await net.usdcOf(primary), 240n * COIN);

  // The lender claims USDC, then SOL.
  const four = await running(4n, borrowSol);
  const five = await running(5n, borrowUsdc);
  await openLoan(four.key, partner);
  assert.deepEqual(await buttons(), []);
  net.now += 8n * 86400n;
  await click("#loan-refresh");
  await expectText("#phase", "Overdue");
  await expectText("#loan-actions", "You can claim 240 USDC now.");
  await expectText("#loan-actions", "a late repayment can still end the loan");
  assert.deepEqual(await buttons(), ["Claim collateral"]);
  await press("Claim collateral");
  await compact(
    "Claim collateral",
    "You receive now\n240 USDC",
    "It cannot be undone, and the borrower can no longer repay.",
  );
  await shot("claim-review");
  const claimed = await net.usdcOf(partner);
  await signs(
    partner,
    ix.claim(partner, four.key),
    ix.payUsdc(four.key, partner),
  );
  await expectText('#phase[data-tone="danger"]', "Defaulted");
  await expectText("#status", "Claim confirmed.");
  assert.equal(await net.usdcOf(partner), claimed + 240n * COIN);
  // The deposit is not the lender's, so the lender is done.
  await expectText(
    "#maintenance",
    "Your part is done. The maker of the offer can still withdraw the deposit.",
  );
  assert.equal(await p.locator("#maintenance button").count(), 0);
  await switchTo(primary);
  await press("Withdraw deposit");
  await compact("Withdraw deposit", "Your deposit", primary);
  await signs(primary, ix.refund(four.key, primary));
  await expectText("#maintenance", "Everything is paid out");

  await openLoan(five.key, partner);
  await press("Claim collateral");
  await signs(
    partner,
    ix.claim(partner, five.key),
    ix.paySol(five.key, partner),
  );
  await expectText("#phase", "Defaulted");
  await switchTo(primary);
  await expectText(
    "#loan-actions",
    "You keep the borrowed 125 USDC and owe nothing.",
  );
  await press("Withdraw deposit");
  await signs(
    primary,
    ix.payUsdc(five.key, primary),
    ix.refund(five.key, primary),
  );
  await expectText("#maintenance", "Everything is paid out");
  await done();
});

test("repay and claim still work when the payout next to them cannot", async (t) => {
  const net = await funded();
  const {
    asked,
    click,
    compact,
    confirm,
    done,
    expectText,
    fullDetails,
    openLoan,
    p,
    press,
    shot,
    signs,
    switchTo,
    text,
    visible,
  } = await open(t, net);
  const running = async (id, terms) =>
    (await net.offer(primary, id, terms)).accept(partner);

  // The payout fails on the network once. The next try is the repayment alone.
  const one = await running(1n, borrowSol);
  await openLoan(one.key, primary);
  await press("Repay loan");
  await visible("#review");
  net.fail.landing = { InstructionError: [1, { Custom: 17 }] };
  await confirm();
  await expectText("#status", "Transaction failed on devnet");
  assert.equal(asked.at(-1).instructions.length, 2);
  net.fail.landing = undefined;
  await press("Review again");
  await compact(
    "Repay loan",
    "Collateral returned later\n240 USDC",
    "You owe nothing after it. The collateral can be withdrawn in a separate step.",
  );
  await fullDetails("Collateral goes later to");
  await signs(primary, ix.repay(primary, one.key, borrowSol, primary));
  await expectText("#phase", "Repaid");
  await expectText("#maintenance", "Your collateral · 240 USDC");
  assert(!(await text("#maintenance")).includes("2.1 SOL"));
  assert.equal(await p.locator("#maintenance button.primary").count(), 1);

  // The borrower gave its USDC account away. Repaying SOL works, with a clear warning.
  const two = await running(2n, borrowSol);
  await net.usdc(primary, 0n, { holder: other });
  await openLoan(two.key, primary);
  await press("Repay loan");
  await compact(
    "Repay loan",
    "The borrower’s USDC account now belongs to somebody else.",
    "You can still repay, but the USDC collateral stays stuck until that is repaired",
  );
  await signs(primary, ix.repay(primary, two.key, borrowSol, primary));
  await expectText(
    "#maintenance",
    "Your USDC account now belongs to somebody else.",
  );
  await expectText("#maintenance", "after the USDC has left the loan");
  assert.equal(await p.locator("#maintenance button").count(), 0);
  await shot("payout-blocked");
  // The SOL for the lender does not wait for that.
  await switchTo(partner);
  await press("Withdraw repayment");
  await compact("Withdraw repayment", "2.1 SOL", partner);
  assert(!(await text("#review-summary")).includes("240 USDC"));
  await signs(partner, ix.paySol(two.key, partner));
  await expectText(
    "#maintenance",
    "Your part is done. 240 USDC waits for the borrower.",
  );
  assert.equal(await p.locator("#maintenance button").count(), 0);
  await net.usdc(primary, 0n);
  await switchTo(primary);
  await press("Withdraw collateral and deposit");
  await signs(
    primary,
    ix.payUsdc(two.key, primary),
    ix.refund(two.key, primary),
  );
  await expectText("#maintenance", "Everything is paid out");

  // A frozen lender account does not stop the claim.
  const three = await running(3n, borrowSol);
  net.now += 3n * 86400n;
  await net.usdc(partner, 0n, { frozen: true });
  await openLoan(three.key, partner);
  await press("Claim collateral");
  await compact(
    "Claim collateral",
    "Yours to withdraw after this\n240 USDC",
    "The USDC cannot be paid out now.",
  );
  await signs(partner, ix.claim(partner, three.key));
  await expectText("#phase", "Defaulted");
  await expectText(
    "#maintenance",
    "Your USDC account is frozen by the issuer of USDC",
  );
  assert.equal(await p.locator("#maintenance button").count(), 0);
  // The lender closed that account instead. Only the lender pays for a new one.
  net.delete(await ata(partner));
  await switchTo(primary);
  await expectText(
    "#maintenance",
    "Your deposit comes back when the lender withdraws 240 USDC.",
  );
  assert.equal(await p.locator("#maintenance button").count(), 0);
  await switchTo(partner);
  await expectText("#maintenance", "You pay the deposit for it.");
  await press("Withdraw collateral");
  await compact("Withdraw collateral", "240 USDC", "0.000754475 SOL");
  await signs(
    partner,
    ix.createAta(partner, partner),
    ix.payUsdc(three.key, partner),
    ix.refund(three.key, primary),
  );
  assert.equal(await net.usdcOf(partner), 240n * COIN);

  // Not enough money to repay.
  const four = await running(4n, borrowUsdc);
  await net.usdc(primary, 32n * COIN);
  await openLoan(four.key, primary);
  await press("Repay loan");
  await visible("#review, #notice.error");
  await expectText("#status", "Not enough devnet USDC. This needs 132 USDC.");
  await expectText("#status", "Add 100 USDC");
  assert(!(await p.isVisible("#review")));
  await done();
});

test("cancel, then payouts together or one at a time, and receipts", async (t) => {
  const net = await funded();
  const {
    click,
    compact,
    confirm,
    done,
    expectText,
    openLoan,
    p,
    press,
    shot,
    signs,
    switchTo,
    text,
    visible,
  } = await open(t, net);
  const borrower = await net.offer(primary, 1n, borrowSol);
  await openLoan(borrower.key, primary);
  await press("Cancel offer");
  await compact(
    "Cancel offer",
    "You get back\n240 USDC",
    "After that, you withdraw your funds in a second step.",
  );
  await signs(primary, ix.cancel(primary, borrower.key));
  await expectText(
    "#status",
    "Offer cancelled. You can withdraw your funds below.",
  );
  await expectText('#phase[data-tone="closed"]', "Cancelled");
  await expectText(
    "#loan-actions",
    "The locked 240 USDC and about half of the deposit are yours again.",
  );
  await expectText("#maintenance", "Your collateral · 240 USDC");
  assert.equal(await p.locator("#loan-actions button").count(), 0);
  await shot("loan-cancelled");
  const usdc = await net.usdcOf(primary);
  await press("Withdraw collateral and deposit");
  await signs(
    primary,
    ix.payUsdc(borrower.key, primary),
    ix.refund(borrower.key, primary),
  );
  await expectText("#maintenance", "Everything is paid out");
  assert.equal(await net.usdcOf(primary), usdc + 240n * COIN);

  // A lender offer in SOL, step by step, without a wallet first.
  const lender = await net.offer(primary, 2n, lendSol);
  await lender.cancel();
  await click("#wallet-open");
  await click("#disconnect");
  await openLoan(lender.key);
  await expectText(
    "#maintenance",
    "10.1 SOL waits for the maker of the offer.",
  );
  assert.deepEqual(await p.locator("#maintenance button").allInnerTexts(), [
    "Connect wallet",
  ]);
  await openLoan(lender.key, primary);
  await expectText("#maintenance", "Your funds · 10.1 SOL");
  await p.setViewportSize(mobile);
  await click("#maintenance summary");
  await shot("mobile-one-at-a-time");
  assert.deepEqual(
    await p.locator("#maintenance details button").allInnerTexts(),
    ["Withdraw only 10.1 SOL"],
  );
  await press("Withdraw only 10.1 SOL");
  await compact("Withdraw your funds", "Your funds\n10.1 SOL", primary);
  await signs(primary, ix.paySol(lender.key, primary));
  await expectText("#status", "SOL withdrawal confirmed.");
  await expectText("#maintenance", "Your deposit · 0.000754475 SOL");
  await p.emulateMedia({ reducedMotion: "reduce" });
  await press("Withdraw deposit");
  await compact("Withdraw deposit", "Close the empty USDC account");
  await signs(
    primary,
    ix.payUsdc(lender.key, primary),
    ix.refund(lender.key, primary),
  );
  await expectText("#maintenance", "Everything is paid out");
  assert(await p.evaluate(() => document.getAnimations().length === 0));
  await p.emulateMedia({ reducedMotion: "no-preference" });
  await shot("mobile-receipt");
  await p.setViewportSize(dimensions);

  // The receipt stays readable for everybody, without any action.
  await switchTo(other);
  await expectText("#archive", "This receipt stays on the network for ever.");
  await expectText("#loan-facts", "Ended");
  assert.equal(
    await p.locator("#loan-actions button, #maintenance button").count(),
    0,
  );
  await click("#loan-details details:last-of-type summary");
  const technical = await text("#loan-technical");
  for (const value of [lender.key, LOAN, USDC, TREASURY, "Loan ID\n2"])
    assert(technical.includes(value), value + " in " + technical);

  // USDC that arrives while the payout is under review is paid out as well.
  const third = await net.offer(primary, 3n, borrowSol);
  await third.cancel();
  await openLoan(third.key, primary);
  await press("Withdraw collateral and deposit");
  await visible("#review");
  const token = net.get(await ata(third.key)).data;
  token.writeBigUInt64LE(245n * COIN, 64);
  const before = await net.usdcOf(primary);
  await signs(
    primary,
    ix.payUsdc(third.key, primary),
    ix.refund(third.key, primary),
  );
  await expectText("#maintenance", "Everything is paid out");
  assert.equal(await net.usdcOf(primary), before + 245n * COIN);
  // Somebody else sends the payouts first.
  const fourth = await net.offer(primary, 4n, borrowSol);
  await fourth.cancel();
  await openLoan(fourth.key, primary);
  await press("Withdraw collateral and deposit");
  await visible("#review");
  await net.act(
    ix.payUsdc(fourth.key, primary),
    ix.refund(fourth.key, primary),
  );
  const sent = net.sends;
  await confirm();
  await expectText("#status", "Nothing is left to withdraw here");
  assert.equal(net.sends, sent);
  await click("#loan-refresh");
  await expectText("#maintenance", "Everything is paid out");
  await done();
});

test("timers only read again, and the network clock decides", async (t) => {
  const net = await funded();
  const {
    click,
    done,
    expectText,
    openLoan,
    p,
    prompts,
    shot,
    switchTo,
    text,
    visible,
  } = await open(t, net);
  const start = net.now;
  const loan = await net.offer(primary, 1n, borrowSol);
  await loan.accept(partner);
  await openLoan(loan.key, primary);
  await expectText("#loan-actions", "Repay 2.1 SOL before");
  await visible('[role="timer"]');
  await switchTo(other);
  await expectText("#loan-actions button", "Repay for the borrower");
  await switchTo(partner);
  await expectText("#loan-actions", "Waiting for 2.1 SOL");
  assert.equal(await p.locator("#loan-actions button").count(), 0);
  await shot("lender-countdown");
  await p.setViewportSize(mobile);
  await shot("mobile-lender-countdown");
  const tech = "#loan-details details:last-of-type";
  await click(tech + " summary");
  const resume = () =>
    p.evaluate(() => {
      for (const value of [true, false]) {
        Object.defineProperty(document, "hidden", {
          configurable: true,
          value,
        });
        document.dispatchEvent(new Event("visibilitychange"));
      }
    });
  net.now = start + 172799n;
  await resume();
  await expectText('[role="timer"]', "00:00:01");
  const beforeZero = net.loanReads;
  // A local second passes, but the network is still before the deadline.
  await p.waitForFunction(() => document.querySelector("#loan-check").hidden);
  await p.waitForTimeout(1250);
  assert(net.loanReads > beforeZero);
  assert.equal(await text("#phase"), "Active");
  assert.equal(await p.locator("#loan-actions button").count(), 0);
  net.fail.clock = true;
  net.now++;
  await expectText("#status", "Checking loan status…");
  await visible("#retry-details");
  assert(await p.locator("#loan-actions").evaluate((e) => e.inert));
  assert.equal(await p.locator("#loan-actions button").count(), 0);
  net.fail.clock = false;
  await click("#retry-details");
  await expectText("#phase", "Overdue");
  await expectText("#loan-actions", "You can claim 240 USDC now");
  await expectText("#loan-actions button", "Claim collateral");
  assert(await p.isVisible(tech + "[open]"));
  assert(!(await p.isVisible("#retry-details")));
  assert(!(await p.isVisible("#notice")));
  await shot("mobile-lender-overdue");
  await switchTo(primary);
  await expectText("#loan-actions button", "Repay loan");
  assert(await p.isVisible(tech + "[open]"));
  await p.setViewportSize(dimensions);

  // The list turns overdue by itself too.
  const listed = await net.offer(primary, 2n, { ...borrowSol, T: 3 });
  await listed.accept(partner);
  await click("#mine-link");
  await visible(".loan-row");
  const pill = p.locator('.loan-row[href="/loans/' + listed.key + '"] .pill');
  assert.equal(await pill.innerText(), "Active");
  net.now += 3n;
  await pill.filter({ hasText: "Overdue" }).waitFor();

  // The answer after the deadline already holds a repayment.
  const paid = await net.offer(primary, 3n, { ...borrowSol, T: 4 });
  await paid.accept(partner);
  await openLoan(paid.key, primary);
  await switchTo(partner);
  await expectText("#loan-actions", "Waiting for 2.1 SOL");
  await paid.repay(primary);
  net.now += 4n;
  await expectText("#phase", "Repaid");
  await expectText("#loan-actions", "Repaid in full");
  assert.equal(await p.locator("#loan-actions button").count(), 0);

  // An old timer or a late answer never changes the next page.
  const last = await net.offer(primary, 4n, { ...borrowSol, T: 2 });
  await last.accept(partner);
  await openLoan(last.key, partner);
  await expectText("#loan-actions", "Waiting for 2.1 SOL");
  net.slowClock = 400;
  await click("#loan-refresh");
  await click("#market-link");
  await click("#new-loan");
  await p.fill("#principal", "45");
  const readsAtExit = net.loanReads;
  await resume();
  await p.waitForTimeout(2400);
  assert.equal(await p.inputValue("#principal"), "45");
  assert.equal(net.loanReads, readsAtExit);
  assert(!(await p.isVisible("#loan-details")));
  assert.equal(await prompts(), 0);
  assert.equal(net.sends, 0);
  await done();
});

test("terms: a page, one agreement before the first signature, and again after a change", async (t) => {
  const net = await funded();
  const {
    base,
    click,
    confirm,
    done,
    expectText,
    openLoan,
    p,
    press,
    prompts,
    shot,
    visible,
    visit,
  } = await open(t, net, "");
  const agreed = () =>
    p.evaluate((key) => localStorage.getItem(key), TERMS_KEY);
  await visit(base);
  await click("#terms-link");
  await visible("#terms-panel");
  assert.equal(new URL(p.url()).pathname, "/terms");
  assert.match(await p.title(), /^Terms of Service · /);
  await expectText("#terms-panel", "at your own risk");
  await shot("terms");
  await p.setViewportSize(mobile);
  await shot("mobile-terms");
  await p.setViewportSize(dimensions);
  await visit(base + "/terms");
  await visible("#terms-panel");

  // The end of an own offer never needs an agreement, also in a new browser.
  const endsWithoutBox = async () => {
    await press("Cancel offer");
    await visible("#review");
    assert(!(await p.isVisible("#terms-box")));
    await click("#review button[value=cancel]");
    await expectText("#status", "Cancelled.");
  };
  const mine = await net.offer(primary, 2n, borrowUsdc);
  await openLoan(mine.key, primary);
  await endsWithoutBox();

  // Nothing can be signed before the box is ticked. Cancel always works.
  const loan = await net.offer(partner, 1n, borrowUsdc);
  await openLoan(loan.key, primary);
  await press("Lend 125 USDC");
  await visible("#terms-box");
  await shot("review-terms");
  await p.setViewportSize({ width: 320, height: 568 });
  await shot("narrow-review-terms");
  await p.setViewportSize({ width: 320, height: 256 });
  assert(
    (await p.locator("#review-body").evaluate((e) => e.clientHeight)) > 100,
  );
  await p.setViewportSize(dimensions);
  await confirm();
  assert(await p.isVisible("#review"));
  assert.equal(await prompts(), 0);
  assert.equal(await agreed(), null);
  await click("#review button[value=cancel]");
  await expectText("#status", "Cancelled.");
  assert.equal(await agreed(), null);

  // Enter on the box does not close the review. A tick is not kept after a cancel.
  await press("Lend 125 USDC");
  await visible("#terms-box");
  await p.locator("#terms-agree").focus();
  await p.keyboard.press("Space");
  await p.keyboard.press("Enter");
  assert(await p.isVisible("#review"));
  assert(await p.isChecked("#terms-agree"));
  await click("#review button[value=cancel]");
  await expectText("#status", "Cancelled.");
  await press("Lend 125 USDC");
  await visible("#terms-box");
  assert(!(await p.isChecked("#terms-agree")));
  const [tab] = await Promise.all([
    p.context().waitForEvent("page"),
    click("#terms-box a"),
  ]);
  await tab.locator("#terms-panel").waitFor();
  await tab.close();
  assert(await p.isVisible("#review"));
  assert(!(await p.isChecked("#terms-agree")));
  await p.check("#terms-agree");
  await confirm();
  await expectText('#notice .pill[data-tone="success"]', "Confirmed");
  assert.equal(await agreed(), TERMS_VERSION);
  const again = await net.offer(partner, 4n, borrowUsdc);
  await openLoan(again.key, primary);
  await press("Lend 125 USDC");
  await visible("#review");
  assert(!(await p.isVisible("#terms-box")));
  await click("#review button[value=cancel]");

  // The terms changed: asked before a new loan, never before the end of an old one.
  await p.evaluate((key) => localStorage.setItem(key, "2026-01-01"), TERMS_KEY);
  await openLoan(mine.key, primary);
  await endsWithoutBox();
  const next = await net.offer(partner, 3n, borrowUsdc);
  await openLoan(next.key, primary);
  await press("Lend 125 USDC");
  await visible("#terms-box");
  await click("#review button[value=cancel]");
  await done();
});
