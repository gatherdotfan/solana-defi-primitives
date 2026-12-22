// Production HTML, CSP and routing with an in-process RPC fixture.
// Test-only, ephemeral signers and mocked RPC. No external wallets or network.
import assert from "node:assert/strict";
import { test } from "node:test";
import { mkdir } from "node:fs/promises";
import { chromium } from "playwright-core";
import axe from "axe-core";
import {
  getAddressDecoder,
  getAddressEncoder,
  generateKeyPairSigner,
  partiallySignTransaction,
  getTransactionEncoder,
  getTransactionDecoder,
  getSignatureFromTransaction,
  getCompiledTransactionMessageDecoder,
} from "@solana/kit";
import { createAppServer } from "../server/index.mjs";
import { PENDING_KEY } from "../src/pending.ts";
import { deriveVault, PROGRAM, GENESIS, SYSTEM } from "../src/vault.ts";

const signers = await Promise.all(
  Array.from({ length: 4 }, () => generateKeyPairSigner()),
);
const [primary, backup, recipient, other] = signers.map((s) => s.address);
import {
  LOAN,
  TOKEN,
  USDC,
  loanPda,
  ata,
  repaymentPda,
  RECOVERY,
} from "../src/loan-wire.ts";
const now = BigInt(Math.floor(Date.now() / 1000));
function raw(owner, d, lamports = reserve) {
  return {
    owner,
    executable: false,
    lamports,
    data: [d.toString("base64"), "base64"],
  };
}
let chainNow = now;
function sysvar() {
  const bytes = Buffer.alloc(40);
  bytes.writeBigInt64LE(chainNow, 32);
  return raw("Sysvar1111111111111111111111111111111111111", bytes);
}
const encode = (k) => getAddressEncoder().encode(k);
async function offer(b, id, pt, ct, allowed = SYSTEM) {
  const [pubkey, bump] = await loanPda(b, id);
  const d = Buffer.alloc(224);
  d.write("SOLOLOAN");
  d[8] = bump;
  d[10] = pt;
  d[11] = ct;
  d.set(encode(b), 16);
  d.writeBigUInt64LE(id, 80);
  d.writeBigUInt64LE(pt ? 125000000n : 2000000000n, 88);
  d.writeBigUInt64LE(ct ? 240000000n : 3000000000n, 96);
  d.writeBigUInt64LE(pt ? 132000000n : 2100000000n, 104);
  d.writeBigInt64LE(now + 86400n, 112);
  d.writeBigInt64LE(604800n, 120);
  d.set(encode(allowed), 160);
  d.set(encode(b), 192);
  return {
    pubkey,
    d,
    borrower: b,
    lender: SYSTEM,
    allowed,
    get account() {
      return raw(LOAN, d, reserve + (ct ? 0 : Number(d.readBigUInt64LE(96))));
    },
  };
}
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
    window.setProviderAccounts = {};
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
              if (window.failConnect)
                throw new Error("CONNECTION_PROVIDER_INTERNAL");
              if (window.delayConnect)
                await new Promise((resolve) => {
                  window.completeConnect = resolve;
                });
              if (sessionStorage.getItem("mock-connect") === "locked")
                throw new Error("Wallet locked");
              wallet.accounts = [account];
              if (window.reconnectPhantom && name === "Phantom")
                window.choosePhantom(address);
              return { accounts: wallet.accounts };
            },
          },
          "standard:events": {
            on: (_, notify) => {
              const update = (addresses, notifyChange = true) => {
                wallet.accounts = addresses.map((address) => ({
                  ...account,
                  address,
                }));
                if (notifyChange) notify({ accounts: wallet.accounts });
              };
              window.setProviderAccounts[name] = update;
              if (i === 0)
                window.switchWallet = (address) =>
                  update(address ? [address] : []);
              return () => {
                delete window.setProviderAccounts[name];
              };
            },
          },
          "solana:signTransaction": {
            supportedTransactionVersions: [0],
            signTransaction: async ({
              account: signer,
              transaction,
              chain,
            }) => {
              window.approvals.push(name);
              if (window.pauseApproval)
                await new Promise((resolve) => {
                  window.releaseApproval = resolve;
                });
              if (window.rejectLoan)
                throw Error("Wallet rejected SIGNER_INTERNAL");
              const signedTransaction = new Uint8Array(
                await window.signFixture(
                  signer.address,
                  chain,
                  Array.from(transaction),
                ),
              );
              if (window.alterMessage)
                signedTransaction[signedTransaction.length - 1] ^= 1;
              if (window.invalidSignature) signedTransaction[1] ^= 1;
              if (window.alterFirst && i === 1) signedTransaction[1] ^= 1;
              return [{ signedTransaction }];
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
test("Vault and Loan browser journeys with simulated wallets and network", async (t) => {
  const records = await Promise.all([
    fixtureVault(1n, primary, backup, recipient, 1250000000),
    fixtureVault(2n, backup, primary, other, 450000000),
    fixtureVault(3n, other, null, primary, 10000000),
  ]);
  const [first] = records;
  const loans = await Promise.all([
    offer(primary, 71n, 1, 0),
    offer(other, 72n, 0, 1),
    offer(other, 73n, 0, 1, primary),
  ]);
  loans[1].d.writeBigInt64LE(now + 172800n, 112);
  let discoveryCalls = 0,
    wrongNetwork = false;
  let failList = false,
    rejectSimulation = false,
    failDetail = false,
    slow = false,
    delayInvites = false,
    delayedInvitations = 0,
    sends = 0,
    failPoll = false,
    failSubmission = false,
    holdConfirmation = false,
    failInvitation = false,
    failClock = false,
    slowClock = false,
    loanReads = 0;
  const tokens = new Map();
  const errors = [];
  const server = createAppServer({
    appOrigin: "http://localhost",
    log: () => {},
    // This single simulated journey spans many wallets, pages and deadlines.
    rateLimit: 2000,
    globalRateLimit: 2000,
    fetchImpl: async (_, init) => {
      const { method, params, id } = JSON.parse(init.body);
      let result;
      switch (method) {
        case "getGenesisHash":
          result = wrongNetwork ? SYSTEM : GENESIS;
          break;
        case "getAccountInfo":
          if (failDetail && params[0] === first.pubkey)
            return new Response("", { status: 503 });
          result = {
            value: params[0].startsWith("SysvarC1ock")
              ? sysvar()
              : (tokens.get(params[0]) ??
                loans.find((l) => l.pubkey === params[0])?.account ??
                (params[0] === PROGRAM || params[0] === LOAN
                  ? { executable: true }
                  : (records.find((v) => v.pubkey === params[0])?.account ??
                    null))),
          };
          break;
        case "getMinimumBalanceForRentExemption":
          result = reserve;
          break;
        case "getProgramAccounts": {
          discoveryCalls++;
          const { offset, bytes } = params[1].filters[1].memcmp;
          if (params[0] === LOAN) {
            if (offset === 160 && delayInvites && bytes === primary) {
              delayedInvitations++;
              await new Promise((resolve) => setTimeout(resolve, 600));
            }
            if (offset === 160 && failInvitation) {
              failInvitation = false;
              return new Response("", { status: 503 });
            }
            result = loans
              .filter((l) =>
                offset === 9
                  ? !l.d[9] && l.allowed === SYSTEM
                  : l.d.length === params[1].filters[0].dataSize &&
                    (offset === 16
                      ? l.borrower
                      : offset === 160
                        ? l.allowed
                        : l.lender) === bytes,
              )
              .map(({ pubkey, account }) => ({ pubkey, account }));
            break;
          }
          if (failList) return new Response("", { status: 503 });
          if (slow && bytes === primary)
            await new Promise((r) => setTimeout(r, 700));
          result = records.filter((v) => v.roles[offset] === bytes);
          break;
        }
        case "getMultipleAccounts":
          if (params[0][1]?.startsWith("SysvarC1ock")) {
            loanReads++;
            if (failClock) return new Response("", { status: 503 });
            if (slowClock)
              await new Promise((resolve) => setTimeout(resolve, 450));
          }
          result = {
            value: params[0].map((k) => {
              if (k.startsWith("SysvarC1ock")) return sysvar();
              if (k !== USDC)
                return (
                  loans.find((l) => l.pubkey === k)?.account ??
                  tokens.get(k) ??
                  null
                );
              const mint = Buffer.alloc(82);
              mint[44] = 6;
              mint[45] = 1;
              return raw(TOKEN, mint);
            }),
          };
          break;
        case "getSignaturesForAddress":
          result = [];
          break;
        case "getLatestBlockhash":
          result = { value: { blockhash: SYSTEM, lastValidBlockHeight: 200 } };
          break;
        case "getBlockHeight":
          result = 100;
          break;
        case "getFeeForMessage":
          result = { value: 5000 };
          break;
        case "simulateTransaction":
          result = {
            value: {
              err: rejectSimulation
                ? { InstructionError: [0, { Custom: 8 }] }
                : null,
              logs: [],
              fee:
                sends >= 4 ? null : Buffer.from(params[0], "base64")[0] * 5000,
            },
          };
          break;
        case "sendTransaction": {
          sends++;
          if (failSubmission) return new Response("", { status: 503 });
          const tx = getTransactionDecoder().decode(
            Buffer.from(params[0], "base64"),
          );
          const msg = getCompiledTransactionMessageDecoder().decode(
            tx.messageBytes,
          );
          const operation = msg.instructions.find(
            (i) => msg.staticAccounts[i.programAddressIndex] === LOAN,
          );
          if (operation) {
            const keys = operation.accountIndices.map(
              (i) => msg.staticAccounts[i],
            );
            const data = Buffer.from(operation.data),
              op = data[0];
            if (op === 0) {
              const allowed = getAddressDecoder().decode(data.subarray(51, 83));
              const l = await offer(
                keys[1],
                data.readBigUInt64LE(1),
                data[9],
                data[10],
                allowed,
              );
              assert.equal(l.pubkey, keys[0]);
              l.d.set(data.subarray(11, 51), 88);
              loans.push(l);
            } else {
              const l = loans.find((item) => item.pubkey === keys[0]);
              if (op === 3) {
                assert(l.d.subarray(88, 128).equals(data.subarray(11, 51)));
                l.d[9] = 1;
                l.lender = keys[1];
                l.d.set(encode(keys[1]), 48);
                l.d.writeBigInt64LE(now, 128);
                l.d.writeBigInt64LE(now + l.d.readBigInt64LE(120), 136);
              } else if ([1, 2, 5].includes(op)) {
                l.d = l.d.subarray(0, 144);
                l.d.write("SOLOEND1");
                l.d[9] = op === 5 ? 5 : op + 1;
                l.d.writeBigInt64LE(chainNow, 88);
                l.d.set(encode(l.borrower), 96);
                l.d.fill(0, 128);
                Object.defineProperty(l, "account", { value: raw(LOAN, l.d) });
              } else if (op === 6) {
                assert.equal(data[1], 2);
                const H = await repaymentPda(l.pubkey);
                tokens.set(await ata(H), token(H, 0n));
              } else if (op === 8) {
                tokens.delete(
                  await ata(
                    data[1] === 1 ? l.pubkey : await repaymentPda(l.pubkey),
                  ),
                );
              } else if (op === 4) {
                if (l.d[11]) {
                  tokens.set(await ata(l.pubkey), token(l.pubkey, 0n));
                  tokens.set(await ata(primary), token(primary, 325000000n));
                }
                const pending = data[1] === 1 ? l.d.readBigUInt64LE(104) : 0n;
                if (pending) tokens.set(keys[8], token(keys[7], pending));
                l.d.write("SOLOEND1");
                l.d[9] = 4;
                l.d.writeBigInt64LE(now, 88);
                l.d.set(encode(l.borrower), 96);
                l.d.writeBigUInt64LE(200n, 128);
                l.d.writeBigUInt64LE(pending, 136);
                Object.defineProperty(l, "account", {
                  value: raw(LOAN, l.d.subarray(0, 144), reserve + 200),
                  configurable: true,
                });
              } else if (op === 9) {
                tokens.set(keys[2], token(keys[1], 0n));
                l.d.writeBigUInt64LE(0n, 136);
                Object.defineProperty(l, "account", {
                  value: raw(LOAN, l.d.subarray(0, 144), reserve + 200),
                });
              } else if (op === 7) {
                l.d.writeBigUInt64LE(0n, 128);
                Object.defineProperty(l, "account", {
                  value: raw(LOAN, l.d.subarray(0, 144)),
                });
              } else throw Error("Unexpected loan op");
            }
            result = getSignatureFromTransaction(tx);
            break;
          }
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
          result = {
            value: [
              {
                confirmationStatus: holdConfirmation
                  ? "processed"
                  : "confirmed",
                slot: 900 + sends,
                err: failSubmission
                  ? { InstructionError: [0, "Custom"] }
                  : null,
              },
            ],
          };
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
  await context.exposeBinding(
    "signFixture",
    async ({ frame }, address, chain, wire) => {
      assert.equal(new URL(frame.url()).origin, base);
      assert.equal(chain, "solana:devnet");
      const signer = signers.find((s) => s.address === address);
      const signed = await partiallySignTransaction(
        [signer.keyPair],
        getTransactionDecoder().decode(new Uint8Array(wire)),
      );
      return Array.from(getTransactionEncoder().encode(signed));
    },
  );
  await context.addInitScript(providers, [
    ["Phantom", primary],
    ["Solflare", backup],
    ["Backpack", recipient],
  ]);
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
    if (process.env.VAULT_SCREENSHOTS) {
      await mkdir(process.env.VAULT_SCREENSHOTS, { recursive: true });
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
        name: "DeFi made simple. For everyone.",
      })
      .count(),
    1,
  );
  await expectText(".loan-preview", "Devnet only");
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
  assert.deepEqual(publicPageRequests, []);
  await click("#open-vaults");
  await visible("#discover");
  assert.equal(new URL(p.url()).pathname, "/vaults");
  await visit();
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
  await visit(base + "/loans");
  await visible("#loans-panel");
  await visit();
  await visible(".loan-row");
  assert.equal(await p.getByRole("heading", { level: 1 }).innerText(), "Loans");
  assert.equal(await text("#wallet-open"), "Connect wallet");
  assert.equal(await p.locator("main :is(form,input):visible").count(), 0);
  await expectText('.loan-row .pill[data-tone="open"]', "Open");
  await expectText(".loan-row", "7 days to repay");
  const sortBy = p.getByRole("combobox", { name: "Sort by" });
  const rowKeys = () =>
    p
      .locator(".loan-row")
      .evaluateAll((rows) => rows.map((r) => r.pathname.split("/").pop()));
  assert.equal(await sortBy.inputValue(), "soonest");
  assert.deepEqual(await rowKeys(), [loans[0].pubkey, loans[1].pubkey]);
  const readsBeforeSort = discoveryCalls;
  await sortBy.focus();
  await p.keyboard.press("l"); // Native select typeahead for Latest deadline.
  assert.equal(await sortBy.inputValue(), "latest");
  assert.deepEqual(await rowKeys(), [loans[1].pubkey, loans[0].pubkey]);
  assert.equal(discoveryCalls, readsBeforeSort);
  await click("#loan-refresh");
  await expectText("#loan-refresh", "Refresh");
  assert.equal(await sortBy.inputValue(), "latest");
  assert.deepEqual(await rowKeys(), [loans[1].pubkey, loans[0].pubkey]);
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
  await expectText("#offers-link", "Offers for you (1)");
  const invited = await offer(other, 74n, 1, 0, primary);
  invited.d.writeBigInt64LE(now + 200000n, 112);
  loans.push(invited);
  await click("#offers-link");
  await visible(".loan-row");
  assert.equal(await sortBy.inputValue(), "soonest");
  assert.deepEqual(await rowKeys(), [loans[2].pubkey, invited.pubkey]);
  await sortBy.selectOption("latest");
  assert.deepEqual(await rowKeys(), [invited.pubkey, loans[2].pubkey]);
  await expectText("#offers-link", "Offers for you (2)");
  failInvitation = true;
  await click("#loan-refresh");
  await visible("#loan-progress button");
  assert.equal(await sortBy.inputValue(), "latest");
  assert.deepEqual(await rowKeys(), [invited.pubkey, loans[2].pubkey]);
  loans.pop();
  await click("#loan-progress button");
  await expectText("#offers-link", "Offers for you (1)");
  await visible(".loan-row");
  assert.equal(new URL(p.url()).pathname, "/loans/offers");
  assert.equal(await p.locator(".loan-row").count(), 1);
  await visit();
  await expectText("#offers-link", "Offers for you (1)");
  await p.evaluate((key) => window.switchWallet(key), backup);
  await expectText("#offers-link", "Offers for you (0)");
  await expectText("#loan-list", "No offers for you right now");
  assert.equal(await sortBy.inputValue(), "latest");
  await p.evaluate((key) => window.switchWallet(key), primary);
  await expectText("#offers-link", "Offers for you (1)");
  await sortBy.selectOption("soonest");
  await click("#market-link");
  assert.equal(await sortBy.inputValue(), "latest");
  await click("#wallet-open");
  await click(".wallet-solflare");
  await p.waitForSelector("#wallet-dialog", { state: "hidden" });
  assert.equal(
    await p.inputValue("#account"),
    backup,
    "Selecting Solflare should switch the active wallet immediately",
  );
  assert.equal(new URL(p.url()).pathname, "/loans");
  await expectText("#offers-link", "Offers for you (0)");
  await click("#mine-link");
  await expectText("#loan-list", "No loans for this wallet");
  const changeProvider = (name, keys, emit = true) =>
    p.evaluate(
      ([name, keys, emit]) => window.setProviderAccounts[name](keys, emit),
      [name, keys, emit],
    );
  await changeProvider("Solflare", [primary]);
  await expectText("#loan-list", "Borrower");
  await expectText("#offers-link", "Offers for you (1)");
  await changeProvider("Phantom", [recipient]); // inactive provider
  assert.equal(await p.inputValue("#account"), primary);
  await click("#offers-link");
  await visible(".loan-row");
  delayInvites = true;
  await click("#loan-refresh");
  const start = Date.now();
  while (!delayedInvitations && Date.now() - start < 3000)
    await p.waitForTimeout(20);
  assert(delayedInvitations);
  await changeProvider("Solflare", [backup]);
  await expectText("#loan-list", "No offers for you right now");
  await p.waitForTimeout(650);
  await expectText("#offers-link", "Offers for you (0)");
  assert.deepEqual(await rowKeys(), []);
  delayInvites = false;
  await click("#market-link");
  assert.deepEqual(await p.evaluate(() => window.approvals), []);
  // Public browsing never opens a signing request.
  await visit();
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
  await expectText("#view-wallet", primary);
  await expectText(row + " .role", "Primary");
  await click("#wallet-open");
  await p.selectOption("#account", backup);
  await expectText("#view-wallet", backup);
  await expectText(row + " .role", "Backup");
  await click(row);
  await expectText("#role", "Backup");
  await click("#withdraw-choice");
  await p.fill("#amount", "0.1");
  await click("#review-action");
  await visible("#review");
  await changeProvider("Solflare", [backup]);
  await p.evaluate(() => window.dispatchEvent(new Event("focus")));
  assert(await p.isVisible("#review"));
  assert.equal(await p.inputValue("#amount"), "0.1");
  // A missed account event is reconciled on focus, invalidating the old review.
  await changeProvider("Solflare", [recipient], false);
  await p.evaluate(() => {
    const panel = document.querySelector("#vault-info");
    window.walletPanelObserver = new MutationObserver((records) => {
      if (records.length) window.vaultHidden = true;
    });
    window.walletPanelObserver.observe(panel, {
      attributes: true,
      attributeFilter: ["hidden"],
    });
    window.dispatchEvent(new Event("focus"));
  });
  assert(!(await p.isVisible("#review")));
  await expectText("#role", "Recipient");
  assert(!(await p.isVisible("#operation")));
  await expectText("#permissions", "You receive withdrawals");
  assert.equal(await p.inputValue("#account"), recipient);
  await p.setViewportSize(mobile);
  await click("#wallet-open");
  await click(".wallet-backpack");
  await expectText("#role", "Recipient");
  assert.match(await p.getAttribute("#wallet-open", "title"), /Backpack/);
  await changeProvider("Backpack", [primary]);
  await expectText("#role", "Primary");
  await visible("#operation");
  assert.equal(await p.inputValue("#amount"), "");
  await p.locator("#access").evaluate((el) => {
    el.open = false;
  });
  await changeProvider("Backpack", []);
  await expectText("#role", "Viewing without a wallet");
  assert.equal(await p.inputValue("#account"), "");
  assert(!(await p.isVisible("#operation")));
  await changeProvider("Backpack", [recipient]);
  await expectText("#role", "Recipient");
  assert(!(await p.isVisible("#access[open]")));
  await expectText("#reload", "Refresh");
  assert(
    await p.evaluate(() => {
      window.walletPanelObserver.disconnect();
      return !window.vaultHidden;
    }),
    "Changing accounts must not hide the vault panel",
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
  await expectText("#role", "Primary");
  assert.equal(await p.inputValue("#account"), primary);
  assert.equal(sends, 0);
  assert.deepEqual(await p.evaluate(() => window.approvals), []);
  await sameDocument();

  // Old public bookmarks keep their address and never select a signer.
  await visit(base + "/?wallet=" + primary);
  await visible(row);
  assert.equal(p.url(), base + "/vaults?wallet=" + primary);
  await expectText("#view-label", "read only");
  await click("#exit-view");
  assert.equal(p.url(), base + "/vaults");

  // Disconnect is persistent, even while the provider still exposes accounts.
  await click("#wallet-open");
  await click("#disconnect");
  await p.evaluate((key) => {
    window.switchWallet(key); // stale callback after unsubscribe
    window.dispatchEvent(new Event("focus"));
  }, primary);
  assert.equal(await p.inputValue("#account"), "");
  await visible("#discover");
  // Phantom's selected publicKey can change independently of the accounts
  // authorized through Wallet Standard. Exercise the two APIs separately.
  await visit(base + "/vaults/" + first.pubkey);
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
  await expectText("#role", "Primary");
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
  await click("#withdraw-choice");
  await resumePhantom(recipient);
  await expectText("#role", "Recipient");
  assert(!(await p.isVisible("#operation")));
  await p.waitForTimeout(720);
  assert.equal(
    await p.evaluate(() => window.trustedChecks.length),
    1,
    "One refresh, no loop from connect or settled events",
  );
  await resumePhantom(primary);
  await expectText("#role", "Primary");
  await click("#withdraw-choice");
  await p.fill("#amount", "0.1");
  await click("#review-action");
  await visible("#review");
  await resumePhantom(primary);
  await p.waitForFunction(() => window.publishedChanges === 3);
  assert.equal(await p.evaluate(() => window.trustedChecks.length), 3);
  assert(await p.isVisible("#review"));
  assert.equal(await p.inputValue("#amount"), "0.1");
  // A delayed refresh blocks approval and cannot restore a previous
  // account after Phantom supplies a newer explicit selection.
  await waitOnTrust(primary);
  await click("#review button[value=confirm]");
  await p.waitForTimeout(160);
  assert.deepEqual(await p.evaluate(() => window.approvals), []);
  await phantomChange(recipient);
  await changeProvider("Phantom", [recipient]);
  await finishTrust();
  await expectText("#role", "Recipient");
  assert.deepEqual(await p.evaluate(() => window.approvals), []);
  await resumePhantom(primary);
  await expectText("#role", "Primary");
  await p.evaluate(() => {
    window.trustedKey = undefined;
    window.trustMode = undefined;
  });

  await changeProvider("Phantom", [primary, recipient]);
  await click("#withdraw-choice");
  await p.fill("#amount", "0.1");
  await click("#review-action");
  await visible("#review");
  await phantomChange(primary);
  assert(await p.isVisible("#review"));
  await phantomChange(recipient, true, false);
  await p.evaluate(() => window.dispatchEvent(new Event("focus")));
  await expectText("#role", "Recipient");
  assert(!(await p.isVisible("#review")));
  assert(!(await p.isVisible("#operation")));
  await phantomChange(recipient, false);
  await p.evaluate(() => window.dispatchEvent(new Event("focus")));
  await phantomChange(primary, false);
  await expectText("#role", "Primary");
  // Native notification first, with stale authorizations. Clear the old
  // signer immediately. Only activate the new key once it is authorized.
  await changeProvider("Phantom", [primary]);
  await phantomChange(recipient);
  await visible("#wallet-reconnect");
  assert.equal(await p.inputValue("#account"), "");
  await changeProvider("Phantom", [recipient]);
  await expectText("#role", "Recipient");
  assert(!(await p.isVisible("#wallet-reconnect")));
  await click("#back");
  await expectText("#view-wallet", recipient);
  await click("#loans-link");
  await expectText("#offers-link", "Offers for you (0)");
  await changeProvider("Phantom", [primary, recipient]);
  await phantomChange(primary);
  await expectText("#offers-link", "Offers for you (1)");
  await click("#mine-link");
  await expectText("#loan-list", "Borrower");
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
  await expectText("#loan-list", "Borrower");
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
  await expectText("#loan-list", "Borrower");
  // A return value alone cannot override two unchanged signer sources.
  await resumePhantom(recipient, "return-only");
  await visible("#wallet-reconnect");
  assert.equal(await p.inputValue("#account"), "");
  await click("#reconnect-phantom");
  await expectText("#loan-list", "Borrower");
  // Even a late success after the bounded timeout needs explicit recovery.
  await waitOnTrust(primary);
  await p
    .locator("#wallet-reconnect")
    .waitFor({ state: "visible", timeout: 7000 });
  await finishTrust();
  await p.evaluate(() => window.dispatchEvent(new Event("focus")));
  assert.equal(await p.inputValue("#account"), "");
  await click("#reconnect-phantom");
  await expectText("#loan-list", "Borrower");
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
  assert.equal(await p.inputValue("#account"), backup);
  await click("#wallet-open");
  await click(".wallet-phantom");
  await expectText("#loan-list", "Borrower");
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
  assert.equal(sends, 0);
  await sameDocument();
  // Start the single-wallet Vault journey with a fresh document.
  await visit(base + "/vaults");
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
  await visit();
  await visible("#setup");
  await p.goBack();
  await visible("#discover");
  await p.goForward();
  await visible("#setup");
  await click("#back");
  await click("#discover");
  await shot("02-providers");
  await p.evaluate(() => {
    window.delayConnect = true;
  });
  await click(".wallet-phantom");
  await expectText("#wallet-help", "Waiting for wallet approval");
  assert.equal(
    await p.evaluate(() => document.activeElement.id),
    "wallet-close",
  );
  await p.keyboard.press("Escape");
  await click("#discover");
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
  slow = true;
  await click("#list-refresh");
  await expectText("#list-refresh-label", "Updating");
  assert(await p.isVisible(row));
  await expectText("#list-refresh-label", "Refresh");
  slow = false;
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
  await compact(
    "Withdraw from vault",
    recipient,
    first.pubkey,
    "1.25 SOL",
    "only the network fee",
  );
  await fullDetails(primary, recipient);
  await shot("withdraw-review");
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
  await traceRoutes();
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
  await compact(
    "Deposit to vault",
    "0.1 SOL",
    first.pubkey,
    recipient,
    "0.100005 SOL",
  );
  await fullDetails(primary);
  failDetail = true;
  await click("#review button[value=confirm]");
  await expectText("#status", "Transaction confirmed; updating details.");
  await expectText("#metric-spendable", "1.15");
  assert(await p.isVisible("#vault-info"));
  failDetail = false;
  await click("#retry-details");
  await expectText("#metric-spendable", "1.25");
  assert.equal(sends, 2);
  await p.fill("#amount", "0.23");
  await click("#reload");
  await p.waitForFunction(() => !document.querySelector("#reload").disabled);
  assert.equal(await p.inputValue("#amount"), "0.23");
  assert(await p.isVisible("#access[open]"));
  await expectRoutes();
  await visit();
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
  assert(
    await p
      .locator('[aria-controls="deposit-help"]')
      .evaluate((b) => document.activeElement === b),
  );
  await p.keyboard.press("Space");
  await checkHelp("deposit-help");
  await p.keyboard.press("Escape");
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
  await expectText("#primary-address", primary);
  assert.equal(await p.inputValue("#account"), primary);
  await p.selectOption("#backup", backup);
  await click("#confirm-recipient");
  await click("#create");
  await visible("#review");
  await compact(
    "Create vault",
    backup,
    recipient,
    "0.500635725 SOL",
    "cannot be changed",
    "0.00001 SOL",
    "0.000625725 SOL",
  );
  await fullDetails(primary, backup, recipient, "0.500635725 SOL");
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
  // A second signer must not replace the first signer's approval.
  await p.evaluate(() => {
    window.alterFirst = true;
  });
  await click("#review button[value=confirm]");
  await expectText("#status", "changed another signature");
  assert.equal(sends, 2);
  await p.evaluate(() => {
    window.alterFirst = false;
  });
  await click("#create");
  await visible("#review");
  failList = true;
  await traceRoutes();
  await click("#review button[value=confirm]");
  await visible("#created");
  assert(!(await p.isVisible("#notice")));
  await visible("#created-tx");
  await expectText("#list-status", "Only the list refresh failed");
  assert.equal(new URL(p.url()).pathname, "/vaults");
  assert.equal(sends, 3);
  await expectRoutes(["replaceState", "/vaults"]);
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
  await visit();
  await visible("#check-pending");
  await expectText("#role", "Primary");
  const pendingRaw = () =>
    p.evaluate((key) => localStorage.getItem(key), PENDING_KEY);
  const saved = await pendingRaw();
  assert.equal(
    JSON.parse(saved).summary,
    "Review deposit\nVault: " + new URL(p.url()).pathname.split("/").pop(),
  );
  await expectText("#pending-context", "Vault");
  assert((await text("#announcement")).includes("Check pending transaction"));
  await p.locator("#check-pending").focus();
  await p.keyboard.press("Enter");
  await expectText("#status", "Could not verify");
  assert.equal(await pendingRaw(), saved);
  assert.equal(sends, 4);
  await click("#dismiss-notice");
  assert.equal(
    await p.evaluate(() => document.activeElement.id),
    "check-pending",
  );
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
  await visit(base + "/");
  for (const [name, key] of [
    ["Phantom", primary],
    ["Solflare", backup],
    ["Backpack", recipient],
  ]) {
    await click("#wallet-open");
    await click(".wallet-" + name.toLowerCase());
    await click("#wallet-open");
    await p.selectOption("#account", key);
    await visit();
    await p.waitForFunction(
      (key) => document.querySelector("#account").value === key,
      key,
    );
    assert.deepEqual(await p.evaluate(() => window.connectionRequests), []);
    await p.evaluate(() => sessionStorage.setItem("mock-connect", "silent"));
    await visit();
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
  await visit();
  await p.waitForFunction(() => window.connectionRequests.length === 1);
  assert.equal(await text("#wallet-open"), "Connect wallet");
  assert.deepEqual(await p.evaluate(() => window.approvals), []);
  await p.evaluate(() => sessionStorage.removeItem("mock-connect"));
  await visit();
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
  await visit();
  assert.equal(await text("#wallet-open"), "Connect wallet");
  assert.deepEqual(await p.evaluate(() => window.connectionRequests), []);
  await peer.close();
  // Loan flows exercise real message construction with wallet and RPC doubles.
  await visit(base + "/loans");
  await visible(".loan-row");
  await click("#mine-link");
  await visible(".loan-empty");
  assert.equal(await sortBy.inputValue(), "current");
  await sortBy.selectOption("recent");
  await click(".loan-empty button");
  await click(".wallet-phantom");
  await visible(".loan-row");
  assert.equal(await sortBy.inputValue(), "recent");
  await shot("my-loans");
  await traceRoutes();
  await click("#mine-link");
  await expectRoutes();
  await p.evaluate(() => {
    document.querySelector("#loan-refresh").click();
    window.listRetained =
      !document.querySelector("#loan-list").hidden &&
      !!document.querySelector(".loan-row");
  });
  assert(await p.evaluate(() => window.listRetained));
  await expectText("#loan-refresh", "Refresh");
  await click("#new-loan");
  assert(!(await sortBy.isVisible()));
  await visit();
  await p.waitForFunction(
    (key) => document.querySelector("#account").value === key,
    primary,
  );
  assert.equal(await p.locator("#borrower-wallet, #loan-balance").count(), 0);
  assert(!(await text("#loan-form")).includes(primary));
  const values = (id) => p.locator(id + " dd").allTextContents();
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
  await p.fill("#principal", "0.000001");
  await p.fill("#interest", "0.01");
  await expectText("#offer-summary", "0.000001001 SOL");
  await p.selectOption("#principal-asset", "USDC");
  assert.equal(await p.inputValue("#collateral-asset"), "SOL");
  await p.selectOption("#collateral-asset", "USDC");
  assert.equal(await p.inputValue("#principal-asset"), "SOL");
  await p.selectOption("#collateral-asset", "SOL");
  assert.equal(await p.inputValue("#principal-asset"), "USDC");
  await click("#same-asset");
  assert.equal(await p.inputValue("#collateral-asset"), "USDC");
  await p.selectOption("#principal-asset", "SOL");
  assert.equal(await p.inputValue("#collateral-asset"), "SOL");
  await p.selectOption("#principal-asset", "USDC");
  await expectText("#offer-summary", "0.000002 USDC");
  await click('[aria-controls="interest-help"]');
  await expectText("#rounding", "0.000001 USDC");
  await p.keyboard.press("Escape");
  await p.fill("#interest", "0");
  assert.deepEqual(await values("#offer-summary"), [
    "220 USDC",
    "0.000001 USDC",
    "0%",
    "0 USDC",
    "0.000001 USDC",
  ]);
  await click("#same-asset");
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
  await p.selectOption("#principal-asset", "SOL");
  await p.fill("#principal", "0.1");
  await p.fill("#collateral", "25");
  await p.fill("#interest", "5");
  const expected = ["25 USDC", "0.1 SOL", "5%", "0.005 SOL", "0.105 SOL"];
  assert.deepEqual(await values("#offer-summary"), expected);
  const choose = (group, value) =>
    click('input[name="' + group + '"][value="' + value + '"]');
  await choose("term", "custom");
  await p.fill("#loan-duration", "30");
  await p.selectOption("#duration-unit", "3600");
  assert.deepEqual(await values("#offer-summary"), expected);
  await p.locator('input[name="term"]:checked').press("ArrowLeft");
  assert(await p.isChecked('input[name="term"][value="30"]'));
  assert.deepEqual(await values("#offer-summary"), expected);
  await choose("window", "custom");
  await p.fill("#fund-by", "2020-01-01T10:00");
  await expectText("#expires", "future");
  await p.fill("#fund-by", "2036-04-15T10:30");
  await expectText("#expires", "2036");
  await expectText("#expires", "UTC");
  await p.selectOption("#collateral-asset", "SOL");
  await p.fill("#collateral", "0.01");
  await p.fill("#interest", "2.35");
  await click("#review-offer");
  await visible("#review");
  await compact(
    "Create public offer",
    "0.01 SOL",
    "0.1 USDC",
    "0.00235 USDC",
    "0.010630725 SOL",
  );
  await fullDetails("Rounding", primary);
  await expectText("#review", "0.10235 USDC");
  await expectText("#review", "2.35%");
  const chosenDeadline = await p
    .locator("#fund-by")
    .evaluate((input) =>
      new Date(input.value)
        .toISOString()
        .replace("T", " ")
        .replace(".000Z", " UTC"),
    );
  await expectText("#review", chosenDeadline);
  await click("#review button[value=cancel]");
  await expectText("#status", "Cancelled.");
  await p.selectOption("#collateral-asset", "USDC");
  await p.fill("#collateral", "25");
  await p.fill("#interest", "5");
  await choose("window", "3");
  assert(!(await p.isVisible("#fund-by")));
  await shot("loan-public-create");
  await p.setViewportSize(mobile);
  await shot("mobile-loan-public-create");
  await p.setViewportSize(dimensions);
  assert.deepEqual(await values("#lender-summary"), ["0.001 SOL", "0.101 SOL"]);
  await choose("audience", "restricted");
  await p.fill("#allowed-lender", backup);
  await shot("loan-create");
  await p.setViewportSize(mobile);
  await shot("mobile-loan-create");
  await click('[aria-controls="fee-policy"]');
  await expectText("#fee-policy", "separate from your interest");
  await checkHelp("fee-policy");
  await expectText("#lender-summary", "0.101 SOL");
  await p.keyboard.press("Escape");
  await info.click();
  await expectText("#rounding", "0.000000001 SOL");
  await checkHelp("interest-help");
  await shot("mobile-interest-help");
  await click("#principal");
  assert(!(await p.isVisible("#interest-help")));
  await p.setViewportSize({ width: 320, height: 680 });
  await shot("narrow-loan-create");
  await p.setViewportSize(mobile);
  await click("#review-offer");
  await expectText("#status", "Not enough devnet USDC");
  await expectText("#status", "Collateral needs 25 USDC");
  await expectText("#status", "Add 25 USDC");
  assert(!(await text("#status")).includes("This wallet has"));
  assert.deepEqual(await p.evaluate(() => window.approvals), []);
  const fundedUsdc = Buffer.alloc(165);
  fundedUsdc.set(encode(USDC));
  fundedUsdc.set(encode(primary), 32);
  fundedUsdc.writeBigUInt64LE(300000000n, 64);
  fundedUsdc[108] = 1;
  tokens.set(await ata(primary), raw(TOKEN, fundedUsdc));
  rejectSimulation = true;
  await click("#review-offer");
  await expectText("#status", "Simulation failed");
  assert.equal(await p.isVisible("#review"), false);
  assert.deepEqual(await p.evaluate(() => window.approvals), []);
  rejectSimulation = false;
  assert.equal(await p.inputValue("#allowed-lender"), backup);
  await click("#retry-action");
  await visible("#review");
  await expectText("#review", backup);
  await expectText("#review", "0.000005 SOL");
  await compact(
    "Create restricted offer",
    "25 USDC",
    backup,
    "0.1 SOL",
    "5%",
    "0.005 SOL",
    "0.105 SOL",
    "Lender pays",
    "0.101 SOL",
    "Includes 1% fee",
    "0.001 SOL",
    "0.00125645 SOL",
  );
  assert(!(await text("#review")).includes(primary));
  assert.equal(await text("#review-note"), "Collateral at risk if unpaid");
  assert(!(await text("#review")).includes("The lender pays "));
  await click("#risk-info");
  await checkHelp("risk-help");
  await expectText("#risk-help", "lender can claim it");
  await p.keyboard.press("Escape");
  assert(await p.isVisible("#review"));
  await click('[aria-controls="rent-help"]');
  await expectText("#rent-help", "Solana locks SOL");
  await checkHelp("rent-help");
  await p.keyboard.press("Escape");
  assert(await p.isVisible("#review"));
  await fullDetails(
    primary,
    backup,
    "separate from your interest",
    "Rounding",
    "permanently",
  );
  const reviewed = await values("#review-text");
  for (const value of [
    ...expected,
    "0.001 SOL",
    "0.101 SOL",
    "30 days from funding",
  ])
    assert(reviewed.includes(value), value);
  await shot("mobile-loan-review");
  await p.evaluate(() => {
    window.rejectLoan = true;
  });
  await click("#review button[value=confirm]");
  await expectText("#status", "Wallet rejected");
  assert(!(await text("#status")).includes("SIGNER_INTERNAL"));
  await expectText("#retry-action", "Review again");
  assert.equal(await p.inputValue("#interest"), "5");
  assert.equal(await p.inputValue("#principal"), "0.1");
  assert(!(await p.isVisible("#transaction")));
  assert.equal(sends, 4);
  await p.evaluate(() => {
    window.rejectLoan = false;
  });
  await p.setViewportSize(dimensions);
  const review = async () => {
    await click("#review-offer");
    await visible("#review");
  };
  const noSend = async (reason) => {
    await click("#review button[value=confirm]");
    await expectText("#status", reason);
    assert.equal(sends, 4);
    assert.equal(await pendingRaw(), null);
  };
  const promptCount = await p.evaluate(() => window.approvals.length);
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
  wrongNetwork = true;
  await noSend("not Solana devnet");
  wrongNetwork = false;
  assert.equal(await p.evaluate(() => window.approvals.length), promptCount);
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
  await review();
  await p.evaluate(() => {
    window.pauseApproval = true;
  });
  await click("#review button[value=confirm]");
  await p.waitForFunction(() => !!window.releaseApproval);
  wrongNetwork = true;
  await p.evaluate(() => {
    window.pauseApproval = false;
    window.releaseApproval();
    delete window.releaseApproval;
  });
  await expectText("#status", "not Solana devnet");
  wrongNetwork = false;
  assert.equal(sends, 4);
  assert.equal(await pendingRaw(), null);
  await p.evaluate(() => {
    document.querySelector("#review-offer").click();
    document.querySelector("#review-offer").click();
  });
  await visible("#review");
  await shot("loan-review");
  await click("#review-details summary");
  await p.locator("#review-text").scrollIntoViewIfNeeded();
  await shot("loan-review-details");
  await click("#review-details summary");
  await traceRoutes();
  await p.evaluate(() => {
    window.pauseApproval = true;
  });
  await click("#review button[value=confirm]");
  await p.waitForFunction(() => !!window.releaseApproval);
  await expectText("#status", "Awaiting wallet approval");
  await p.evaluate((key) => {
    window.switchWallet(key);
    window.pauseApproval = false;
    window.releaseApproval();
    delete window.releaseApproval;
  }, primary);
  await expectText("#announcement", "Submitted.");
  await expectRoutes();
  assert.equal(await p.inputValue("#principal"), "0.1");
  failClock = true;
  await expectText("#status", "Transaction confirmed; updating details.");
  await visible("#retry-details");
  const created = loans.at(-1);
  await expectRoutes(["replaceState", "/loans/" + created.pubkey]);
  await visible("#loan-details");
  assert(!(await p.isVisible("#loan-form")));
  await expectText("#loan-head", "Loan offer created");
  await expectText("#phase", "Confirmed");
  await expectText("#loan-facts", "0.105 SOL");
  await expectText("#confirmed-address", created.pubkey);
  await expectText("#sync-message", "without signing again");
  assert.equal(await p.inputValue("#account"), primary);
  assert.equal(await p.locator("#loan-actions button").count(), 0);
  assert.equal(sends, 5);
  const explorerLink = await p.getAttribute("#transaction", "href");
  assert.match(explorerLink, /explorer.solana.com\/tx\/.*cluster=devnet/);
  await shot("creation-read-failure");
  await p.setViewportSize(mobile);
  await shot("mobile-creation-read-failure");
  failClock = false;
  await click("#retry-details");
  await expectText("#status", "Loan offer created.");
  assert.equal(await p.getAttribute("#transaction", "href"), explorerLink);
  await p.setViewportSize(dimensions);
  await expectRoutes(["replaceState", "/loans/" + created.pubkey]);
  assert.equal(created.d.readBigUInt64LE(104), 105000000n);
  assert.equal(created.d.readBigInt64LE(120), 30n * 86400n);
  const windowSecs = created.d.readBigInt64LE(112) - now;
  assert(windowSecs >= 259200n && windowSecs < 259500n);
  await expectText('#phase[data-tone="open"]', "Open");
  assert.equal(p.url(), base + "/loans/" + created.pubkey);
  await expectText("#loan-actions", "Cancel offer");
  await expectText("#loan-parties", backup);
  await shot("loan-created");
  assert.equal(sends, 5);
  await click("#market-link");
  await visible(".loan-row");
  assert.equal(await p.locator(".loan-row").count(), 2);
  await visit(base + "/loans/" + created.pubkey);
  await expectText("#loan-actions", "Cancel offer");
  await p.evaluate((key) => window.switchWallet(key), other);
  await expectText(
    "#loan-actions",
    "neither the borrower nor the invited lender",
  );
  assert(!(await p.isVisible("#loan-actions button")));
  await p.evaluate((key) => window.switchWallet(key), backup);
  await expectText("#loan-actions", "Fund offer");
  created.d.writeBigUInt64LE(2000000000n, 88);
  await click("#loan-actions button");
  await expectText("#status", "Loan changed");
  assert(!(await p.isVisible("#review")));
  created.d.writeBigUInt64LE(100000000n, 88);
  await click("#loan-refresh");
  await expectText("#loan-actions", "Fund offer");
  await click("#loan-actions button");
  await visible("#review, #notice.error");
  assert(await p.isVisible("#review"), await text("#status"));
  await p.evaluate((key) => window.switchWallet(key), primary);
  await expectText("#loan-actions", "Cancel offer");
  assert(!(await p.isVisible("#review")));
  assert.equal(sends, 5);
  await p.evaluate((key) => window.switchWallet(key), backup);
  await expectText("#loan-actions", "Fund offer");
  await click("#loan-actions button");
  await compact(
    "Fund loan",
    "0.101 SOL",
    "0.1 SOL",
    "0.001 SOL",
    "0.105 SOL",
    primary,
    "Fund before",
    "30 days",
    "0.101005 SOL",
  );
  await fullDetails("Fee destination", backup);
  await shot("fund-review");
  created.d.writeBigUInt64LE(1200000000n, 104);
  await click("#review button[value=confirm]");
  await expectText("#status", "Loan changed");
  assert.equal(sends, 5);
  created.d.writeBigUInt64LE(105000000n, 104);
  await click("#retry-action");
  await expectText("#loan-actions", "Fund offer");
  await click("#loan-actions button");
  await visible("#review");
  await p.evaluate(() => {
    window.pauseApproval = true;
  });
  await click("#review button[value=confirm]");
  await expectText("#status", "Awaiting wallet approval");
  await p.waitForFunction(() => !!window.releaseApproval);
  await shot("loan-approval");
  // An old wallet signature returning after the user switches accounts is discarded.
  await p.evaluate((key) => {
    window.switchWallet(key);
    window.pauseApproval = false;
    window.releaseApproval();
  }, primary);
  await expectText("#loan-actions", "Cancel offer");
  await p.waitForFunction(
    () => !document.querySelector("#wallet-open").disabled,
  );
  assert.equal(sends, 5);
  assert(!(await p.isVisible("#transaction")));
  await p.evaluate((key) => window.switchWallet(key), backup);
  await expectText("#offers-link", "Offers for you (1)");
  await traceRoutes();
  await click("#loan-actions button");
  await visible("#review");
  failPoll = true;
  await click("#review button[value=confirm]");
  await expectText("#status", "Check its status");
  assert.equal(sends, 6);
  assert.equal(await p.inputValue("#account"), backup);
  await expectText("#offers-link", "Offers for you (1)");
  await visible("#check-pending");
  await expectText("#pending-context", "Loan");
  assert.equal(
    JSON.parse(await pendingRaw()).summary,
    "Fund offer\nLoan: " + new URL(p.url()).pathname.split("/").pop(),
  );
  failPoll = false;
  await click("#check-pending");
  await expectText("#status", "Offer funded.");
  await expectText('#phase[data-tone="active"]', "Active");
  await expectText("#offers-link", "Offers for you (0)");
  assert.equal(sends, 6);
  await expectRoutes();
  await visit();
  await expectText('#phase[data-tone="active"]', "Active");
  await click("#wallet-open");
  await click(".wallet-phantom");
  await expectText("#loan-actions", "Repay loan");
  assert.equal(await text("#loan-facts dt:first-child"), "Repay before");
  await expectText("#loan-facts", "Original offer expiry");
  await expectText(
    "#loan-details details:last-of-type summary",
    "On-chain details",
  );
  await shot("loan-active");
  await p.setViewportSize(mobile);
  await shot("mobile-loan-active");
  const loanURL = p.url();
  const fold = "#loan-details details:first-of-type";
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
  await compact("Repay loan", "0.105 SOL", "25 USDC", backup, "Repay before");
  await fullDetails(primary);
  const beforeScroll = await p.evaluate(() => scrollY);
  assert(beforeScroll > 0);
  holdConfirmation = true;
  await click("#review button[value=confirm]");
  await expectText("#announcement", "Submitted.");
  assert.match(
    await p.getAttribute("#transaction", "href"),
    /explorer.solana.com\/tx\/.*cluster=devnet/,
  );
  assert.equal(await p.getAttribute("#announcement", "role"), "status");
  assert.equal(await p.getAttribute("#announcement", "aria-atomic"), "true");
  await expectText("#phase", "Active");
  assert(!(await text("#loans-panel")).includes("Wallet balance"));
  await p.waitForTimeout(1600);
  assert.equal(sends, 7);
  assert.equal(await text("#phase"), "Active");
  assert.equal(await p.evaluate(() => scrollY), beforeScroll);
  assert(await p.isVisible(tech + "[open]"));
  failInvitation = true;
  holdConfirmation = false;
  await expectText("#status", "Transaction confirmed; updating details.");
  await visible("#retry-details");
  await expectText("#phase", "Active");
  assert(await p.locator("#loan-actions").evaluate((e) => e.inert));
  assert(!(await text("#loans-panel")).includes("Wallet balance"));
  assert(await p.isVisible("#transaction"));
  // Automatic retry must only read. Status and actions update together.
  await expectText("#phase", "Repaid");
  await expectText("#maintenance", "Refund state rent");
  assert.equal(p.url(), loanURL);
  assert(
    await p.evaluate(
      () => window.beforeLoan === document.querySelector("#loan-details"),
    ),
  );
  assert(await p.isVisible(tech + "[open]"));
  assert(
    await p.evaluate(
      () => scrollY > 0 && document.activeElement.id !== "status",
    ),
  );
  assert(!(await p.isVisible("#loan-actions button")));
  await expectText("#archive", "unavailable");
  assert(!(await p.isVisible(fold + "[open]")));
  await expectText("#maintenance", "Refund state rent");
  await expectText("#maintenance .address", primary);
  await visible(
    '#maintenance button:has-text("Close empty collateral account")',
  );
  await p.setViewportSize(dimensions);
  await shot("loan-cleanup");
  await p.setViewportSize(mobile);
  await shot("mobile-loan-receipt");
  assert.equal(sends, 7);
  await expectText("#cleanup-state", "2 steps");
  await p.getByRole("button", { name: /^Refund state rent/ }).click();
  const refundScroll = await p.evaluate(() => scrollY);
  await visible("#review");
  await compact("Refund loan rent", primary, "0.0000002 SOL");
  await fullDetails("Fixed destination");
  await click("#review button[value=confirm]");
  await expectText("#status", "State rent refunded");
  await visible("#loan-details");
  assert(!(await p.isVisible(fold + "[open]")));
  await expectText("#maintenance", "Close empty collateral account");
  assert(
    !(await p.isVisible('#maintenance button:has-text("Refund state rent")')),
  );
  await expectText("#cleanup-state", "1 step");
  assert.equal(sends, 8);
  assert(
    Math.abs((await p.evaluate(() => scrollY)) - refundScroll) < 5,
    "Refund must preserve the viewport",
  );
  assert(await p.isVisible(tech + "[open]"));
  await shot("mobile-loan-next-step");
  await p.emulateMedia({ reducedMotion: "reduce" });
  await click("#maintenance button.secondary");
  await compact("Close empty collateral account", primary, "0.000625725 SOL");
  await click("#review button[value=confirm]");
  await expectText("#maintenance", "All cleanup complete");
  await expectText("#status", "Empty collateral account closed.");
  assert.equal(await p.locator("#maintenance button").count(), 0);
  assert.equal(sends, 9);
  await expectRoutes();
  assert(await p.evaluate(() => document.getAnimations().length === 0));
  assert(!(await p.isVisible(fold + "[open]")));
  await shot("mobile-cleanup-complete");
  await p.emulateMedia({ reducedMotion: "no-preference" });
  // A real user can open a direct link after a deadline, or take an
  // ineligible action to review without sending anything.
  await p.setViewportSize(dimensions);
  const reviewOnly = async (label, check) => {
    await p.getByRole("button", { name: label }).click();
    await expectText("#review", check);
    await click("#review button[value=cancel]");
    await expectText("#status", "Cancelled.");
  };
  const draft = loans[0];
  await visit(base + "/loans/" + draft.pubkey);
  await expectText("#loan-actions", "Cancel offer");
  await reviewOnly("Cancel offer", primary);
  draft.d.writeBigInt64LE(now, 112);
  await click("#loan-refresh");
  await expectText("#phase", "expired");
  await reviewOnly("Return collateral", primary);

  draft.d[9] = 1;
  draft.d.set(encode(backup), 48);
  draft.lender = backup;
  draft.d.writeBigInt64LE(now - 60n, 128);
  draft.d.writeBigInt64LE(60n, 120);
  draft.d.writeBigInt64LE(now, 136);
  await click("#loan-refresh");
  await expectText('#phase[data-tone="danger"]', "Past due");
  await reviewOnly("Send collateral to lender", backup);
  draft.d.writeBigInt64LE(300n, 120);
  draft.d.writeBigInt64LE(now + 240n, 136);
  const lenderAccount = await ata(backup),
    H = await repaymentPda(draft.pubkey),
    hold = await ata(H);
  function token(owner, amount) {
    const a = Buffer.alloc(165);
    a.set(encode(USDC));
    a.set(encode(owner), 32);
    a[108] = 1;
    a.writeBigUInt64LE(amount, 64);
    return raw(TOKEN, a);
  }
  tokens.set(await ata(primary), token(primary, 1000000000n));
  tokens.set(lenderAccount, token(other, 0n));
  await click("#loan-refresh");
  await expectText("#loan-actions", "Repay loan");
  await click("#loan-actions button");
  await expectText("#review", "Pending delivery");
  await compact("Repay loan", backup, "132 USDC", "Pending delivery");
  await fullDetails(hold, lenderAccount);
  await shot("loan-fallback-review");
  // Restoring the lender while review is open changes the payment path.
  // Require a fresh review rather than signing the stale fallback transaction.
  tokens.set(lenderAccount, token(backup, 0n));
  await click("#review button[value=confirm]");
  await expectText("#status", "destination or account rent changed");
  assert.equal(sends, 9);
  tokens.set(lenderAccount, token(other, 0n));
  await click("#loan-actions button");
  await expectText("#review", "Pending delivery");
  await click("#review button[value=confirm]");
  await expectText('#phase[data-tone="warning"]', "Delivery pending");
  await expectText("#loan-actions", "Deliver pending USDC");
  await shot("loan-pending-delivery");
  await click("#loan-actions > button.primary");
  await expectText("#status", "Restore");
  assert.equal(sends, 10);
  tokens.set(lenderAccount, token(backup, 0n));
  await click("#loan-actions > button.primary");
  await compact("Deliver pending USDC", backup, "132 USDC");
  await fullDetails(lenderAccount);
  await traceRoutes();
  await click("#review button[value=confirm]");
  await expectText("#phase", "Repaid");
  await expectText("#maintenance", "Close empty repayment account");
  assert(!(await p.isVisible(fold + "[open]")));
  await reviewOnly("Close empty repayment account", primary);
  tokens.set(hold, token(H, 7000n));
  await click("#loan-refresh");
  await expectText("#maintenance", "Surplus goes to the recovery treasury");
  await expectText("#maintenance .address", await ata(RECOVERY));
  assert(!(await p.isVisible(fold + "[open]")));
  await reviewOnly("Sweep surplus repayment USDC", RECOVERY);
  await p
    .getByRole("button", { name: /^Sweep surplus repayment USDC/ })
    .click();
  await compact(
    "Recover surplus",
    RECOVERY,
    "0.007 USDC",
    "sender receives no refund",
  );
  await fullDetails(await ata(RECOVERY));
  tokens.set(hold, token(H, 8000n));
  await click("#review button[value=confirm]");
  await expectText("#status", "Balance or destination changed");
  assert.equal(sends, 11);

  await expectRoutes();
  await click("#loan-refresh");
  await expectText("#maintenance", "0.008 USDC");
  await p
    .getByRole("button", { name: /^Sweep surplus repayment USDC/ })
    .click();
  await click("#review button[value=confirm]");
  await expectText("#status", "Surplus USDC sent");
  await expectText("#maintenance", "Close empty repayment account");
  await p
    .getByRole("button", { name: /^Close empty repayment account/ })
    .click();
  await click("#review button[value=confirm]");
  await expectText("#status", "Empty repayment account closed");
  await expectRoutes();
  assert.equal(sends, 13);
  // Mixed live offers and receipts in the same wallet.
  const active = await offer(primary, 75n, 0, 1);
  active.d[9] = 1;
  active.d.set(encode(backup), 48);
  active.lender = backup;
  active.d.writeBigInt64LE(now, 128);
  active.d.writeBigInt64LE(now + 604800n, 136);
  const expired = await offer(primary, 76n, 1, 0);
  expired.d.writeBigInt64LE(now - 60n, 112);
  const cancelled = await offer(primary, 77n, 1, 1);
  cancelled.d = cancelled.d.subarray(0, 144);
  cancelled.d.write("SOLOEND1");
  cancelled.d[9] = 2;
  cancelled.d.writeBigInt64LE(now - 600n, 88);
  cancelled.d.set(encode(primary), 96);
  Object.defineProperty(cancelled, "account", {
    value: raw(LOAN, cancelled.d),
  });
  created.d = created.d.subarray(0, 144);
  loans.push(active, expired, cancelled, await offer(primary, 78n, 1, 0));
  await click("#mine-link");
  for (const [label, tone] of [
    ["Open", "open"],
    ["Active", "active"],
    ["Offer expired", "warning"],
    ["Repaid", "success"],
    ["Cancelled", "closed"],
  ]) {
    await expectText('.loan-row .pill[data-tone="' + tone + '"]', label);
  }
  // A separate choice survives creation, repayment, cleanup and hard reloads.
  assert.equal(await sortBy.inputValue(), "recent");
  const statuses = () => p.locator(".loan-row .pill").allTextContents();
  assert.equal((await statuses())[0], "Repaid");
  await sortBy.selectOption("current");
  assert.deepEqual((await statuses()).slice(0, 2), ["Open", "Active"]);
  await sortBy.selectOption("status");
  const byStatus = await statuses();
  assert.deepEqual(byStatus, [...byStatus].sort());
  await click("#loan-refresh");
  await expectText("#loan-refresh", "Refresh");
  assert.deepEqual(await statuses(), byStatus);
  await shot("loan-statuses");
  await p.setViewportSize(mobile);
  await shot("mobile-loan-statuses");
  await p.setViewportSize({ width: 320, height: 680 });
  await shot("narrow-loan-statuses");
  // Timers are hints only. A missing chain response never enables settlement.
  await p.setViewportSize(dimensions);
  await visit(base + "/loans/" + active.pubkey);
  assert(!(await sortBy.isVisible()));
  await expectText("#loan-actions", "Repay 2.1 SOL before");
  await expectText("#loan-actions", "recover your 240 USDC");
  await p.evaluate((key) => window.switchWallet(key), backup);
  await expectText("#loan-actions", "Waiting for repayment");
  assert.equal(await p.locator("#loan-actions button").count(), 0);
  await visible('[role="timer"]');
  await shot("lender-countdown");
  await p.evaluate((key) => window.switchWallet(key), other);
  await expectText("#loan-actions", "on the borrower’s behalf");
  await click("#loan-actions button");
  await compact(
    "Repay for another wallet",
    primary,
    backup,
    "2.1 SOL",
    "240 USDC",
    "Only the borrower gets the collateral",
  );
  await fullDetails("Payment for another wallet");
  await click("#review button[value=cancel]");
  await expectText("#status", "Cancelled.");
  await p.evaluate((key) => window.switchWallet(key), backup);
  await expectText("#loan-actions", "Waiting for repayment");
  await p.setViewportSize(mobile);
  await shot("mobile-lender-countdown");
  await click(tech + " summary");
  const resume = () =>
    p.evaluate(() => {
      Object.defineProperty(document, "hidden", {
        configurable: true,
        value: true,
      });
      document.dispatchEvent(new Event("visibilitychange"));
      Object.defineProperty(document, "hidden", {
        configurable: true,
        value: false,
      });
      document.dispatchEvent(new Event("visibilitychange"));
    });
  const approvals = await p.evaluate(() => window.approvals.length);
  chainNow = now + 604799n;
  await resume();
  await expectText('[role="timer"]', "00:00:01");
  const beforeZero = loanReads;
  // A local second passes, but the mock chain is still before maturity.
  await p.waitForFunction(() => document.querySelector("#loan-check").hidden);
  await p.waitForTimeout(1250);
  assert(loanReads > beforeZero);
  assert.equal(await text("#phase"), "Active");
  assert.equal(await p.locator("#loan-actions button").count(), 0);
  failClock = true;
  chainNow++;
  await expectText("#status", "Checking loan status…");
  await visible("#retry-details");
  assert(await p.locator("#loan-actions").evaluate((e) => e.inert));
  assert.equal(await p.locator("#loan-actions button").count(), 0);
  failClock = false;
  await click("#retry-details");
  await expectText("#phase", "Past due");
  await expectText("#loan-actions", "You can now claim 240 USDC");
  await expectText("#loan-actions button", "Claim collateral");
  assert(await p.isVisible(tech + "[open]"));
  assert(!(await p.isVisible("#retry-details")));
  assert(!(await p.isVisible("#notice")));
  await shot("mobile-lender-due");
  await p.evaluate((key) => window.switchWallet(key), primary);
  await expectText("#loan-actions", "The repayment window has closed");
  assert(await p.isVisible(tech + "[open]"));
  await expectText("#loan-actions button", "Send collateral to lender");
  chainNow++;
  await p.evaluate((key) => window.switchWallet(key), other);
  await expectText("#loan-actions", "neither the borrower nor the lender");
  await expectText("#loan-actions", "Only the lender receives");
  assert.equal(await p.evaluate(() => window.approvals.length), approvals);

  // The next confirmed bank contains a repayment, even though the timer expires.
  const paid = await offer(primary, 79n, 0, 1);
  paid.d[9] = 1;
  paid.d.set(encode(backup), 48);
  paid.lender = backup;
  paid.d.writeBigInt64LE(now, 128);
  paid.d.writeBigInt64LE(now + 604800n, 136);
  loans.push(paid);
  chainNow = now + 604799n;
  await p.evaluate((key) => window.switchWallet(key), primary);
  await expectText("#loan-actions h2", "Borrower");
  await visit(base + "/loans/" + paid.pubkey);
  await expectText("#loan-actions h2", "Borrower");
  await expectText("#loan-actions", "Repay 2.1 SOL before");
  await p.evaluate((key) => window.switchWallet(key), backup);
  await expectText("#loan-actions", "Waiting for repayment");
  slowClock = true;
  const beforePaid = loanReads,
    waitingSince = Date.now();
  while (loanReads === beforePaid && Date.now() - waitingSince < 4000)
    await p.waitForTimeout(50);
  assert(loanReads > beforePaid);
  const ended = Buffer.alloc(144);
  paid.d.copy(ended, 0, 0, 88);
  ended.write("SOLOEND1");
  ended[9] = 4;
  ended.writeBigInt64LE(chainNow, 88);
  ended.set(encode(primary), 96);
  Object.defineProperty(paid, "account", { value: raw(LOAN, ended) });
  chainNow++;
  slowClock = false;
  await expectText("#phase", "Repaid");
  await expectText("#loan-actions", "Repaid in full");
  assert.equal(await p.locator("#loan-actions button").count(), 0);

  // Open offer at the funding cutoff. No signature is requested by the timer.
  const ending = await offer(primary, 80n, 0, 1);
  ending.d.writeBigInt64LE(chainNow + 1n, 112);
  loans.push(ending);
  await p.evaluate((key) => window.switchWallet(key), primary);
  await expectText("#loan-actions h2", "Borrower");
  await visit(base + "/loans/" + ending.pubkey);
  await expectText("#loan-actions", "Cancel offer");
  chainNow++;
  await expectText("#loan-actions button", "Return collateral");
  assert.equal(await p.evaluate(() => window.approvals.length), 0);
  assert.equal(sends, 13);

  // A stale timer or late snapshot cannot overwrite the next route.
  ending.d.writeBigInt64LE(chainNow + 1n, 112);
  await click("#loan-refresh");
  await expectText("#loan-actions", "Cancel offer");
  await click("#market-link");
  await visible(".loan-row");
  await click("#new-loan");
  await p.fill("#principal", "45");
  const readsAtExit = loanReads;
  await resume();
  await p.waitForTimeout(1250);
  assert.equal(await p.inputValue("#principal"), "45");
  assert.equal(loanReads, readsAtExit);
  assert.equal(sends, 13);
  // Navigating away while approval is pending must discard the returned
  // signature. A late wallet response cannot navigate back or send.
  chainNow = now;
  await p.setViewportSize(mobile);
  const fillOffer = async () => {
    await p.waitForFunction(
      (key) => document.querySelector("#account").value === key,
      primary,
    );
    assert.equal(await p.locator("#borrower-wallet, #loan-balance").count(), 0);
    assert(!(await text("#loan-form")).includes(primary));
    await p.fill("#principal", "0.12");
    await p.fill("#collateral", "10");
    await p.fill("#interest", "3");
  };
  await fillOffer();
  await p.evaluate(() => {
    window.pauseApproval = true;
  });
  await click("#review-offer");
  await visible("#review");
  await click("#review button[value=confirm]");
  await p.waitForFunction(() => !!window.releaseApproval);
  await click("#back-loans");
  await visible(".loan-row");
  await p.evaluate(() => {
    window.pauseApproval = false;
    window.releaseApproval();
    delete window.releaseApproval;
  });
  await p.waitForFunction(
    () => !document.querySelector("#wallet-open").disabled,
  );
  assert.equal(sends, 13);
  assert.equal(p.url(), base + "/loans");
  await click("#new-loan");
  await fillOffer();
  await traceRoutes();
  // Storage failure blocks review before wallet approval, without clearing inputs.
  const prompts = await p.evaluate(() => {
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
  assert.equal(await p.evaluate(() => window.approvals.length), prompts);
  assert.equal(await p.inputValue("#principal"), "0.12");
  await p.evaluate(() => window.restoreStorage());
  await click("#dismiss-notice");
  // Lost broadcast response. Check the original signature, never resubmit
  // until the failed outcome has actually been established.
  failSubmission = true;
  await click("#review-offer");
  await click("#review button[value=confirm]");
  await expectText("#status", "Confirmation is uncertain");
  await visible("#check-pending");
  assert.equal(sends, 14);
  await expectRoutes();
  assert.equal(await p.inputValue("#principal"), "0.12");
  assert(!(await p.isVisible("#retry-action")));
  await shot("mobile-pending-review");
  await click("#check-pending");
  await expectText("#status", "Previous transaction failed");
  assert.equal(sends, 14);
  failSubmission = false;
  await click("#review-offer");
  await click("#review button[value=confirm]");
  await expectText("#announcement", "Submitted.");
  await expectRoutes();
  slowClock = true;
  const mobileLoan = loans.at(-1);
  await visible("#loan-sync");
  await expectText("#confirmed-address", mobileLoan.pubkey);
  await expectText("#loan-facts", "0.1236 SOL");
  await expectText("#status", "Loan offer created.");
  slowClock = false;
  await expectRoutes(["replaceState", "/loans/" + mobileLoan.pubkey]);
  assert.equal(await p.inputValue("#account"), primary);
  assert.equal(sends, 15);
  await visible("#transaction");
  await expectText("#loan-actions", "Cancel offer");
  await p.goBack();
  await visible(".loan-row");
  assert.equal(p.url(), base + "/loans");
  await p.goForward();
  await expectText("#loan-actions", "Cancel offer");
  assert.equal(p.url(), base + "/loans/" + mobileLoan.pubkey);
  assert.equal(await p.inputValue("#account"), primary);
  await sameDocument();

  // Exercise the remaining settlement paths through confirmed mock receipts.
  const settle = async (label, phase) => {
    const url = p.url();
    const before = sends;
    await traceRoutes();
    if (!(await p.isVisible(tech + "[open]"))) await click(tech + " summary");
    await p.getByRole("button", { name: label, exact: true }).click();
    await compact(
      phase === "Cancelled"
        ? "Cancel offer"
        : phase === "Expired"
          ? "Close expired offer"
          : "Claim collateral",
      phase === "Defaulted" ? backup : primary,
      phase === "Defaulted" ? "permanently settles" : "returns to the borrower",
    );
    await fullDetails("Collateral goes to");
    await click("#review button[value=confirm]");
    await expectText("#phase", phase);
    await expectText("#maintenance", "All cleanup complete");
    assert.equal(sends, before + 1);
    assert(await p.isVisible(tech + "[open]"));
    assert.equal(p.url(), url);
    await expectRoutes();
  };
  await settle("Cancel offer", "Cancelled");
  chainNow = now + 604803n;
  await visit(base + "/loans/" + ending.pubkey);
  await expectText("#loan-actions", "Return collateral");
  await settle("Return collateral", "Expired");
  await p.setViewportSize(dimensions);
  await visit(base + "/loans/" + active.pubkey);
  await expectText("#loan-actions", "Send collateral to lender");
  await p.evaluate((key) => window.switchWallet(key), backup);
  await expectText("#loan-actions", "Claim collateral");
  await settle("Claim collateral", "Defaulted");
  assert.equal(sends, 18);

  // A saved creation can be checked from elsewhere without a forced redirect.
  const currentPage = p.url();
  const recoveredRecord = {
    signature: "1".repeat(64),
    lastValidBlockHeight: 100,
    summary: "Create loan offer\nLoan: " + mobileLoan.pubkey,
  };
  await p.evaluate(
    ([key, record]) => localStorage.setItem(key, JSON.stringify(record)),
    [PENDING_KEY, recoveredRecord],
  );
  await visit();
  await expectText("#pending-context", "Loan");
  // Phantom exposes the original account again, not the previously switched
  // account. Recovery must not depend on reconnecting a different signer.
  await p.waitForFunction(() => window.connectionRequests.length === 1);
  assert.equal(await p.inputValue("#account"), "");
  await click("#check-pending");
  await expectText("#recovered", "Open loan");
  assert.equal(
    await p.getAttribute("#recovered", "href"),
    "/loans/" + mobileLoan.pubkey,
  );
  assert.equal(p.url(), currentPage);
  assert.equal(await pendingRaw(), null);
  await click("#recovered");
  await visible("#loan-details");
  assert.equal(new URL(p.url()).pathname, "/loans/" + mobileLoan.pubkey);
  await sameDocument();
  assert.equal(sends, 18);
  assert.deepEqual(await p.evaluate(() => window.approvals), []);
  console.log(
    "Explicit document visits and reloads:",
    expectedDocuments,
    "Unplanned document loads:",
    loads - expectedDocuments,
  );
  await sameDocument();
  assert.deepEqual(errors, []);
});
