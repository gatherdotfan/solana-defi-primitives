// @ts-expect-error Shared browser fixture is plain JavaScript.
import { providers } from "../../tests/wallet-fixture.mjs";
import assert from "node:assert/strict";
import { chromium } from "playwright-core";
export async function indexedBrowser(
  base: string,
  borrower: string,
  lender: string,
) {
  const browser = await chromium.launch({
    channel: process.env.CHROME_CHANNEL || "chrome",
  });
  try {
    for (const width of [1280, 375]) {
      const page = await browser.newPage({ viewport: { width, height: 820 } });
      page.setDefaultTimeout(5000);
      let loads = 0,
        rpc = 0;
      const errors: string[] = [];
      page.on("pageerror", (err) => errors.push(err.message));
      page.on("request", (r) => {
        if (r.resourceType() === "document") loads++;
        if (r.url() === base + "/rpc") rpc++;
      });
      await page.addInitScript(providers, [["Solflare", lender]]);
      await page.goto(base + "/loans");
      const rows = page.locator("#loan-list .loan-row");
      await rows.first().waitFor();
      assert.deepEqual(errors, []);
      await page.locator("#wallet-open").click();
      await page
        .locator("#wallet-dialog button")
        .filter({ hasText: "Solflare" })
        .first()
        .click();
      const count = async (n: number) =>
        page
          .locator("#offers-link")
          .filter({ hasText: "(" + n + ")" })
          .waitFor();
      await count(1);
      await page
        .locator("#loans-source")
        .filter({ hasText: "Updates delayed" })
        .waitFor();
      await page.locator("#loans-pager").getByText("Next").click();
      await page.waitForFunction(() =>
        document.getElementById("loans-pager")?.textContent?.includes("Page 2"),
      );
      await page.locator("#loan-sort").selectOption("latest");
      await page.waitForFunction(() =>
        document.getElementById("loans-pager")?.textContent?.includes("Page 1"),
      );
      await page
        .locator("#loans-filters select[name=principal]")
        .selectOption("SOL");
      await page.waitForFunction(() =>
        Array.from(document.querySelectorAll(".loan-row")).every((r) =>
          r.firstElementChild?.textContent?.includes("SOL"),
        ),
      );
      await page.evaluate(() => window.scrollTo(0, 0));
      if (process.env.INDEX_SCREENSHOTS)
        await page.screenshot({
          path: process.env.INDEX_SCREENSHOTS + "/loans-" + width + ".png",
        });
      await page.locator("#loan-alerts summary").press("Enter");
      await page
        .getByText(/Offer for you ·/)
        .first()
        .waitFor();
      await page.locator("#alert-feed button").first().click();
      await page.locator("#offers-link").click();
      await rows.first().waitFor();
      await page.locator("#mine-link").click();
      await rows.first().waitFor();
      assert.equal(
        await page.evaluate(
          () => document.documentElement.scrollWidth > innerWidth,
        ),
        false,
      );
      // Hold the old wallet’s response until after the replacement has rendered.
      let unblock!: () => void, started!: () => void;
      const pause = new Promise<void>((resolve) => (unblock = resolve)),
        request = new Promise<void>((resolve) => (started = resolve));
      await page.route("**/api/index/loans?*", async (route) => {
        if (route.request().url().includes(lender)) {
          started();
          await pause;
        }
        await route.continue();
      });
      await page.locator("#loan-refresh").click();
      await Promise.race([
        request,
        page.waitForTimeout(5000).then(() => {
          throw Error("Expected wallet-scoped request");
        }),
      ]);
      await page.evaluate(
        (value) =>
          (
            window as unknown as { switchWallet: (s: string) => void }
          ).switchWallet(value),
        borrower,
      );
      await count(0);
      unblock();
      await page.waitForLoadState("networkidle");
      await count(0);
      await page.locator("#vault-link").click();
      await page
        .locator("#vault-list .role")
        .first()
        .filter({ hasText: /Primary/ })
        .waitFor();
      assert.equal(
        await page.evaluate(
          () => document.documentElement.scrollWidth > innerWidth,
        ),
        false,
      );
      assert.equal(rpc, 0);
      assert.equal(loads, 1);
      assert.deepEqual(errors, []);
      await page.close();
    }
  } finally {
    await browser.close();
  }
}
export async function outageBrowser(base: string) {
  const browser = await chromium.launch({
    channel: process.env.CHROME_CHANNEL || "chrome",
  });
  try {
    const page = await browser.newPage();
    page.setDefaultTimeout(5000);
    await page.goto(base + "/loans");
    await page
      .locator("#loans-source")
      .filter({ hasText: "Direct devnet lookup" })
      .waitFor();
    await page.locator("#loan-list .loan-row").first().waitFor();
    assert.equal(await page.locator("#loans-filters").isVisible(), false);
  } finally {
    await browser.close();
  }
}
