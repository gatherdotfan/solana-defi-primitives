import { evidencePanel } from "./loan-evidence-panel";
import { loanSummary, solCosts } from "./review";
import { LoanClock } from "./loan-clock";
import {
  showLoans,
  refreshLoanDetail,
  loanConfirmation,
  isLoanRoute,
  debit,
  type CreationReceipt,
  type Plan,
  type Screen,
} from "./loan-screen";
import { revalidatePlan, simulateLoan } from "./loan-data";
import {
  WalletAccounts,
  WalletSession,
  WALLET_SESSION_KEY,
} from "./wallet-session";
import { isAddress } from "@solana/kit";
import { explorer } from "./solana";
import { atLeastFee, DevnetRpc, UnsuccessfulTransaction } from "./rpc";
import {
  availableWallets,
  ambiguousWalletNames,
  assertSigner,
  connect,
  devnetConnections,
  registry,
  signWithWallet,
  transactionVersion,
  walletChoices,
  watchAccounts,
  observePhantom,
  type Connection,
} from "./wallet";
import {
  PENDING_KEY,
  readPending,
  savePending,
  clearPending,
  storageError,
  checkWritable,
} from "./pending";
import { mustAgree, TERMS_KEY, TERMS_VERSION } from "./terms";
import { withTransactionLock } from "./coordination";
import { parseRoute, type Route } from "./routes";
import { short, reviewCosts, type Rows } from "./display";
import "@fontsource-variable/dm-sans";
import "./style.css";

const el = <T extends HTMLElement = HTMLElement>(id: string) =>
  document.getElementById(id) as T;
const input = (id: string) => el<HTMLInputElement>(id);
const select = (id: string) => el<HTMLSelectElement>(id);
const dialog = (id: string) => el<HTMLDialogElement>(id);
const rpc = new DevnetRpc("/rpc", new DevnetRpc("/witness"));
const showEvidence = evidencePanel(rpc);
const walletAccounts = new WalletAccounts();
let connections: Connection[] = [];
let route: Route = { page: "home" };
let busy = false;
let contextVersion = 0;
const message = (error: unknown) =>
  error instanceof Error && error.name === "Error"
    ? error.message
    : "Could not verify the request. Check the details and try again.";
function readError(error: unknown) {
  const reason = message(error);
  if (/HTTP 429|rate limit/i.test(reason))
    return "Devnet is busy. Wait a minute and try again.";
  if (/Failed to fetch|HTTP 5|timed out|TimeoutError/i.test(reason))
    return "Devnet is unavailable. Check your connection and try again.";
  return reason;
}
const account = () => select("account").value;

function bindHelp(button: HTMLButtonElement) {
  const panel = button.popoverTargetElement;
  panel?.addEventListener("toggle", () => {
    button.setAttribute(
      "aria-expanded",
      String(panel.matches(":popover-open")),
    );
  });
}
document
  .querySelectorAll<HTMLButtonElement>("button[popovertarget]")
  .forEach(bindHelp);

function node(tag: string, text: string, className = "") {
  const item = document.createElement(tag);
  item.textContent = text;
  item.className = className;
  return item;
}
function addressLine(key: string, label: string) {
  const box = node("div", "", "address");
  const code = node("code", key);
  const copy = node("button", "", "icon-button") as HTMLButtonElement;
  copy.type = "button";
  copy.title = "Copy " + label;
  copy.setAttribute("aria-label", copy.title);
  copy.innerHTML =
    '<svg class="icon" aria-hidden="true"><use href="#copy"/></svg>';
  const feedback = node("span", "", "copy-feedback");
  feedback.setAttribute("role", "status");
  copy.onclick = async () => {
    try {
      await navigator.clipboard.writeText(key);
      feedback.textContent = "Copied";
    } catch {
      feedback.textContent = "Select and copy manually";
      const range = document.createRange();
      range.selectNodeContents(code);
      window.getSelection()?.removeAllRanges();
      window.getSelection()?.addRange(range);
    }
    setTimeout(() => (feedback.textContent = ""), 2500);
  };
  box.append(code, copy, feedback);
  return box;
}
function rows(id: string, values: Rows) {
  el(id).replaceChildren(
    ...values.flatMap(([label, value]) => {
      const term = node("dt", label),
        data = node("dd", value);
      if (id === "review-costs" && label === "Account rent")
        term.append(el("rent-info"));
      if (isAddress(value)) data.replaceChildren(addressLine(value, label));
      else if (id === "review-text" && value.length > 40)
        term.className = "review-note";
      return [term, data];
    }),
  );
}
const phases = {
  approval: ["Wallet", "open"],
  submitting: ["Submitting", "open"],
  submitted: ["Submitted", "warning"],
  success: ["Confirmed", "success"],
  error: ["Attention", "danger"],
} as const;
function status(text: string, tone: keyof typeof phases | "" = "") {
  el("notice").className = "notice " + tone;
  const badge = el("notice-pill");
  badge.hidden = !text || !tone;
  if (tone) {
    badge.setAttribute("data-tone", phases[tone][1]);
    badge.textContent = phases[tone][0];
  }
  el("dismiss-notice").hidden =
    !text || (tone !== "error" && tone !== "success" && busy);
  el("status").textContent = text;
  el("announcement").textContent =
    tone === "submitted" ? "Submitted. " + text : text;
  el("notice").hidden =
    !text && el("check-pending").hidden && el("transaction").hidden;
}
el("dismiss-notice").onclick = () => {
  if (!el("check-pending").hidden) {
    status("");
    el("check-pending").focus({ preventScroll: true });
    return;
  }
  el("notice").hidden = true;
};
function resetStatus() {
  el("retry-action").hidden = true;
  el("retry-action").onclick = null;
  el("transaction").hidden = true;
  el("recovered").hidden = true;
  status("");
  showPending();
}
let detailVersion = 0;
let loanClock: LoanClock | undefined;
let recheckWhenIdle = false;

function recheckLoans() {
  if (document.hidden || !isLoanRoute(route) || route.page === "newLoan")
    return;
  if (busy) {
    recheckWhenIdle = true;
    return;
  }
  if (route.page === "loan") void refreshDetails("clock");
  else renderLoans(undefined, true);
}

document.addEventListener("visibilitychange", () => {
  if (document.hidden) loanClock?.stop();
  else if (!resumeWallets()) recheckLoans();
});
window.addEventListener("focus", resumeWallets);
window.addEventListener("online", recheckLoans);
window.addEventListener("pageshow", (event) => {
  if (event.persisted && !resumeWallets()) recheckLoans();
});
window.addEventListener("pagehide", () => {
  window.clearTimeout(walletCheck);
  loanClock?.stop();
});

let retryTimer: number | undefined;
function stopUpdating() {
  if (retryTimer !== undefined) window.clearTimeout(retryTimer);
  retryTimer = undefined;
  el("loan-check").hidden = true;
  el("retry-details").hidden = true;
  el("retry-details").onclick = null;
  for (const id of ["loan-actions", "maintenance"]) el(id).inert = false;
}
function invalidate() {
  loanClock?.stop();
  recheckWhenIdle = false;
  stopUpdating();
  el("loan-details").setAttribute("aria-busy", "false");
  if (!busy) input("loan-refresh").disabled = false;
  ++contextVersion;
  if (dialog("review").open) dialog("review").close("cancel");
}
function navigate(path: string) {
  if (path !== location.pathname + location.search)
    history.pushState(null, "", path);
  renderPage();
}
document.addEventListener("click", (event) => {
  if (
    event.defaultPrevented ||
    event.button !== 0 ||
    event.metaKey ||
    event.ctrlKey ||
    event.altKey ||
    event.shiftKey
  )
    return;
  const link = (event.target as Element).closest<HTMLAnchorElement>(
    "a[data-route]",
  );
  if (!link) return;
  event.preventDefault();
  const path = link.pathname + link.search;
  if (path !== location.pathname + location.search) navigate(path);
});
window.addEventListener("popstate", () => renderPage());
function renderPage(focus = true, receipt?: CreationReceipt) {
  invalidate();
  route = parseRoute(new URL(location.href));
  if (dialog("wallet-dialog").open) dialog("wallet-dialog").close();
  if (!receipt) resetStatus();
  const verify = route.page === "verify";
  const home = route.page === "home";
  const loans = isLoanRoute(route);
  const title = {
    home: "Peer-to-peer loans on Solana",
    verify: "Verify",
    terms: "Terms of Service",
    loans: "Loans",
    myLoans: "My loans",
    loan: "Loan details",
    newLoan: "Make an offer",
    missing: "Page not found",
  }[route.page];
  document.title = home
    ? "DeFi Primitives · " + title
    : title + " · DeFi Primitives";
  el("page-heading").hidden = home;
  el("page-title").textContent = title;
  el("home-panel").hidden = !home;
  el("home-link").setAttribute("aria-current", home ? "page" : "false");
  el("loans-link").setAttribute("aria-current", loans ? "page" : "false");
  el("loans-panel").hidden = !loans;
  el("verify-link").setAttribute("aria-current", verify ? "page" : "false");
  el("verify-panel").hidden = !verify;
  el("terms-panel").hidden = route.page !== "terms";
  el("terms-link").setAttribute(
    "aria-current",
    route.page === "terms" ? "page" : "false",
  );
  showEvidence(verify);
  el("new-loan").hidden = route.page !== "loans" && route.page !== "myLoans";
  el("back-loans").hidden =
    route.page !== "newLoan" && route.page !== "missing";
  el("missing").hidden = route.page !== "missing";
  if (focus) {
    el(home ? "home-title" : "page-title").focus({ preventScroll: true });
    window.scrollTo(0, 0);
  }
  if (loans) renderLoans(receipt);
}

function renderLoans(receipt?: CreationReceipt, keepList = false) {
  if (isLoanRoute(route))
    void showLoans(route, loanScreen(), receipt, keepList);
}
function loanScreen(): Screen {
  const version = contextVersion,
    view = ++detailVersion;
  const fresh = () => version === contextVersion && view === detailVersion;
  loanClock?.stop();
  recheckWhenIdle = false;
  loanClock = new LoanClock(() => {
    if (fresh()) recheckLoans();
  });
  return {
    clock: loanClock,
    rpc,
    wallet: account(),
    fresh,
    connect: () => openWallet(),
    rows,
    addressLine,
    refresh: () => {
      if (version !== contextVersion || busy) return;
      if (route.page === "loan") void refreshDetails("manual");
      else renderLoans(undefined, true);
    },
    run: (work) => {
      const retry = () => {
        if (!fresh()) return;
        if (route.page === "newLoan")
          el<HTMLFormElement>("loan-form").requestSubmit();
        else void action(work, retry);
      };
      if (fresh()) void action(work, retry);
    },
    review: async (plan, title, details) => {
      checkContext(version);
      const ok = await transact(plan, active(), title, details, version);
      if (!ok || !fresh()) return;
      await showConfirmedLoan(plan.state.address, title, {
        terms: plan.state.terms,
      });
    },
  };
}
async function showConfirmedLoan(
  key: string,
  title: string,
  receipt: CreationReceipt = {},
) {
  if (title === "Create loan offer" && route.page === "newLoan") {
    history.replaceState(null, "", "/loans/" + key);
    renderPage(true, receipt);
  }
  if (route.page === "loan" && route.address === key)
    await refreshDetails("confirmed", 0, loanConfirmation(title));
  else if (route.page === "loans" || route.page === "myLoans")
    renderLoans(undefined, true);
}
let connecting: symbol | undefined;
function openWallet() {
  if (busy) return;
  walletSession.cancel();
  endConnectionRequest();
  el("wallet-error").textContent = "";
  walletsChanged();
  dialog("wallet-dialog").showModal();
}
el("wallet-open").onclick = openWallet;
function endConnectionRequest() {
  if (!connecting) return;
  connecting = undefined;
  walletsChanged();
}
dialog("wallet-dialog").onclose = () => {
  if (!dialog("wallet-dialog").open) endConnectionRequest();
};
el("wallet-close").onclick = () => dialog("wallet-dialog").close();
function disconnectWallets() {
  walletGeneration++;
  pendingTrust = undefined;
  walletSession.cancel();
  endConnectionRequest();
  for (const wallet of [...accountSubscriptions.keys()])
    unsubscribeWallet(wallet);
  connections = [];
  renderAccounts("");
}
el("disconnect").onclick = () => {
  walletSession.remember();
  disconnectWallets();
  dialog("wallet-dialog").close();
};
select("account").onchange = () => {
  const selected = connections.find((c) => c.address === account());
  if (!selected) return;
  changeAccounts(() => walletAccounts.select(selected));
  dialog("wallet-dialog").close();
};
const otherWallets = () =>
  availableWallets().filter(
    (w) =>
      !walletChoices.some(
        (choice) => choice.name.toLowerCase() === w.name.toLowerCase(),
      ),
  );
function walletsChanged() {
  const waiting = busy || !!connecting;
  select("account").disabled = waiting;
  input("disconnect").disabled = waiting;
  const wallets = availableWallets();
  const others = otherWallets();
  const ambiguous = ambiguousWalletNames();
  const previous = select("wallet").selectedOptions[0]?.textContent;
  el("wallet-options").replaceChildren(
    ...walletChoices.map((choice) => {
      const installed = wallets.find(
        (wallet) => wallet.name.toLowerCase() === choice.name.toLowerCase(),
      );
      const conflict = ambiguous.has(choice.name.toLowerCase());
      const container = document.createElement("div");
      const button = document.createElement("button");
      button.className = `wallet-choice wallet-${choice.name.toLowerCase()}`;
      const icon = document.createElement("img");
      icon.src = installed?.icon ?? `/wallets/${choice.name.toLowerCase()}.svg`;
      icon.alt = "";
      icon.width = 36;
      icon.height = 36;
      const name = document.createElement("strong");
      name.textContent = choice.name;
      const state = document.createElement("span");
      const active = installed && installed === walletAccounts.active?.wallet;
      state.textContent = conflict
        ? "Conflicting providers"
        : !installed
          ? "Not detected"
          : active
            ? "Active"
            : account()
              ? "Switch wallet"
              : "Connect wallet";
      button.append(icon, name, state);
      button.disabled = !installed || waiting;
      button.onclick = () => {
        if (installed) void connectWallet(installed);
      };
      container.append(button);
      if (!installed && !conflict) {
        const link = document.createElement("a");
        link.href = choice.website;
        link.target = "_blank";
        link.rel = "noopener noreferrer";
        link.textContent = `Get ${choice.name} ↗`;
        container.append(link);
      }
      return container;
    }),
  );
  el("wallet-help").textContent = connecting
    ? "Waiting for wallet approval. Close this window to cancel the connection."
    : wallets.length
      ? account()
        ? ""
        : "Choose a provider to connect."
      : "No compatible wallet was detected. Use a browser with your wallet extension installed, or install a wallet and reload. Embedded browsers may not support wallet extensions.";
  select("wallet").replaceChildren(
    ...others.map((w, index) => new Option(w.name, String(index))),
  );
  el("other").hidden = !others.length;
  if (!others.length)
    select("wallet").add(new Option("Install a Wallet Standard wallet", ""));
  const selected = others.findIndex((w) => w.name === previous);
  if (selected >= 0) select("wallet").value = String(selected);
  select("wallet").disabled = waiting || !wallets.length;
  el<HTMLButtonElement>("connect").disabled = waiting || !wallets.length;
}
walletsChanged();
registry.on("register", () => {
  walletsChanged();
  void restoreWallet();
});
registry.on("unregister", (...removed) => {
  changeAccounts(() => removed.forEach(unsubscribeWallet));
  walletsChanged();
});
type Subscription = {
  phantom: ReturnType<typeof observePhantom>;
  blocked?: boolean;
  read(event: string, accounts?: Connection[]): Connection[];
  stop(): void;
};
const accountSubscriptions = new Map<Connection["wallet"], Subscription>();
const walletSession = new WalletSession(() => localStorage);
function unsubscribeWallet(wallet: Connection["wallet"]) {
  const subscription = accountSubscriptions.get(wallet);
  accountSubscriptions.delete(wallet);
  walletAccounts.remove(wallet);
  subscription?.stop();
  if (!accountSubscriptions.size) window.clearTimeout(walletCheck);
}

function changeAccounts(change: () => void, restored = false) {
  const previous = walletAccounts.active;
  change();
  const next = walletAccounts.choices();
  const active = walletAccounts.active;
  const switched = previous !== active;
  if (switched) {
    walletGeneration++;
    pendingTrust = undefined;
  }
  if (
    !switched &&
    next.length === connections.length &&
    next.every((c, i) => c === connections[i])
  )
    return false;
  connections = next;
  renderAccounts(active?.address ?? "", switched);
  if (switched && dialog("wallet-dialog").open) walletsChanged();
  if (switched && !restored) {
    walletSession.remember(active);
    el("announcement").textContent = active
      ? "Active wallet changed to " + short(active.address)
      : "Wallet disconnected.";
  }
  return switched;
}

async function restoreWallet() {
  await walletSession.restore((connection) => {
    const { wallet, address } = connection;
    const accounts = subscribeWallet(wallet).read("restore");
    if (!accounts.some((c) => c.address === address)) {
      unsubscribeWallet(wallet);
      el("wallet-reconnect").hidden = false;
      return;
    }
    changeAccounts(
      () => walletAccounts.update(wallet, accounts, address),
      true,
    );
  });
}
function renderAccounts(active: string, refresh = true) {
  select("account").replaceChildren(
    ...connections.map(
      (c) =>
        new Option(
          c.address === active
            ? c.wallet.name
            : `${c.wallet.name} · ${short(c.address)}`,
          c.address,
        ),
    ),
  );
  if (!active) select("account").add(new Option("Select a devnet wallet", ""));
  select("account").value = active;
  el("wallet-reconnect").hidden = !walletAccounts.awaitingPhantom;
  el("account-box").hidden = !connections.length;
  el("disconnect").hidden = !accountSubscriptions.size;
  if (!refresh) return;
  invalidate();
  resetStatus();
  const key = account();
  el("wallet-open").textContent = key ? short(key) : "Connect wallet";
  el("wallet-open").setAttribute(
    "aria-label",
    key ? short(key) + ". Manage connected wallet " + key : "Connect wallet",
  );
  el("wallet-title").textContent = key ? "Manage wallets" : "Connect wallet";
  el("wallet-open").title = key
    ? walletAccounts.active?.wallet.name + " · " + key
    : "Connect wallet";
  el("active-address").replaceChildren(
    ...(key ? [addressLine(key, "active wallet")] : []),
  );
  if (route.page === "loan" && !el("loan-details").hidden) {
    el("loan-actions").replaceChildren();
    el("maintenance").replaceChildren();
    void refreshDetails("wallet");
  } else renderLoans();
}
function active() {
  const connection = connections.find(
    (c) => c.address === select("account").value,
  );
  if (!connection) throw new Error("Connect and choose a wallet first.");
  return connection;
}
async function connectWallet(wallet: Connection["wallet"]) {
  const modal = dialog("wallet-dialog");
  if (busy || connecting || !modal.open) return;
  const request = Symbol();
  const reconnect =
    walletAccounts.awaitingPhantom && wallet.name.toLowerCase() === "phantom";
  const version = contextVersion;
  connecting = request;
  const current = () =>
    modal.open && request === connecting && version === contextVersion;
  el("wallet-error").textContent = "";
  walletsChanged();
  el("wallet-close").focus({ preventScroll: true });
  try {
    const added = await connect(wallet);
    if (!current()) {
      // An authorized native event can finish the same reconnect before
      // connect() resolves. Never apply the stale result a second time.
      const currentAccount = walletAccounts.active;
      if (
        reconnect &&
        request === connecting &&
        modal.open &&
        currentAccount?.wallet === wallet &&
        added.some((c) => c.address === currentAccount.address)
      )
        modal.close();
      return;
    }
    if (!availableWallets().includes(wallet))
      throw new Error("Wallet is no longer available.");
    if (
      !added.length ||
      added.some((c) => !wallet.accounts.some((a) => a.address === c.address))
    )
      throw new Error(
        "This wallet did not expose a devnet signing account. Enable devnet in the wallet.",
      );
    const source = subscribeWallet(wallet);
    const ready = source.read("connect result", added);
    if (ready.length) source.blocked = false;
    const choose = ready.length > 1;
    changeAccounts(() =>
      walletAccounts.update(
        wallet,
        ready,
        choose ? undefined : ready[0]?.address,
      ),
    );
    if (!ready.length) {
      el("wallet-error").textContent =
        "Check this site’s connection to the selected account in Phantom, then reconnect.";
      return;
    }
    if (choose) {
      endConnectionRequest();
      el("wallet-help").textContent =
        "Choose the account to use from Active wallet.";
      select("account").focus();
      return;
    }
    modal.close();
  } catch (error) {
    if (current()) el("wallet-error").textContent = message(error);
  } finally {
    if (request === connecting) endConnectionRequest();
  }
}
function subscribeWallet(wallet: Connection["wallet"]) {
  const existing = accountSubscriptions.get(wallet);
  if (existing) return existing;
  let subscribed = true;
  const update = (event: string, accounts?: Connection[]) => {
    if (!subscribed) return;
    changeAccounts(() => walletAccounts.update(wallet, read(event, accounts)));
    if (phantom) scheduleWalletCheck();
  };
  const phantom = observePhantom(wallet, update);
  const read = (
    event: string,
    accounts = devnetConnections(wallet, wallet.accounts),
  ) => {
    if (accountSubscriptions.get(wallet)?.blocked && event !== "connect result")
      return [];
    const selected = phantom?.current();
    if (phantom && !availableWallets().includes(wallet)) return [];
    if (selected === undefined) return accounts;
    // Both the registered provider and its live devnet authorization
    // must agree. The event payload alone is never a signing account.
    if (!selected || !accounts.some((c) => c.address === selected)) return [];
    return devnetConnections(wallet, wallet.accounts).filter(
      (c) => c.address === selected,
    );
  };
  const stop = watchAccounts(wallet, (updated) =>
    update("standard:change", updated),
  );
  const subscription: Subscription = {
    phantom,
    read,
    stop() {
      subscribed = false;
      phantom?.stop();
      stop();
    },
  };
  accountSubscriptions.set(wallet, subscription);
  return subscription;
}

// The extension popup can return focus before either wallet API updates.
// Re-read live subscriptions only, without invoking any connect method.
let walletCheck: number | undefined;
function scheduleWalletCheck() {
  window.clearTimeout(walletCheck);
  if (document.hidden || !accountSubscriptions.size) return;
  walletCheck = window.setTimeout(() => {
    syncWallets("settled");
  }, 600);
}
// Only a focus/visibility transition can start this check. Provider events
// and the delayed passive read must never call connect recursively.
let walletGeneration = 0;
let pendingTrust: Promise<void> | undefined;
function refreshTrustedPhantom() {
  const active = walletAccounts.active;
  if (!active || document.hidden || connecting || pendingTrust) return;
  const { wallet } = active;
  const subscription = accountSubscriptions.get(wallet);
  if (!subscription?.phantom?.paired()) return;
  const source = subscription;
  const phantom = subscription.phantom;

  const generation = walletGeneration;
  const current = () =>
    generation === walletGeneration &&
    walletAccounts.active === active &&
    accountSubscriptions.get(wallet) === source;
  const block = () => {
    if (!current()) return;
    source.blocked = true;
    changeAccounts(() => walletAccounts.update(wallet, []));
  };
  async function run() {
    // Coalesce the focus, pageshow and visibility signals from one return.
    await new Promise((resolve) => window.setTimeout(resolve, 120));
    if (!current() || document.hidden) return;
    if (!availableWallets().includes(wallet)) return block();
    let timeout: number | undefined;
    try {
      const result = await Promise.race([
        phantom.trustedCheck(),
        new Promise<string>((resolve) => {
          timeout = window.setTimeout(() => resolve("Timed out"), 4000);
        }),
      ]);
      // A newer account event may already have updated the UI. Never
      // choose an account from the response or restore a previous signer.
      if (!current()) return;
      const authorized = source.read("resume result");
      if (
        !isAddress(result) ||
        result !== phantom.raw() ||
        authorized.length !== 1 ||
        authorized[0].address !== result
      )
        return block();
      changeAccounts(() => walletAccounts.update(wallet, authorized));
    } catch {
      block();
    } finally {
      window.clearTimeout(timeout);
    }
  }
  const check = run().finally(() => {
    if (pendingTrust === check) pendingTrust = undefined;
  });
  pendingTrust = check;
}
async function waitForWallet() {
  while (pendingTrust) await pendingTrust;
}
function resumeWallets() {
  scheduleWalletCheck();
  const changed = syncWallets("focus");
  refreshTrustedPhantom();
  return changed;
}
function syncWallets(reason: string) {
  if (document.hidden && reason !== "review") return false;
  return changeAccounts(() => {
    for (const [wallet, subscription] of accountSubscriptions)
      walletAccounts.update(wallet, subscription.read(reason));
  });
}
el("reconnect-phantom").onclick = () => {
  if (busy) return;
  openWallet();
  const phantom = availableWallets().find(
    (w) => w.name.toLowerCase() === "phantom",
  );
  if (phantom) void connectWallet(phantom);
};
el("connect").onclick = () => {
  const wallet = otherWallets()[Number(select("wallet").value)];
  if (wallet) void connectWallet(wallet);
};

function setBusy(value: boolean) {
  busy = value;
  document
    .querySelectorAll<
      HTMLButtonElement | HTMLInputElement | HTMLSelectElement
    >("#loans-panel input,#loans-panel button,#loans-panel select,#wallet-open,#account,#disconnect,#reconnect-phantom,#check-pending")
    .forEach((b) => (b.disabled = value));
  walletsChanged();
}
// Disabled form controls can still change through browser autofill. Keep
// the original intent from submit through the wallet approval.
function actionSnapshot() {
  const fields =
    route.page === "newLoan"
      ? Array.from(
          el("loan-form").querySelectorAll<HTMLInputElement>("input,select"),
          (field) => [field.id, field.value, field.checked, field.dataset.time],
        )
      : [];
  return JSON.stringify([location.pathname, account(), fields]);
}
let submittedAction: string | undefined;
async function action(work: () => Promise<void>, retry?: () => void) {
  if (busy) return;
  const version = contextVersion;
  submittedAction = actionSnapshot();
  setBusy(true);
  resetStatus();
  try {
    await work();
  } catch (error) {
    if (version !== contextVersion) return;
    const detail = message(error);
    status(
      !el("check-pending").hidden &&
        /Check its status|Submission could not be confirmed/.test(detail)
        ? "Confirmation is uncertain. Check its status before trying again."
        : detail,
      "error",
    );
    if (retry && el("check-pending").hidden) {
      const button = el("retry-action");
      const changed =
        route.page === "loan" &&
        /changed|no longer available/i.test(message(error));
      button.textContent = changed ? "Refresh details" : "Review again";
      button.hidden = false;
      button.onclick = () => {
        if (busy || version !== contextVersion) return;
        if (changed) void refreshDetails("manual");
        else retry();
      };
    }
  } finally {
    submittedAction = undefined;
    setBusy(false);
    showPending();
    if (recheckWhenIdle) {
      recheckWhenIdle = false;
      recheckLoans();
    }
    if (el("status").textContent && el("retry-details").hidden)
      el("dismiss-notice").hidden = false;
  }
}

// Enter in a form presses its first button, which is Cancel here.
input("terms-agree").onkeydown = (event) => {
  if (event.key === "Enter") event.preventDefault();
};
async function review(plan: Plan, fee: number, details: Rows) {
  const summary = loanSummary(plan);
  const modal = dialog("review");
  el("review-title").textContent = summary.title;
  rows("review-summary", summary.facts);
  el("review-note").textContent = summary.note;
  el("risk-info").hidden = !summary.collateralRisk;
  rows("review-costs", solCosts(debit(plan), summary.rent, fee));

  // Group identical addresses only in the disclosure.
  const display: Rows = [];
  for (const [label, value] of details) {
    const same = isAddress(value) && display.find((row) => row[1] === value);
    if (same) same[0] += " · " + label;
    else display.push([label, value]);
  }
  rows("review-text", display);
  el<HTMLDetailsElement>("review-details").open = false;
  const storage = recoveryStorage();
  const ask = mustAgree(storage.getItem(TERMS_KEY), plan.op);
  // The browser refuses "Continue in wallet" while a required box is empty.
  const box = input("terms-agree");
  box.checked = false;
  box.required = ask;
  el("terms-box").hidden = !ask;
  modal.returnValue = "cancel";
  status("");
  modal.showModal();
  el("review-body").scrollTop = 0;
  // Copy feedback and expanded help may change during review. The title,
  // amounts, addresses, warnings and costs must remain as rendered.
  const snapshot = () =>
    JSON.stringify(
      Array.from(
        modal.querySelectorAll(
          "#review-title, #review-meta, #review-note, dt, dd",
        ),
        (cell) => (cell.querySelector("code") ?? cell).textContent,
      ),
    );
  const rendered = snapshot();
  const accepted = await new Promise<boolean>((resolve) =>
    modal.addEventListener(
      "close",
      () => resolve(modal.returnValue === "confirm"),
      { once: true },
    ),
  );
  if (accepted && rendered !== snapshot())
    throw new Error("Review details changed. Nothing was sent. Review again.");
  if (accepted && ask) {
    if (!box.checked)
      throw new Error("Agree to the terms first. Nothing was sent.");
    storage.setItem(TERMS_KEY, TERMS_VERSION);
  }
  return accepted;
}

function checkContext(version: number) {
  if (version !== contextVersion)
    throw new Error(
      "The page or wallet changed. Nothing was sent. Review again.",
    );
}
async function transact(
  plan: Plan,
  signer: Connection,
  title: string,
  details: Rows,
  version: number,
) {
  return withTransactionLock(navigator.locks, async () => {
    const storage = recoveryStorage();
    if (readPending(storage))
      throw new Error(
        "A previous transaction is unresolved. Use Check pending transaction before submitting another.",
      );
    checkContext(version);
    checkWritable(storage);
    status("Checking devnet and simulating transaction…");
    const { prepared, simulated } = await simulateLoan(
      rpc,
      plan,
      transactionVersion(signer),
    );
    checkContext(version);
    const reported =
      simulated.fee ??
      (
        await rpc.call<{ value: number | null }>("getFeeForMessage", [
          btoa(String.fromCharCode(...prepared.transaction.messageBytes)),
          { commitment: "confirmed" },
        ])
      ).value;
    if (reported == null)
      throw Error("Network fee unavailable. Refresh and review again.");
    const fee = atLeastFee(prepared.transaction, reported);
    checkContext(version);
    // Bind this review to one simulated message. Never rebuild a different
    // transaction after approval, even to replace an expired blockhash.
    const reviewed = new Uint8Array(prepared.transaction.messageBytes);
    const assertReview = (bytes = prepared.transaction.messageBytes) => {
      if (pendingTrust)
        throw new Error(
          "Checking the active wallet. Nothing was sent. Review again.",
        );
      syncWallets("review");
      checkContext(version);
      if (
        submittedAction !== actionSnapshot() ||
        account() !== signer.address ||
        reviewed.length !== bytes.length ||
        reviewed.some((b, i) => b !== bytes[i])
      )
        throw new Error(
          "Transaction or action changed. Nothing was sent. Review again.",
        );
      if (
        !connections.includes(signer) ||
        !availableWallets().includes(signer.wallet)
      )
        throw new Error("Wallet changed. Nothing was sent. Review again.");
      assertSigner(signer);
    };
    await waitForWallet();
    assertReview();
    const allRows: Rows = [
      ...details,
      ["Fee payer", signer.address],
      ...reviewCosts(debit(plan), fee),
    ];
    if (!(await review(plan, fee, allRows))) {
      if (version === contextVersion)
        status("Cancelled. Nothing was signed or sent.");
      return false;
    }
    await waitForWallet();
    assertReview();
    status(
      "Awaiting wallet approval in " + signer.wallet.name + "…",
      "approval",
    );
    const signed = await signWithWallet(
      prepared.transaction,
      signer,
      async () => {
        await waitForWallet();
        assertReview();
        await revalidatePlan(rpc, plan, signer.address);
        const height = await rpc.call<number>("getBlockHeight", [
          { commitment: "confirmed" },
        ]);
        if (
          !Number.isSafeInteger(height) ||
          height < 0 ||
          height > prepared.lastValidBlockHeight
        )
          throw new Error(
            "The transaction review expired. Nothing was sent. Review a new transaction.",
          );
        await rpc.verifyLifetime(prepared);
        await waitForWallet();
        assertReview();
      },
    );
    await waitForWallet();
    assertReview(signed.messageBytes);
    await rpc.verifyLifetime({ ...prepared, transaction: signed });
    await waitForWallet();
    assertReview(signed.messageBytes);
    status("Sending the signed transaction to devnet…", "submitting");
    const signature = await rpc
      .send(
        signed,
        prepared.lastValidBlockHeight,
        (signature) => {
          assertReview(signed.messageBytes);
          // Persist only the routing hints needed for recovery.
          savePending(storage, {
            signature,
            lastValidBlockHeight: prepared.lastValidBlockHeight,
            lifetime: prepared.lifetime,
            summary: [
              title,
              ...details
                .filter(([label]) => label === "Loan")
                .map(([label, value]) => label + ": " + value),
            ].join("\n"),
          });
          showPending();
        },
        () => {
          if (version === contextVersion)
            status("Waiting for devnet confirmation…", "submitted");
        },
        prepared.lifetime,
        () => assertReview(signed.messageBytes),
      )
      .catch((error) => {
        if (error instanceof UnsuccessfulTransaction) {
          clearPending(storage, error.signature);
          showPending();
        }
        throw error;
      });
    if (version !== contextVersion) {
      clearPending(storage, signature);
      showPending();
      el("transaction").hidden = true;
      if (!el("status").textContent) el("notice").hidden = true;
      return false;
    }
    confirmed(signature);
    return true;
  });
}
function confirmed(signature: string) {
  const link = el<HTMLAnchorElement>("transaction");
  link.href = explorer(signature, "tx");
  link.hidden = false;
  status("Transaction confirmed on devnet.", "success");
  try {
    clearPending(recoveryStorage(), signature);
    showPending();
  } catch {
    status(
      "Transaction confirmed. Do not repeat it. Check the saved transaction again when storage is available.",
      "success",
    );
  }
}
// Reads only. Never run a transaction again to repair a failed refresh.
type RefreshReason = "manual" | "confirmed" | "clock" | "wallet";
async function refreshDetails(
  reason: RefreshReason,
  attempt = 0,
  confirmation = "Transaction confirmed on devnet.",
) {
  if (route.page !== "loan") return false;
  const { address } = route;
  const version = contextVersion;
  const previousPhase = el("phase").textContent;
  const screen = loanScreen();
  const view = detailVersion;
  const current = () => version === contextVersion && view === detailVersion;
  const retry = el("retry-details");
  const refresh = input("loan-refresh");
  const retrying = !retry.hidden;
  if (retrying && retry.dataset.confirmation) {
    confirmation = retry.dataset.confirmation;
    reason = "confirmed";
  }
  const confirmed = reason === "confirmed";
  const checking = reason === "clock" || reason === "wallet";
  stopUpdating();
  if (!confirmed && (!checking || retrying || !el("retry-action").hidden))
    resetStatus();
  if (checking) {
    el("loan-check").hidden = false;
    el("loan-check").textContent = "Checking loan status…";
  }
  refresh.disabled = true;
  refresh.textContent = "Updating…";
  if (!el("loan-sync").hidden)
    el("sync-message").textContent =
      "Checking the latest status and available actions…";
  const panel = el("loan-details");
  panel.setAttribute("aria-busy", "true");
  for (const id of ["loan-actions", "maintenance"]) el(id).inert = true;
  if (confirmed) status("Transaction confirmed; updating details…", "success");
  try {
    el("loan-refresh").onclick = screen.refresh;
    await refreshLoanDetail(screen, address);
    if (!current()) return false;
    stopUpdating();
    const changed = previousPhase !== el("phase").textContent;
    if (confirmed) {
      status(confirmation, "success");
    } else if (changed) {
      el("announcement").textContent =
        "Loan status updated. " + el("phase").textContent + ".";
    }
    if (confirmed || changed) {
      if (!window.matchMedia("(prefers-reduced-motion: reduce)").matches)
        for (const id of ["phase", "maintenance"])
          el(id).animate?.(
            [
              { transform: "translateY(4px)", backgroundColor: "#e4f7f0" },
              { transform: "translateY(0)" },
            ],
            { duration: 380, easing: "cubic-bezier(.16,1,.3,1)" },
          );
    }
    return true;
  } catch (error) {
    if (!current()) return false;
    el("loan-progress").hidden = true;
    status(
      checking && !confirmed
        ? "Checking loan status… " + readError(error)
        : confirmed
          ? "Transaction confirmed; updating details. Do not repeat the transaction. " +
            readError(error)
          : "Could not update details. " + readError(error),
      confirmed ? "success" : "error",
    );
    if (!el("loan-sync").hidden)
      el("sync-message").textContent =
        "Live details are unavailable. Retry the update without signing again.";
    el("dismiss-notice").hidden = true;
    retry.hidden = false;
    retry.dataset.confirmation = confirmed ? confirmation : "";
    retry.onclick = () => {
      if (current() && !busy) void refreshDetails(reason);
    };
    if (confirmed && attempt < 2)
      retryTimer = window.setTimeout(
        () => {
          if (current()) void refreshDetails("confirmed", attempt + 1);
        },
        1500 * (attempt + 1),
      );
    return false;
  } finally {
    if (current()) {
      refresh.disabled = false;
      refresh.textContent = "Refresh";
      panel.setAttribute("aria-busy", "false");
    }
  }
}
function recoveryStorage() {
  try {
    return localStorage;
  } catch {
    throw storageError();
  }
}
function pendingLoan(summary: string) {
  const key = /^Loan: (.+)$/m.exec(summary)?.[1];
  return key && isAddress(key) ? key : undefined;
}
function showPending() {
  try {
    const pending = readPending(recoveryStorage());
    el("check-pending").hidden = el("pending").hidden = !pending;
    if (pending && busy) el("pending").hidden = true;
    if (pending) {
      const key = pendingLoan(pending.summary);
      const context = key ? "Loan " + short(key) : "Devnet transaction";
      el("pending-context").textContent = context;
      // Use a single status pill while a signature is still unresolved.
      if (!busy && !el("notice").className.includes("success"))
        el("notice-pill").hidden = true;
      if (!busy && !el("status").textContent)
        el("announcement").textContent =
          "Pending " +
          context +
          ". Check pending transaction before submitting again.";
      const link = el<HTMLAnchorElement>("transaction");
      link.href = explorer(pending.signature, "tx");
      link.hidden = false;
      el("notice").hidden = false;
    }
  } catch (error) {
    el("check-pending").hidden = el("pending").hidden = true;
    if (!el("notice").className.includes("success"))
      status(message(error), "error");
  }
}
el("check-pending").onclick = () =>
  void action(() =>
    withTransactionLock(navigator.locks, async () => {
      const pending = readPending(recoveryStorage());
      if (!pending) return;
      status("Checking the saved transaction…");
      const version = contextVersion;
      let outcome;
      try {
        outcome = await rpc.transactionStatus(
          pending.signature,
          pending.lastValidBlockHeight,
          pending.lifetime,
        );
      } catch {
        if (version === contextVersion)
          status(
            "Could not verify this transaction on devnet. Do not repeat it. Check again shortly.",
            "error",
          );
        return;
      }
      if (version !== contextVersion) return;
      if (outcome === "pending") {
        status(
          "Transaction still unresolved. Do not repeat it. Check again shortly.",
        );
        return;
      }
      if (outcome === "confirmed") {
        confirmed(pending.signature);
        const key = pendingLoan(pending.summary);
        if (!key) return;
        const link = el<HTMLAnchorElement>("recovered");
        const path = "/loans/" + key;
        link.href = path;
        link.textContent = "Open loan";
        const title = pending.summary.split("\n", 1)[0];
        link.hidden =
          location.pathname === path ||
          (route.page === "newLoan" && title === "Create loan offer");
        await showConfirmedLoan(key, title);
      } else {
        clearPending(recoveryStorage(), pending.signature);
        status(
          "Previous transaction " +
            outcome +
            ". You may review a new transaction.",
          "error",
        );
      }
    }),
  );
window.addEventListener("storage", (event) => {
  if (
    (event.key === WALLET_SESSION_KEY && event.newValue === null) ||
    event.key === null
  ) {
    disconnectWallets();
  }
  if (!busy && (event.key === PENDING_KEY || event.key === null)) resetStatus();
});
renderPage(false);
void restoreWallet();
