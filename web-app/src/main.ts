import { evidencePanel } from "./loan-evidence-panel";
import { activity, vaultPages } from "./chain-index";
import { loanSummary, solCosts, type ReviewSummary } from "./review";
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
import { type Instruction, isAddress } from "@solana/kit";
import {
  PROGRAM,
  SYSTEM,
  createInstruction,
  explorer,
  parseSol,
  transferInstruction,
  withdrawInstruction,
} from "./vault";
import {
  DevnetRpc,
  UnsuccessfulTransaction,
  base64Bytes,
  publicAddress,
  safeLamports,
} from "./rpc";
import {
  availableWallets,
  ambiguousWalletNames,
  assertSigner,
  connect,
  devnetConnections,
  registry,
  signWithWallets,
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
import { unusedVaultId } from "./vault-id";
import { withTransactionLock } from "./coordination";
import { parseRoute, type Route } from "./routes";
import {
  available,
  decimal,
  roleOf,
  short,
  sol,
  reviewCosts,
  type Rows,
} from "./display";
import "@fontsource-variable/dm-sans";
import "./style.css";

const el = <T extends HTMLElement = HTMLElement>(id: string) =>
  document.getElementById(id) as T;
const input = (id: string) => el<HTMLInputElement>(id);
const select = (id: string) => el<HTMLSelectElement>(id);
const dialog = (id: string) => el<HTMLDialogElement>(id);
const rpc = new DevnetRpc("/rpc", new DevnetRpc("/witness"));
const showEvidence = evidencePanel(rpc);
type Vault = Awaited<ReturnType<DevnetRpc["vault"]>>;
const walletAccounts = new WalletAccounts();
let connections: Connection[] = [];
let desiredBackup = "";
let loaded: Vault | undefined;
let route: Route = { page: "home" };
let busy = false;
let listVersion = 0,
  loadVersion = 0,
  contextVersion = 0;
let creationReserve: bigint | undefined;
let created: { primary: string; vault: string } | undefined;
let withdrawing = false;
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
  el("reload").textContent = "Refresh";
  for (const id of ["loan-actions", "maintenance", "operation"])
    el(id).inert = false;
}
function invalidate(keepVault = false) {
  loanClock?.stop();
  recheckWhenIdle = false;
  stopUpdating();
  for (const id of ["loan-details", "vault-info"])
    el(id).setAttribute("aria-busy", "false");
  if (!busy) {
    input("loan-refresh").disabled = false;
    input("reload").disabled = false;
  }
  ++contextVersion;
  ++listVersion;
  ++loadVersion;
  if (!keepVault) {
    loaded = undefined;
    el("vault-info").hidden = true;
  }
  input("confirm-recipient").checked = false;
  input("recipient").setCustomValidity("");
  input("confirm-config").checked = false;
  if (dialog("review").open) dialog("review").close("cancel");
}
function navigate(path: string) {
  created = undefined;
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
  const list = route.page === "list";
  // Keep old public lookup bookmarks working without adding a Back entry.
  if (list && location.pathname === "/")
    history.replaceState(null, "", "/vaults" + location.search);
  const loans = isLoanRoute(route);
  const title = {
    home: "Vaults and peer-to-peer loans on Solana",
    list:
      route.page === "list" && route.wallet
        ? "Public vault lookup"
        : "My vaults",
    create: "Create vault",
    details: "Vault details",
    verify: "Verify",
    loans: "Loans",
    myLoans: "My loans",
    loanOffers: "Offers for you",
    loan: "Loan details",
    newLoan: "Create loan",
    missing: "Page not found",
  }[route.page];
  document.title = title + " · DeFi Primitives";
  el("page-heading").hidden = home;
  el("page-title").textContent = title;
  el("home-panel").hidden = !home;
  el("home-link").setAttribute("aria-current", home ? "page" : "false");
  el("vault-link").setAttribute(
    "aria-current",
    home || loans || verify || route.page === "missing" ? "false" : "location",
  );
  el("loans-link").setAttribute("aria-current", loans ? "page" : "false");
  el("loans-panel").hidden = !loans;
  el("verify-link").setAttribute("aria-current", verify ? "page" : "false");
  el("verify-panel").hidden = !verify;
  showEvidence(verify);
  el("new-loan").hidden =
    route.page !== "loans" &&
    route.page !== "myLoans" &&
    route.page !== "loanOffers";
  el("back-loans").hidden = route.page !== "newLoan";
  el("back").hidden = home || list || loans || verify;
  el("new").hidden = !list;
  el("list-panel").hidden = !list;
  el("manage-panel").hidden = route.page !== "details";
  el("create-panel").hidden = route.page !== "create";
  el("missing").hidden = route.page !== "missing";
  el<HTMLDetailsElement>("lookup").open = false;
  el("manage-panel")
    .querySelectorAll("details")
    .forEach((d) => (d.open = false));
  input("list-address").value = "";
  input("list-address").setCustomValidity("");
  if (focus) {
    el(home ? "home-title" : "page-title").focus({ preventScroll: true });
    window.scrollTo(0, 0);
  }
  if (loans) renderLoans(receipt);
  if (route.page === "list") return refreshVaultList();
  if (route.page === "create") {
    updatePrimary();
    void estimate();
  }
  if (route.page === "details") {
    el<HTMLDetailsElement>("access").open =
      window.matchMedia("(min-width: 761px)").matches;
    withdrawing = false;
    void openVault();
  }
}
el<HTMLAnchorElement>("program-link").href = explorer(PROGRAM);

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
    review: async (plan, title, details, bps) => {
      checkContext(version);
      const ok = await transact(
        plan.instructions,
        [active()],
        title,
        details,
        debit(plan),
        version,
        loanSummary(plan, bps),
        plan,
      );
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
  else if (
    route.page === "loanOffers" ||
    route.page === "loans" ||
    route.page === "myLoans"
  )
    renderLoans(undefined, true);
}
let connecting: symbol | undefined;
let addingBackup = false;
function openWallet(backup = false) {
  if (busy) return;
  addingBackup = backup && !!account();
  walletSession.cancel();
  endConnectionRequest();
  el("wallet-error").textContent = "";
  walletsChanged();
  dialog("wallet-dialog").showModal();
}
for (const id of [
  "wallet-open",
  "wallet-add",
  "discover",
  "primary-select",
  "action-connect",
])
  el(id).onclick = () => openWallet(id === "wallet-add");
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
            : addingBackup
              ? "Connect for backup"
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
    : addingBackup
      ? "Connect another wallet, then choose it as your backup. Your primary wallet stays active."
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

function changeAccounts(change: () => void, preserveRoute = false) {
  const previous = walletAccounts.active;
  const backup = connections.find((c) => c.address === desiredBackup);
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
  const backupChanged =
    route.page === "create" &&
    backup !== next.find((c) => c.address === desiredBackup);
  renderAccounts(
    active?.address ?? "",
    preserveRoute,
    switched || backupChanged,
  );
  if (switched && dialog("wallet-dialog").open) walletsChanged();
  if (switched && !preserveRoute) {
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
function renderAccounts(
  selected?: string,
  preserveRoute = false,
  refresh = true,
) {
  const active = selected ?? select("account").value;
  const backup = desiredBackup;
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
  if (!connections.length || selected === "")
    select("account").add(new Option("Select a devnet wallet", ""));
  if (selected === "" || connections.some((c) => c.address === active))
    select("account").value = active;
  select("backup").replaceChildren(
    new Option("No backup", ""),
    ...connections
      .filter((c) => c.address !== account() || backup === c.address)
      .map((c) => new Option(`${c.wallet.name} · ${c.address}`, c.address)),
  );
  if (backup && !connections.some((c) => c.address === backup)) {
    select("backup").add(new Option(`Disconnected backup · ${backup}`, backup));
  }
  select("backup").value = backup;
  el("wallet-reconnect").hidden = !walletAccounts.awaitingPhantom;
  el("account-box").hidden = !connections.length;
  el("disconnect").hidden = !accountSubscriptions.size;
  updateBackup();
  if (!refresh) return;
  const keepVault =
    route.page === "details" && loaded?.address === route.address;
  invalidate(keepVault);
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
  updatePrimary();
  if (route.page === "loan" && !el("loan-details").hidden) {
    el("offers-link").textContent = key
      ? "Offers for you (…)"
      : "Offers for you";
    el("loan-actions").replaceChildren();
    el("maintenance").replaceChildren();
    void refreshDetails("wallet");
  } else renderLoans();
  if (created && created.primary !== key) created = undefined;
  if (route.page === "list") {
    if (route.wallet && key && !preserveRoute) navigate("/vaults");
    else void refreshVaultList();
  }
  if (route.page === "create") void estimate();
  if (keepVault) {
    showAction(withdrawing);
    void refreshDetails("wallet");
  } else if (route.page === "details") void openVault();
}
function updatePrimary() {
  const key = account();
  el("primary-select").textContent = key ? "Change" : "Connect wallet";
  el("primary-address").replaceChildren(
    ...(key ? [addressLine(key, "primary wallet")] : []),
  );
  el("create").textContent = key
    ? "Review creation →"
    : "Connect wallet to review";
  input("create").type = key ? "submit" : "button";
}
function updateBackup() {
  const disconnected =
    desiredBackup && !connections.some((c) => c.address === desiredBackup);
  el("backup-label").textContent = disconnected
    ? "Disconnected"
    : desiredBackup
      ? "Selected"
      : "Optional";
  el("backup-address").replaceChildren(
    ...(desiredBackup ? [addressLine(desiredBackup, "backup wallet")] : []),
  );
  if (desiredBackup) el<HTMLDetailsElement>("backup-panel").open = true;
}
select("backup").onchange = () => {
  desiredBackup = select("backup").value;
  input("recipient").setCustomValidity("");
  updateBackup();
};
function selectedBackup() {
  const backup = connections.find((c) => c.address === desiredBackup);
  if (desiredBackup && desiredBackup === account())
    throw new Error("Choose a backup different from your primary wallet.");
  if (desiredBackup && !backup)
    throw new Error(
      "Reconnect the selected backup, or explicitly choose No backup before creating a vault.",
    );
  return backup;
}
function active() {
  const connection = connections.find(
    (c) => c.address === select("account").value,
  );
  if (!connection)
    throw new Error("Connect and choose an authority wallet first.");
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
    const choose = !addingBackup && ready.length > 1;
    changeAccounts(() =>
      walletAccounts.update(
        wallet,
        ready,
        addingBackup || choose ? undefined : ready[0]?.address,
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
    >("#loans-panel input,#loans-panel button,#loans-panel select,#setup input,#setup select,#setup button,#operation input,#operation button,#wallet-open,#account,#disconnect,#reconnect-phantom,#action-connect,#discover,#reload,#check-pending,.switch button")
    .forEach((b) => (b.disabled = value));
  walletsChanged();
}
// Disabled form controls can still change through browser autofill. Keep
// the original intent from submit through both wallet approvals.
function actionSnapshot() {
  const form =
    route.page === "create"
      ? "setup"
      : route.page === "details"
        ? "operation"
        : route.page === "newLoan"
          ? "loan-form"
          : undefined;
  const fields = form
    ? Array.from(
        el(form).querySelectorAll<HTMLInputElement>("input,select"),
        (field) => [field.id, field.value, field.checked, field.dataset.time],
      )
    : [];
  return JSON.stringify([location.pathname, account(), withdrawing, fields]);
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

select("lookup-kind").onchange = () => {
  el("find").textContent =
    select("lookup-kind").value === "vault" ? "Open vault" : "Find vaults";
};
input("list-address").oninput = () =>
  input("list-address").setCustomValidity("");
el("search").onsubmit = (e) => {
  e.preventDefault();
  const field = input("list-address");
  if (!isAddress(field.value.trim())) {
    field.setCustomValidity("Enter a valid Solana public address.");
    field.reportValidity();
    return;
  }
  navigate(
    select("lookup-kind").value === "vault"
      ? "/vaults/" + field.value.trim()
      : "/vaults?wallet=" + field.value.trim(),
  );
};
for (const id of ["list-refresh", "list-retry"])
  el(id).onclick = () => void refreshVaultList(true);

function vaultRow(
  vault: Vault,
  wallet: string,
  reserve: bigint,
  fresh: boolean,
) {
  const row = node(
    "a",
    "",
    "vault-row" + (fresh ? " fresh" : ""),
  ) as HTMLAnchorElement;
  row.href = "/vaults/" + vault.address;
  row.setAttribute("data-route", "");
  const address = node("span", "", "vault-key");
  const glyph = node("span", "", "glyph");
  glyph.innerHTML =
    '<svg class="icon" viewBox="0 0 24 24" aria-hidden="true"><rect x="3" y="3" width="18" height="17" rx="3"/><circle cx="12" cy="11.5" r="4"/><path d="M12 6v11M6.5 11.5h11M6 20v2M18 20v2"/></svg>';
  address.append(glyph, node("code", short(vault.address)));
  if (fresh) address.append(node("span", "New", "badge pill"));
  const recipient = node("code", short(vault.recipient), "recipient");
  recipient.title = vault.recipient;
  row.append(
    address,
    node("strong", sol(available(vault.balance, reserve)), "quantity"),
    node("span", roleOf(vault, wallet), "role pill"),
    recipient,
    node("span", "›", "next"),
  );
  return row;
}
async function refreshVaultList(keepRows = false) {
  if (route.page !== "list") return;
  const version = ++listVersion;
  const lookup = route.wallet;
  const requested = lookup || account() || created?.primary;
  const fresh =
    !lookup && created?.primary === requested ? created?.vault : undefined;
  el("created").hidden = !created || !!lookup;
  el("welcome").hidden = !!requested || !!fresh;
  el("results").hidden = !requested;
  el("view-context").hidden = !requested;
  const updating =
    keepRows && !!requested && !!el("vault-list").childElementCount;
  if (!updating) el("vault-list").replaceChildren();
  if (!requested) {
    vaultPages.reset();
    return;
  }
  el("view-label").textContent =
    lookup || !account()
      ? "Viewing public address · read only"
      : "Connected wallet";
  el("view-wallet").replaceChildren(addressLine(requested, "wallet address"));
  el("exit-view").hidden = !lookup && !!account();
  el("list-retry").hidden = true;
  input("list-refresh").disabled = true;
  const state = el("list-state");
  state.hidden = updating;
  state.className = "state loading";
  el("list-refresh-label").textContent = updating ? "Updating…" : "Refresh";
  const label = el("list-status");
  label.textContent = "Finding vaults on devnet…";
  try {
    const wallet = publicAddress(requested);
    const indexed = await vaultPages.vaults(
      rpc,
      wallet,
      () => version === listVersion,
      () => void refreshVaultList(true),
      !!fresh,
    );
    if (version !== listVersion) return;
    const [vaults, reserve] =
      indexed ?? (await Promise.all([rpc.myVaults(wallet), rpc.reserve()]));
    if (version !== listVersion) return;
    state.className = "state";
    if (!vaults.length) {
      state.hidden = false;
      el("vault-list").replaceChildren();
      label.textContent = fresh
        ? "Your new vault hasn’t appeared in the list yet. Open it above or refresh shortly."
        : indexed && el("vaults-filters").querySelector("select")?.value
          ? "No vaults match this role. Select All to see other roles."
          : lookup
            ? "No vaults found for this public address."
            : "No vaults yet. Choose Create vault to set your first recipient and deposit SOL.";
      return;
    }
    state.hidden = true;
    const head = node("div", "", "vault-row column-labels");
    for (const text of [
      "Vault",
      "Available",
      lookup || !account() ? "Wallet role" : "Your role",
      "Recipient",
    ])
      head.append(node("span", text));
    if (fresh)
      vaults.sort(
        (a, b) => Number(b.address === fresh) - Number(a.address === fresh),
      );
    el("vault-list").replaceChildren(
      head,
      ...vaults.map((v) => vaultRow(v, wallet, reserve, v.address === fresh)),
    );
  } catch (error) {
    if (version !== listVersion) return;
    state.className = "state";
    state.hidden = false;
    label.textContent =
      (fresh
        ? "Creation confirmed. Only the list refresh failed. "
        : "Could not load vaults. ") + readError(error);
    el("list-retry").hidden = false;
  } finally {
    if (version === listVersion) {
      input("list-refresh").disabled = false;
      el("list-refresh-label").textContent = "Refresh";
    }
  }
}

async function estimate() {
  const version = contextVersion;
  creationReserve = undefined;
  el("estimate-reserve").textContent = "Checking…";
  showEstimate();
  try {
    const reserve = await rpc.reserve();
    if (version !== contextVersion) return;
    creationReserve = reserve;
    el("estimate-reserve").textContent = sol(reserve);
    showEstimate();
  } catch {
    if (version === contextVersion)
      el("estimate-reserve").textContent = "At review";
  }
}
function showEstimate() {
  let amount: bigint | undefined;
  try {
    amount = parseSol(input("initial").value);
  } catch {
    /* Incomplete input */
  }
  el("estimate-deposit").textContent = amount ? sol(amount) : "—";
  el("subtotal").textContent =
    amount && creationReserve !== undefined
      ? sol(amount + creationReserve)
      : "—";
}
input("initial").oninput = showEstimate;
input("recipient").oninput = () => {
  input("confirm-recipient").checked = false;
  input("recipient").setCustomValidity("");
};
function validAmount(field: HTMLInputElement) {
  try {
    parseSol(field.value);
    return true;
  } catch (error) {
    field.setCustomValidity(message(error));
    field.reportValidity();
    return false;
  }
}
for (const id of ["initial", "amount"])
  input(id).addEventListener("input", () => input(id).setCustomValidity(""));
el("create").onclick = () => {
  if (!account()) openWallet();
};
el("setup").onsubmit = (e) => {
  e.preventDefault();
  if (!account()) return openWallet();
  const recipient = input("recipient");
  if (
    !isAddress(recipient.value.trim()) ||
    [account(), desiredBackup, SYSTEM].includes(recipient.value.trim())
  ) {
    recipient.setCustomValidity(
      "Enter a valid Solana wallet address different from both withdrawal wallets.",
    );
    recipient.reportValidity();
    return;
  }
  if (validAmount(input("initial")))
    void action(createVault, () =>
      el<HTMLFormElement>("setup").requestSubmit(),
    );
};

function currentAddress() {
  if (route.page !== "details") throw new Error("Open a vault first.");
  return publicAddress(route.address);
}
async function loadVault(inPlace = false) {
  const version = ++loadVersion;
  const requested = currentAddress();
  if (!inPlace) {
    loaded = undefined;
    el("vault-info").hidden = true;
    el("detail-state").hidden = false;
    el("detail-state").className = "surface state loading";
    el("detail-status").textContent = "Loading vault…";
    el("load").hidden = true;
    input("confirm-config").checked = false;
  }
  try {
    const [vault, reserve] = await Promise.all([
      rpc.vault(requested),
      rpc.reserve(),
    ]);
    if (version !== loadVersion) return false;
    loaded = vault;
    void activity("vault-history", requested, () => version === loadVersion);
    el("metric-spendable").textContent = decimal(
      available(vault.balance, reserve),
    );
    el("reserve-note").textContent =
      sol(reserve) + " stays locked as the rent reserve.";
    el("destination").replaceChildren(
      addressLine(vault.recipient, "recipient"),
    );
    rows("vault-details", [
      ["Primary wallet", vault.primary],
      ["Backup wallet", vault.backup ?? "None"],
    ]);
    rows("technical", [
      ["Vault address", vault.address],
      ["Total balance", sol(vault.balance)],
      ["Vault ID", vault.id.toString()],
      ["Bump", String(vault.bump)],
      ["Program address", PROGRAM],
    ]);
    if (!inPlace) showAction(withdrawing);
    el("detail-state").hidden = true;
    el("vault-info").hidden = false;
    return true;
  } catch (error) {
    if (version !== loadVersion) return false;
    if (inPlace) throw error;
    el("detail-state").className = "surface state";
    el("detail-status").textContent =
      "Could not load this vault. " + readError(error);
    el("load").hidden = false;
    throw error;
  }
}
async function openVault() {
  try {
    await loadVault();
  } catch {
    /* The detail state offers a retry. */
  }
}
el("load").onclick = openVault;
el("reload").onclick = () => {
  if (!busy) void refreshDetails("manual");
};
function showAction(withdraw: boolean) {
  if (!loaded) return;
  withdrawing = withdraw;
  const key = account();
  const role = roleOf(loaded, key);
  const canWithdraw = role === "Primary" || role === "Backup";
  const blocked = withdraw && !canWithdraw;
  el("deposit-choice").setAttribute("aria-pressed", String(!withdraw));
  el("withdraw-choice").setAttribute("aria-pressed", String(withdraw));
  el("role").setAttribute("data-tone", canWithdraw ? "active" : "closed");
  el("role").textContent = !key
    ? "Viewing without a wallet"
    : role === "Other"
      ? "Deposit only"
      : role + " wallet";
  el("permissions").textContent = !key
    ? "Connect to deposit SOL. Only the primary or backup wallet can withdraw."
    : canWithdraw
      ? "You can deposit SOL and authorize withdrawals to the fixed recipient."
      : (role === "Recipient" ? "You receive withdrawals. " : "") +
        "You can deposit. Only the primary or backup wallet can withdraw.";
  el("operation").hidden = !key || blocked;
  el("action-connect").hidden = !!key && !blocked;
  el("action-connect").textContent = key ? "Change wallet" : "Connect wallet";
  el("fixed").hidden = !withdraw;
  el("fixed-address").replaceChildren(
    addressLine(loaded.recipient, "withdrawal destination"),
  );
  el("amount-label").textContent = withdraw
    ? "Withdrawal amount"
    : "Deposit amount";
  input("amount").value = "";
  input("amount").setCustomValidity("");
  el("full").hidden = !withdraw;
  el("config").hidden = withdraw;
  input("confirm-config").checked = false;
  input("confirm-config").required = !withdraw;
  el("review-action").textContent = withdraw
    ? "Review withdrawal"
    : "Review deposit";
}
el("deposit-choice").onclick = () => {
  if (withdrawing) showAction(false);
};
el("withdraw-choice").onclick = () => {
  if (!withdrawing) showAction(true);
};
el("operation").onsubmit = (e) => {
  e.preventDefault();
  if (validAmount(input("amount")))
    void action(operate, () =>
      el<HTMLFormElement>("operation").requestSubmit(),
    );
};
el("full").onclick = () =>
  void action(async () => {
    const version = contextVersion;
    const [vault, reserve] = await Promise.all([
      rpc.vault(currentAddress()),
      rpc.reserve(),
    ]);
    if (version === contextVersion) {
      input("amount").value = decimal(available(vault.balance, reserve));
      input("amount").setCustomValidity("");
    }
  });

async function review(summary: ReviewSummary, costs: Rows, details: Rows) {
  const modal = dialog("review");
  el("review-title").textContent = summary.title;
  rows("review-summary", summary.facts);
  el("review-note").textContent = summary.note;
  el("risk-info").hidden = !summary.collateralRisk;
  rows("review-costs", costs);

  // Group identical addresses only in the disclosure.
  const display: Rows = [];
  for (const [label, value] of details) {
    const same = isAddress(value) && display.find((row) => row[1] === value);
    if (same) same[0] += " · " + label;
    else display.push([label, value]);
  }
  rows("review-text", display);
  el<HTMLDetailsElement>("review-details").open = false;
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
  return accepted;
}

function checkContext(version: number) {
  if (version !== contextVersion)
    throw new Error(
      "The page or wallet changed. Nothing was sent. Review again.",
    );
}
async function transact(
  instructions: Instruction[],
  signers: Connection[],
  title: string,
  details: Rows,
  transfer: bigint,
  version: number,
  summary: ReviewSummary,
  loanPlan?: Plan,
  depositVault?: Vault,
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
    const { prepared, simulated } = loanPlan
      ? await simulateLoan(rpc, loanPlan, transactionVersion(signers))
      : await (async () => {
          const prepared = await rpc.prepare(
            signers[0].address,
            instructions,
            transactionVersion(signers),
            PROGRAM,
          );
          return {
            prepared,
            simulated: await rpc.simulate(prepared.transaction, false),
          };
        })();
    checkContext(version);
    if (simulated.err !== null)
      throw new Error(
        "Simulation failed. Nothing was sent. Check the amount, recipient and SOL for rent and fees, then review again.",
      );
    if (loanPlan && simulated.fee == null) {
      simulated.fee = (
        await rpc.call<{ value: number | null }>("getFeeForMessage", [
          btoa(String.fromCharCode(...prepared.transaction.messageBytes)),
          { commitment: "confirmed" },
        ])
      ).value;
      if (simulated.fee == null)
        throw Error("Network fee unavailable. Refresh and review again.");
      checkContext(version);
    }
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
        account() !== signers[0].address ||
        reviewed.length !== bytes.length ||
        reviewed.some((b, i) => b !== bytes[i])
      )
        throw new Error(
          "Transaction or action changed. Nothing was sent. Review again.",
        );
      for (const signer of signers) {
        if (
          !connections.includes(signer) ||
          !availableWallets().includes(signer.wallet)
        )
          throw new Error("Wallet changed. Nothing was sent. Review again.");
        assertSigner(signer);
      }
    };
    await waitForWallet();
    assertReview();
    const allRows: Rows = [
      ...details,
      ["Fee payer", signers[0].address],
      ...reviewCosts(transfer, simulated.fee).map(
        ([label, value]): [string, string] => [
          loanPlan && label === "Estimated wallet total"
            ? "Estimated SOL debit"
            : label,
          value,
        ],
      ),
    ];
    if (
      !(await review(
        summary,
        solCosts(transfer, summary.rent, simulated.fee),
        allRows,
      ))
    ) {
      if (version === contextVersion)
        status("Cancelled. Nothing was signed or sent.");
      return false;
    }
    await waitForWallet();
    assertReview();
    status(
      "Awaiting wallet approval in " + signers[0].wallet.name + "…",
      "approval",
    );
    const signed = await signWithWallets(
      prepared.transaction,
      signers,
      async () => {
        await waitForWallet();
        assertReview();
        if (depositVault) await rpc.verifyVault(depositVault);
        if (loanPlan) await revalidatePlan(rpc, loanPlan, signers[0].address);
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
          // Persist only the routing hints needed for recovery. Existing
          // records with a full review summary remain readable.
          savePending(storage, {
            signature,
            lastValidBlockHeight: prepared.lastValidBlockHeight,
            lifetime: prepared.lifetime,
            summary: [
              title,
              ...details
                .filter(
                  ([label]) =>
                    label === "Loan" ||
                    label === "Vault" ||
                    (title === "Review creation" && label === "Primary"),
                )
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
async function createVault() {
  const version = contextVersion;
  const primary = active(),
    recipient = publicAddress(input("recipient").value);
  if (!input("confirm-recipient").checked)
    throw new Error("Confirm the full recipient address before creation.");
  const backup = selectedBackup();
  const deposit = parseSol(input("initial").value);
  status("Preparing a new vault…");
  const { id, vault } = await unusedVaultId(recipient, (key) =>
    rpc.account(key),
  );
  const create = createInstruction(
    vault,
    recipient,
    primary.address,
    id,
    backup?.address,
  );
  const [existing, recipientAccount] = await rpc.accounts([vault, recipient]);
  if (
    existing &&
    (existing.owner !== SYSTEM ||
      base64Bytes(existing.data[0]).length ||
      existing.executable)
  )
    throw new Error(
      "This vault address became occupied. Retry to generate a new vault.",
    );
  if (
    recipientAccount &&
    (recipientAccount.owner !== SYSTEM ||
      recipientAccount.executable ||
      base64Bytes(recipientAccount.data[0]).length)
  )
    throw new Error(
      "Use a regular Solana wallet as the recipient. This address belongs to a program or stores account data.",
    );
  const reserve = await rpc.reserve();
  const prefunded = safeLamports(existing?.lamports ?? 0);
  const topUp = reserve > prefunded ? reserve - prefunded : 0n;
  const amount = deposit + topUp;
  const details: Rows = [
    ["Fixed recipient", recipient],
    ["Primary", primary.address],
    ["Backup", backup?.address ?? "None"],
    ["Vault", vault],
    ["Initial deposit", sol(deposit)],
    ["Locked rent reserve", sol(reserve)],
  ];
  if (prefunded)
    details.push(
      ["Already funded", sol(prefunded)],
      ["Reserve added", sol(topUp)],
    );
  details.push(["Transfer before fees", sol(amount)]);
  if (
    await transact(
      [transferInstruction(primary.address, vault, amount), create],
      [primary, ...(backup ? [backup] : [])],
      "Review creation",
      details,
      amount,
      version,
      {
        title: "Create vault",
        facts: [
          ["Deposit now", sol(deposit)],
          ["Fixed recipient", recipient],
          ["Backup wallet", backup?.address ?? "None"],
        ],
        rent: topUp,
        note:
          "Withdrawals can only go to this recipient. The address cannot be changed." +
          (backup
            ? " Approve with the primary wallet, then the backup. Either wallet can authorize withdrawals."
            : ""),
      },
    )
  ) {
    void showCreatedVault(primary.address, vault);
  }
}
async function showCreatedVault(primary: string, vault: string) {
  input("initial").value = "";
  input("recipient").value = "";
  desiredBackup = "";
  select("backup").value = "";
  updateBackup();
  el<HTMLDetailsElement>("backup-panel").open = false;
  created = { primary, vault };
  el("creation-confirmation").textContent = "Vault created successfully";
  el("created-hint").textContent =
    short(vault) +
    " is confirmed on devnet. You can open it even while the list updates.";
  el<HTMLAnchorElement>("open-created").href = "/vaults/" + vault;
  // A refresh is independent of confirmation, including after reload or a wallet switch.
  const link = el<HTMLAnchorElement>("transaction");
  const tx = el<HTMLAnchorElement>("created-tx");
  tx.href = link.href;
  tx.hidden = link.hidden;
  link.hidden = true;
  history.replaceState(null, "", "/vaults");
  const refresh = renderPage();
  if (account() && account() !== primary) {
    el("created").hidden = false;
    el("created-hint").textContent =
      short(vault) +
      " was created by " +
      short(primary) +
      ". The list shows your current wallet.";
  }
  status("", "success");
  await refresh;
}
async function operate() {
  const version = contextVersion;
  if (!loaded || loaded.address !== currentAddress())
    throw new Error("Load the selected vault first.");
  const previous = loaded;
  const signer = active(),
    amount = parseSol(input("amount").value);
  const withdraw = withdrawing;
  if (!withdraw && !input("confirm-config").checked)
    throw new Error(
      "Confirm the stored recipient and withdrawal wallets first.",
    );
  status("Checking the latest vault balance…");
  const vault = await rpc.vault(previous.address);
  checkContext(version);
  if (
    vault.recipient !== previous.recipient ||
    vault.primary !== previous.primary ||
    vault.backup !== previous.backup
  )
    throw new Error("Vault settings changed. Refresh and check them again.");
  const details: Rows = [
    ["Amount", sol(amount)],
    ["Vault", vault.address],
    ["Fixed recipient", vault.recipient],
  ];
  let instruction: Instruction;
  if (withdraw) {
    if (signer.address !== vault.primary && signer.address !== vault.backup)
      throw new Error("Choose the primary or backup wallet.");
    const reserve = await rpc.reserve();
    if (amount > vault.balance - reserve)
      throw new Error(
        "Amount exceeds the available balance. The rent reserve must remain.",
      );
    const recipient = await rpc.account(vault.recipient);
    const minimum = await rpc.reserve(
      recipient ? base64Bytes(recipient.data[0]).length : 0,
    );
    const balance = safeLamports(recipient?.lamports ?? 0);
    if (balance + amount < minimum)
      throw new Error(
        "The recipient needs at least " +
          sol(minimum - balance) +
          " to meet its current rent minimum.",
      );
    instruction = withdrawInstruction(
      vault.address,
      vault.recipient,
      signer.address,
      amount,
    );
    details.push(["Withdrawal wallet", signer.address]);
  } else {
    instruction = transferInstruction(signer.address, vault.address, amount);
    details.push(
      ["Primary", vault.primary],
      ["Backup", vault.backup ?? "None"],
    );
  }
  if (
    await transact(
      [instruction],
      [signer],
      withdraw ? "Review withdrawal" : "Review deposit",
      details,
      withdraw ? 0n : amount,
      version,
      {
        title: withdraw ? "Withdraw from vault" : "Deposit to vault",
        facts: [
          [withdraw ? "From vault" : "Deposit now", sol(amount)],
          ["Vault", vault.address],
          ["Fixed recipient", vault.recipient],
        ],
        rent: 0n,
        note: withdraw
          ? "The vault sends SOL directly to the fixed recipient. Your wallet pays only the network fee."
          : "Only the fixed recipient can receive withdrawals from this vault.",
      },
      undefined,
      withdraw ? undefined : vault,
    )
  ) {
    if (version === contextVersion) {
      input("amount").value = "";
      input("confirm-config").checked = false;
      await refreshDetails("confirmed");
    }
  }
}
// Reads only. Never run a transaction again to repair a failed refresh.
type RefreshReason = "manual" | "confirmed" | "clock" | "wallet";
async function refreshDetails(
  reason: RefreshReason,
  attempt = 0,
  confirmation = "Transaction confirmed on devnet.",
) {
  if (route.page !== "loan" && route.page !== "details") return false;
  const loan = route.page === "loan";
  const version = contextVersion;
  const previousPhase = el("phase").textContent;
  const screen = loan ? loanScreen() : undefined;
  const view = detailVersion;
  const current = () => version === contextVersion && view === detailVersion;
  const retry = el("retry-details");
  const refresh = input(loan ? "loan-refresh" : "reload");
  const retrying = !retry.hidden;
  if (retrying && retry.dataset.confirmation) {
    confirmation = retry.dataset.confirmation;
    reason = "confirmed";
  }
  const confirmed = reason === "confirmed";
  const checking = loan && (reason === "clock" || reason === "wallet");
  stopUpdating();
  if (!confirmed && (!checking || retrying || !el("retry-action").hidden))
    resetStatus();
  if (checking) {
    el("loan-check").hidden = false;
    el("loan-check").textContent = "Checking loan status…";
  }
  refresh.disabled = true;
  refresh.textContent = "Updating…";
  if (loan && !el("loan-sync").hidden)
    el("sync-message").textContent =
      "Checking the latest status and available actions…";
  const panel = el(loan ? "loan-details" : "vault-info");
  panel.setAttribute("aria-busy", "true");
  for (const id of loan ? ["loan-actions", "maintenance"] : ["operation"])
    el(id).inert = true;
  if (confirmed) status("Transaction confirmed; updating details…", "success");
  try {
    if (screen) {
      el("loan-refresh").onclick = screen.refresh;
      await refreshLoanDetail(screen, route.address, confirmed);
    } else if (!(await loadVault(true))) return false;
    if (!current()) return false;
    stopUpdating();
    if (confirmed) {
      status(confirmation, "success");
    } else if (loan && previousPhase !== el("phase").textContent) {
      el("announcement").textContent =
        "Loan status updated. " + el("phase").textContent + ".";
    }
    if (confirmed || (loan && previousPhase !== el("phase").textContent)) {
      const targets = loan ? ["phase", "maintenance"] : ["metric-spendable"];
      if (!window.matchMedia("(prefers-reduced-motion: reduce)").matches)
        for (const id of targets)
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
    status(
      checking && !confirmed
        ? "Checking loan status… " + readError(error)
        : confirmed
          ? "Transaction confirmed; updating details. Do not repeat the transaction. " +
            readError(error)
          : "Could not update details. " + readError(error),
      confirmed ? "success" : "error",
    );
    if (loan && !el("loan-sync").hidden)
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
function recoveryTarget(summary: string) {
  const match = /^(Loan|Vault): (.+)$/m.exec(summary);
  if (!match || !isAddress(match[2])) return;
  return {
    kind: match[1],
    key: match[2],
    path: (match[1] === "Loan" ? "/loans/" : "/vaults/") + match[2],
  };
}
function showPending() {
  try {
    const pending = readPending(recoveryStorage());
    el("check-pending").hidden = el("pending").hidden = !pending;
    if (pending && busy) el("pending").hidden = true;
    if (pending) {
      const target = recoveryTarget(pending.summary);
      const context = target
        ? target.kind + " " + short(target.key)
        : "Devnet transaction";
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
        const target = recoveryTarget(pending.summary);
        if (!target) return;
        const link = el<HTMLAnchorElement>("recovered");
        link.href = target.path;
        link.textContent = target.kind === "Loan" ? "Open loan" : "Open vault";
        link.hidden = location.pathname === target.path;
        if (target.kind === "Loan") {
          const title = pending.summary.split("\n", 1)[0];
          if (route.page === "newLoan" && title === "Create loan offer")
            link.hidden = true;
          await showConfirmedLoan(target.key, title);
          return;
        }
        const primary = /^Primary: (.+)$/m.exec(pending.summary)?.[1];
        const vault = target.key;
        if (
          /^(CREATE VAULT|Review creation)\n/.test(pending.summary) &&
          route.page === "create" &&
          primary &&
          isAddress(primary)
        )
          await showCreatedVault(primary, vault);
        else if (route.page === "details" && vault === route.address)
          await refreshDetails("confirmed");
        else if (route.page === "list") void refreshVaultList();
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
