import { type Instruction } from "@solana/kit";
import {
  PROGRAM,
  SYSTEM,
  createInstruction,
  explorer,
  formatSol,
  parseSol,
  transferInstruction,
  withdrawInstruction,
} from "./vault";
import { DevnetRpc, base64Bytes, publicAddress, safeLamports } from "./rpc";
import {
  availableWallets,
  ambiguousWalletNames,
  connect,
  registry,
  signWithWallets,
  transactionVersion,
  walletChoices,
  watchAccounts,
  type Connection,
} from "./wallet";
import { readPending, savePending, clearPending } from "./pending";
import { unusedVaultId } from "./vault-id";
import { withTransactionLock } from "./coordination";
import "@fontsource-variable/dm-sans";
import "@fontsource-variable/manrope";
import "./style.css";

document.querySelector<HTMLDivElement>("#app")!.innerHTML = `
<header class="app-header">
  <a class="brand" href="/" aria-label="DeFi Primitives home"><span class="mark">dp</span><span>DeFi<span class="brand-light"> Primitives</span></span></a>
  <nav class="header-nav" aria-label="Main navigation"><a class="active" href="#workspace">Vault</a><a href="#how-it-works">How it works</a></nav>
  <div class="header-actions"><span class="network"><i></i> Devnet</span><button id="wallet-open" class="primary connect-top">Connect wallet</button></div>
</header>
<main>
  <section class="page-heading"><div><p class="eyebrow">SOLANA / VAULT</p><h1>Control access.<br>Keep custody.</h1><p class="lead">Use one wallet to authorize withdrawals. Keep the receiving wallet separate. Every withdrawal goes to the destination you choose at creation.</p></div><a class="faucet-link" href="https://faucet.solana.com/" target="_blank" rel="noopener noreferrer">Get devnet SOL <span>↗</span></a></section>
  <div class="network-notice"><span class="notice-dot"></span><span><b>Devnet preview</b> · Use test SOL only. Program upgrades are enabled.</span></div>
  <section class="custody-flow" id="custody-flow" aria-label="How custody works"><div><span>01 / AUTHORIZE</span><strong>Your withdrawal wallet</strong><p>Approves the amount. An optional backup can do the same.</p></div><div><span>02 / HOLD</span><strong>Your SOL vault</strong><p>Holds the funds with one recipient set at creation.</p></div><div><span>03 / RECEIVE</span><strong>Your recipient wallet</strong><p>Receives every withdrawal. It never needs to sign creation.</p></div></section>
  <section class="metrics" id="vault-metrics" aria-label="Vault balances" hidden>
    <div class="metric"><span class="metric-label">Vault balance <span class="sol-symbol">◎</span></span><strong id="metric-balance">—</strong><span>SOL in the loaded vault</span></div>
    <div class="metric"><span class="metric-label">Available to withdraw <span class="metric-arrow">↗</span></span><strong id="metric-spendable">—</strong><span>Sent only to your recipient</span></div>
    <div class="metric"><span class="metric-label">Rent reserve <span class="metric-arrow">◇</span></span><strong id="metric-reserve">—</strong><span>Remains in the vault</span></div>
  </section>
  <div class="dashboard-grid">
    <section class="workspace" id="workspace" aria-label="Vault workspace">
      <nav class="tabs" aria-label="Vault actions"><button id="new-tab" aria-selected="true">Create vault</button><button id="manage-tab" aria-selected="false">Manage vault</button></nav>
      <section id="create-panel" class="panel-body">
        <div class="section-title"><div><h2>Create a SOL vault</h2><p>Set the destination once. Keep your withdrawal keys separate.</p></div><span class="asset-badge">◎ SOL</span></div>
        <label>Recipient address<input id="recipient" placeholder="Enter the permanent recipient address" autocomplete="off" spellcheck="false"/></label>
        <p class="hint">Your cold wallet or other eligible recipient. It does not sign creation.</p>
        <label>Initial deposit <span class="input-unit">SOL</span><input id="initial" value="0.001" inputmode="decimal"/></label>
        <p class="hint">Rent reserve is added to your deposit.</p>
        <details class="backup-panel"><summary><span>Backup authority</span><span class="optional-tag">Optional</span></summary><p class="hint">A second wallet can withdraw to the same recipient if you lose access to your primary. Both wallets approve creation.</p><button id="wallet-add" class="secondary">Connect another wallet</button><label>Backup account<select id="backup"><option value="">No backup</option></select></label></details>
        <label class="check"><input type="checkbox" id="confirm-recipient"/><span>I checked the full recipient address on a trusted device. <b>This destination cannot be changed by the vault.</b></span></label>
        <button id="create" class="primary action-wide">Review & create vault <span>↗</span></button>
      </section>
      <section id="manage-panel" class="panel-body" hidden>
        <div class="section-title"><div><h2>Manage your vault</h2><p>Load a vault to deposit or withdraw SOL.</p></div><span class="asset-badge">◎ SOL</span></div>
        <label>Vault address<input id="vault-address" placeholder="Enter a vault address" autocomplete="off" spellcheck="false"/></label><button id="load" class="secondary load-button">Load vault <span>↗</span></button>
        <div id="vault-info" hidden><dl id="vault-details"></dl><details><summary>Technical details</summary><dl><dt>Vault ID</dt><dd id="stored-vault-id"></dd></dl></details>
          <label class="check"><input id="confirm-config" type="checkbox"/><span>I verified the stored recipient and authority settings before depositing.</span></label>
          <div class="columns"><label>Deposit amount <span class="input-unit">SOL</span><input id="deposit-amount" value="0.001" inputmode="decimal"/></label><label>Withdraw amount <span class="input-unit">SOL</span><input id="withdraw-amount" value="0.001" inputmode="decimal"/></label></div>
          <div class="columns"><button id="deposit" class="secondary">Review deposit</button><button id="withdraw" class="primary">Review withdrawal</button></div>
          <button id="full" class="text-button">Use maximum available balance</button>
        </div>
      </section>
      <div class="transaction-status"><div id="status" role="status" aria-live="polite">Connect your wallet to get started.</div><button id="check-pending" class="secondary" hidden>Check pending transaction</button><a id="transaction" hidden target="_blank" rel="noopener noreferrer">View transaction ↗</a></div>
    </section>
    <aside class="sidebar">
      <section class="info-card"><p class="eyebrow">THE VAULT RULE</p><h2>Withdrawal access.<br>Without destination control.</h2><p>Your withdrawal key can release SOL to the stored recipient. It cannot choose a different destination.</p><div class="rule"><span>Asset</span><b>Native SOL</b></div><div class="rule"><span>Recipient</span><b>Fixed at creation</b></div><div class="rule"><span>Backup wallet</span><b>Optional</b></div><div class="rule"><span>Close or rotate</span><b>Not supported</b></div></section>
      <section class="info-card how-card" id="how-it-works"><h3>Start with a small test</h3><ol><li><span>1</span><div><b>Create & deposit</b><p>Confirm the recipient. Start with a small amount of test SOL.</p></div></li><li><span>2</span><div><b>Make a withdrawal</b><p>Check that SOL reaches the exact recipient.</p></div></li><li><span>3</span><div><b>Verify you can spend</b><p>Use the recipient’s own wallet to verify access before adding more.</p></div></li></ol><p class="hint">The recipient’s first credit may need to meet its current rent minimum. The app checks this before withdrawal.</p></section>
    </aside>
  </div>
</main>
<footer><span>DeFi Primitives <span class="footer-dot">·</span> Tools for on-chain finance</span><a id="program-link" target="_blank" rel="noopener noreferrer">View program on Explorer ↗</a></footer>
<dialog id="wallet-dialog"><div class="modal-heading"><div><p class="eyebrow">YOUR WALLET, YOUR KEYS</p><h2>Connect a wallet</h2></div><button id="wallet-close" class="icon-button" aria-label="Close wallet selector">×</button></div><p class="hint">Choose your primary wallet. Connect another account if you want a backup.</p><div id="wallet-options" class="wallet-options" aria-label="Choose your wallet"></div><p id="wallet-help" class="hint"></p><details class="other-wallets"><summary>Other detected wallets</summary><div class="wallet-row"><select id="wallet" aria-label="Available wallet"></select><button id="connect" class="secondary">Connect</button></div></details><label>Active account · pays transaction fees<select id="account"><option value="">Connect a devnet wallet</option></select></label><p class="wallet-privacy">Your keys stay in your wallet. We never ask for your seed phrase.</p></dialog>
<dialog id="review"><form method="dialog"><p class="eyebrow">REVIEW TRANSACTION</p><h2>Check before signing</h2><pre id="review-text"></pre><p class="hint">Simulation passed on devnet. Review the addresses and amounts, then approve in your wallet.</p><div class="columns"><button value="cancel" class="secondary">Cancel</button><button value="confirm" class="primary">Continue to wallet</button></div></form></dialog>`;

const el = <T extends HTMLElement = HTMLElement>(id: string) =>
  document.getElementById(id) as T;
const input = (id: string) => el<HTMLInputElement>(id);
const select = (id: string) => el<HTMLSelectElement>(id);
const rpc = new DevnetRpc("/rpc");
let connections: Connection[] = [];
let loaded: Awaited<ReturnType<DevnetRpc["vault"]>> | undefined;
let busy = false;
let loadVersion = 0;
let desiredBackup = "";
const status = (text: string) => {
  el("status").textContent = text;
};
el<HTMLAnchorElement>("program-link").href = explorer(PROGRAM);
el("wallet-open").onclick = () =>
  el<HTMLDialogElement>("wallet-dialog").showModal();
el("wallet-add").onclick = () =>
  el<HTMLDialogElement>("wallet-dialog").showModal();
el("wallet-close").onclick = () =>
  el<HTMLDialogElement>("wallet-dialog").close();
function walletLabel() {
  const selected = connections.find(
    (c) => c.address === select("account").value,
  );
  el("wallet-open").textContent = selected
    ? `${selected.address.slice(0, 4)}…${selected.address.slice(-4)}`
    : "Connect wallet";
}
select("account").onchange = walletLabel;

function walletsChanged() {
  const wallets = availableWallets();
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
      button.setAttribute(
        "aria-label",
        `${choice.name}: ${installed ? "Connect wallet" : "Not detected"}`,
      );
      const icon = document.createElement("img");
      icon.src = installed?.icon ?? `/wallets/${choice.name.toLowerCase()}.svg`;
      icon.alt = "";
      icon.width = 36;
      icon.height = 36;
      const name = document.createElement("strong");
      name.textContent = choice.name;
      const state = document.createElement("span");
      state.textContent = conflict
        ? "Conflicting providers"
        : installed
          ? "Connect wallet ↗"
          : "Not detected";
      button.append(icon, name, state);
      button.disabled = !installed || busy;
      button.onclick = () => {
        if (installed) void action(() => connectWallet(installed));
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
  el("wallet-help").textContent = wallets.length
    ? "Choose a wallet above, approve its connection request, then create your vault below. You can connect another wallet for backup."
    : "No compatible wallet was detected. Use a browser with your wallet extension installed, or install a wallet below and reload. Embedded browsers may not support wallet extensions.";
  select("wallet").replaceChildren(
    ...wallets.map((w, index) => new Option(w.name, String(index))),
  );
  if (!wallets.length)
    select("wallet").add(new Option("Install a Wallet Standard wallet", ""));
  const selected = wallets.findIndex((w) => w.name === previous);
  if (selected >= 0) select("wallet").value = String(selected);
  select("wallet").disabled = busy || !wallets.length;
  el<HTMLButtonElement>("connect").disabled = busy || !wallets.length;
}
walletsChanged();
registry.on("register", walletsChanged);
registry.on("unregister", (...removed) => {
  connections = connections.filter((c) => !removed.includes(c.wallet));
  renderAccounts();
  walletsChanged();
});
const accountSubscriptions = new Map<Connection["wallet"], () => void>();
function renderAccounts() {
  const active = select("account").value;
  const backup = desiredBackup;
  select("account").replaceChildren(
    ...connections.map(
      (c) => new Option(`${c.wallet.name} · ${c.address}`, c.address),
    ),
  );
  if (!connections.length)
    select("account").add(new Option("Connect a devnet wallet", ""));
  select("backup").replaceChildren(
    new Option("No backup", ""),
    ...connections.map(
      (c) => new Option(`${c.wallet.name} · ${c.address}`, c.address),
    ),
  );
  if (connections.some((c) => c.address === active))
    select("account").value = active;
  if (backup && !connections.some((c) => c.address === backup)) {
    select("backup").add(new Option(`Disconnected backup · ${backup}`, backup));
  }
  select("backup").value = backup;
  walletLabel();
}
select("backup").onchange = () => {
  desiredBackup = select("backup").value;
};
function selectedBackup() {
  const backup = connections.find((c) => c.address === desiredBackup);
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
async function action(work: () => Promise<void>) {
  if (busy) return;
  busy = true;
  document
    .querySelectorAll<
      HTMLButtonElement | HTMLInputElement | HTMLSelectElement
    >(".workspace button, .workspace input, .workspace select")
    .forEach((b) => (b.disabled = true));

  try {
    await work();
  } catch (error) {
    status(error instanceof Error ? error.message : String(error));
  } finally {
    busy = false;
    document
      .querySelectorAll<
        HTMLButtonElement | HTMLInputElement | HTMLSelectElement
      >(".workspace button, .workspace input, .workspace select")
      .forEach((b) => (b.disabled = false));
    walletsChanged();
    showPending();
  }
}
async function connectWallet(wallet: Connection["wallet"]) {
  const added = await connect(wallet);
  if (!added.length)
    throw new Error(
      "This wallet did not expose a devnet signing account. Enable devnet in the wallet.",
    );
  connections = [
    ...connections.filter(
      (c) => c.wallet !== wallet && !added.some((a) => a.address === c.address),
    ),
    ...added,
  ];
  accountSubscriptions.get(wallet)?.();
  accountSubscriptions.set(
    wallet,
    watchAccounts(wallet, (updated) => {
      connections = [
        ...connections.filter(
          (c) =>
            c.wallet !== wallet &&
            !updated.some((a) => a.address === c.address),
        ),
        ...updated,
      ];
      renderAccounts();
      status(
        `${wallet.name} accounts changed. Check the active authority and optional backup before signing.`,
      );
    }),
  );
  renderAccounts();
  el<HTMLDialogElement>("wallet-dialog").close();
  status(
    `${wallet.name} connected. Enter the recipient, confirm its address, then choose Review & create vault.`,
  );
}
el("connect").onclick = () =>
  void action(async () => {
    const wallet = availableWallets()[Number(select("wallet").value)];
    if (!wallet)
      throw new Error(
        "Install Phantom, Solflare or Backpack in this browser and reload.",
      );
    await connectWallet(wallet);
  });
function tab(manage: boolean) {
  el("custody-flow").hidden = manage;
  el("vault-metrics").hidden = !manage;
  el("create-panel").hidden = manage;
  el("manage-panel").hidden = !manage;
  el("new-tab").setAttribute("aria-selected", String(!manage));
  el("manage-tab").setAttribute("aria-selected", String(manage));
}
el("new-tab").onclick = () => tab(false);
el("manage-tab").onclick = () => tab(true);
async function review(summary: string) {
  const dialog = el<HTMLDialogElement>("review");
  el("review-text").textContent = summary;
  dialog.returnValue = "cancel";
  dialog.showModal();
  return new Promise<boolean>((resolve) =>
    dialog.addEventListener(
      "close",
      () => resolve(dialog.returnValue === "confirm"),
      { once: true },
    ),
  );
}
async function transact(
  instructions: Instruction[],
  signers: Connection[],
  summary: string,
) {
  return withTransactionLock(navigator.locks, () =>
    transactLocked(instructions, signers, summary),
  );
}
async function transactLocked(
  instructions: Instruction[],
  signers: Connection[],
  summary: string,
) {
  if (readPending(localStorage))
    throw new Error(
      "A previous transaction is unresolved. Use Check pending transaction before submitting another.",
    );
  status("Checking devnet and simulating transaction…");
  const prepared = await rpc.prepare(
    signers[0].address,
    instructions,
    transactionVersion(signers),
  );
  const simulated = await rpc.simulate(prepared.transaction, false);
  if (simulated.err)
    throw new Error(
      `Simulation failed: ${JSON.stringify(simulated.err)}\n${simulated.logs?.join("\n") ?? ""}`,
    );
  if (
    !(await review(
      `${summary}\n\nFee payer: ${signers[0].address}\nNetwork: Solana devnet`,
    ))
  ) {
    status("Cancelled. Nothing was signed or sent.");
    return false;
  }
  status("Waiting for wallet signature(s)…");
  const signed = await signWithWallets(
    prepared.transaction,
    signers,
    async () => {
      if (
        (await rpc.call<number>("getBlockHeight", [
          { commitment: "confirmed" },
        ])) > prepared.lastValidBlockHeight
      )
        throw new Error(
          "The transaction review expired. Nothing was sent. Review a new transaction.",
        );
    },
  );
  status("Submitting and confirming on devnet…");
  const signature = await rpc.send(
    signed,
    prepared.lastValidBlockHeight,
    (signature) => {
      savePending(localStorage, {
        signature,
        lastValidBlockHeight: prepared.lastValidBlockHeight,
        summary,
      });
      showPending();
    },
  );
  clearPending(localStorage, signature);
  const link = el<HTMLAnchorElement>("transaction");
  link.href = explorer(signature, "tx");
  link.hidden = false;
  status("Confirmed on devnet.");
  return true;
}
el("create").onclick = () =>
  void action(async () => {
    const primary = active(),
      recipient = publicAddress(input("recipient").value);
    if (!input("confirm-recipient").checked)
      throw new Error("Confirm the full recipient address before creation.");
    const backup = selectedBackup();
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
        "This vault address became occupied. Please retry to generate a new vault.",
      );
    if (
      recipientAccount &&
      (recipientAccount.owner !== SYSTEM ||
        recipientAccount.executable ||
        base64Bytes(recipientAccount.data[0]).length)
    )
      throw new Error(
        "Creation requires a System-owned recipient with no data, not executable.",
      );
    const reserve = await rpc.reserve();
    const amount =
      parseSol(input("initial").value) +
      (reserve > safeLamports(existing?.lamports ?? 0)
        ? reserve - safeLamports(existing?.lamports ?? 0)
        : 0n);
    if (
      await transact(
        [transferInstruction(primary.address, vault, amount), create],
        [primary, ...(backup ? [backup] : [])],
        `CREATE VAULT\nRecipient (permanent): ${recipient}\nPrimary: ${primary.address}\nBackup: ${backup?.address ?? "None"}\nVault: ${vault}\nTransfer: ${formatSol(amount)} SOL\nLocked rent reserve: ${formatSol(reserve)} SOL`,
      )
    ) {
      input("vault-address").value = vault;
      tab(true);
      if (await refreshAfterTransaction())
        status(
          "Vault created. Next: withdraw a small test amount and verify receipt and spending from the recipient.",
        );
    }
  });
async function loadVault() {
  const version = ++loadVersion;
  const requested = publicAddress(input("vault-address").value);
  loaded = undefined;
  el("vault-info").hidden = true;
  input("confirm-config").checked = false;
  const vault = await rpc.vault(requested);
  const reserve = await rpc.reserve();
  if (
    version !== loadVersion ||
    input("vault-address").value.trim() !== requested
  )
    return false;
  loaded = vault;
  el("metric-balance").textContent = formatSol(vault.balance);
  el("metric-reserve").textContent = formatSol(reserve);
  el("metric-spendable").textContent = formatSol(
    vault.balance > reserve ? vault.balance - reserve : 0n,
  );
  const entries = [
    ["Recipient", vault.recipient],
    ["Primary", vault.primary],
    ["Backup", vault.backup ?? "None"],
    ["Balance", `${formatSol(vault.balance)} SOL`],
    ["Locked reserve", `${formatSol(reserve)} SOL`],
    [
      "Spendable",
      `${formatSol(vault.balance > reserve ? vault.balance - reserve : 0n)} SOL`,
    ],
  ];
  el("stored-vault-id").textContent = vault.id.toString();
  el("vault-details").replaceChildren(
    ...entries.flatMap(([label, value]) => {
      const dt = document.createElement("dt"),
        dd = document.createElement("dd");
      dt.textContent = label;
      dd.textContent = value;
      return [dt, dd];
    }),
  );
  el("vault-info").hidden = false;
  return true;
}
el("load").onclick = () =>
  void action(async () => {
    if (await loadVault())
      status("Vault loaded. Check its stored configuration before depositing.");
  });
input("vault-address").oninput = () => {
  ++loadVersion;
  for (const id of ["metric-balance", "metric-reserve", "metric-spendable"])
    el(id).textContent = "—";
  input("confirm-config").checked = false;
  loaded = undefined;
  el("vault-info").hidden = true;
};
input("recipient").oninput = () => {
  input("confirm-recipient").checked = false;
};
el("deposit").onclick = () =>
  void action(async () => {
    if (
      !loaded ||
      loaded.address !== input("vault-address").value.trim() ||
      !input("confirm-config").checked
    )
      throw new Error(
        "Load the vault and confirm its stored configuration first.",
      );
    const payer = active(),
      amount = parseSol(input("deposit-amount").value),
      vault = await rpc.vault(loaded.address);
    if (
      await transact(
        [transferInstruction(payer.address, vault.address, amount)],
        [payer],
        `DEPOSIT\nVault: ${vault.address}\nStored recipient: ${vault.recipient}\nAmount: ${formatSol(amount)} SOL`,
      )
    )
      await refreshAfterTransaction();
  });
el("withdraw").onclick = () =>
  void action(async () => {
    if (!loaded || loaded.address !== input("vault-address").value.trim())
      throw new Error("Load the selected vault first.");
    const signer = active(),
      amount = parseSol(input("withdraw-amount").value),
      vault = await rpc.vault(loaded.address);
    if (signer.address !== vault.primary && signer.address !== vault.backup)
      throw new Error("Choose the stored primary or backup authority account.");
    const reserve = await rpc.reserve();
    if (amount > vault.balance - reserve)
      throw new Error(
        "Amount exceeds spendable balance. Rent reserve must remain.",
      );
    const recipient = await rpc.account(vault.recipient);
    const recipientMinimum = await rpc.reserve(
      recipient ? base64Bytes(recipient.data[0]).length : 0,
    );
    if (safeLamports(recipient?.lamports ?? 0) + amount < recipientMinimum)
      throw new Error(
        `Recipient needs a first credit of at least ${formatSol(recipientMinimum - safeLamports(recipient?.lamports ?? 0))} SOL to meet its current rent minimum.`,
      );
    if (
      await transact(
        [
          withdrawInstruction(
            vault.address,
            vault.recipient,
            signer.address,
            amount,
          ),
        ],
        [signer],
        `WITHDRAW\nVault: ${vault.address}\nExact stored recipient: ${vault.recipient}\nAuthority: ${signer.address}\nAmount: ${formatSol(amount)} SOL`,
      )
    )
      await refreshAfterTransaction();
  });
el("full").onclick = () =>
  void action(async () => {
    if (!loaded || loaded.address !== input("vault-address").value.trim())
      throw new Error("Load the selected vault first.");
    const vault = await rpc.vault(loaded.address),
      reserve = await rpc.reserve();
    input("withdraw-amount").value = formatSol(
      vault.balance > reserve ? vault.balance - reserve : 0n,
    );
  });

function showPending() {
  try {
    const pending = readPending(localStorage);
    el("check-pending").hidden = !pending;
    if (pending) {
      const link = el<HTMLAnchorElement>("transaction");
      link.href = explorer(pending.signature, "tx");
      link.hidden = false;
    }
  } catch (error) {
    status(error instanceof Error ? error.message : String(error));
  }
}
el("check-pending").onclick = () =>
  void action(() =>
    withTransactionLock(navigator.locks, async () => {
      const pending = readPending(localStorage);
      if (!pending) return;
      status(`Checking ${pending.signature}…`);
      const outcome = await rpc.transactionStatus(
        pending.signature,
        pending.lastValidBlockHeight,
      );
      if (outcome === "pending") {
        status(
          `Transaction ${pending.signature} is still unresolved. Do not repeat it. Check again shortly.`,
        );
        return;
      }
      clearPending(localStorage, pending.signature);
      status(
        outcome === "confirmed"
          ? `Previous transaction confirmed. Do not repeat it. Refresh the vault balance. ${pending.signature}`
          : `Previous transaction ${outcome}. You may review a new transaction. ${pending.signature}`,
      );
    }),
  );
window.addEventListener("storage", showPending);
showPending();

async function refreshAfterTransaction() {
  try {
    return await loadVault();
  } catch (error) {
    status(
      `Transaction confirmed, but the balance refresh failed. Do not repeat the transaction. Load the vault again. ${error instanceof Error ? error.message : String(error)}`,
    );
    return false;
  }
}
