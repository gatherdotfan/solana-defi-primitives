import * as evidence from "../src/loan-evidence-panel";
import * as chainIndex from "../src/chain-index";
/** Regression tests for the three findings from audit round 1.
 * No network calls, real wallet extensions, or transactions are sent.
 */
import assert from "node:assert/strict";
import { test } from "node:test";
import { readFileSync } from "node:fs";
import vm from "node:vm";
import ts from "typescript";
import {
  address,
  blockhash,
  compileTransaction,
  createTransactionMessage,
  setTransactionMessageFeePayer,
  setTransactionMessageLifetimeUsingBlockhash,
  appendTransactionMessageInstructions,
  generateKeyPairSigner,
  signTransaction,
  getSignatureFromTransaction,
} from "@solana/kit";
import * as kit from "@solana/kit";
import * as loanClock from "../src/loan-clock";
import * as loanScreen from "../src/loan-screen";
import * as loanWire from "../src/loan-wire";
import * as loanData from "../src/loan-data";
import * as routes from "../src/routes";
import * as display from "../src/display";
import * as reviewModule from "../src/review";
import * as vaultIdModule from "../src/vault-id";
import * as vault from "../src/vault";
import * as rpcModule from "../src/rpc";
import * as walletSessionModule from "../src/wallet-session";
import * as walletModule from "../src/wallet";
import * as pendingModule from "../src/pending";
import * as coordinationModule from "../src/coordination";

// A minimal DOM model executes the actual main.ts handlers. This does not claim
// full browser rendering, extension behavior, or live RPC coverage.
class Element {
  dataset: Record<string, string> = {};
  value = "";
  textContent = "";
  hidden = false;
  checked = false;
  disabled = false;
  children: Element[] = [];
  onclick?: () => unknown;
  oninput?: () => unknown;
  onchange?: () => unknown;
  constructor(public tag = "") {}
  get selectedOptions() {
    return this.children.filter((c) => c.value === this.value);
  }
  replaceChildren(...children: Element[]) {
    this.children = children;
    if (this.tag === "select") this.value = children[0]?.value ?? "";
  }
  append(...children: Element[]) {
    this.children.push(...children);
  }
  add(child: Element) {
    this.children.push(child);
    if (this.children.length === 1) this.value = child.value;
  }
  setAttribute() {}
  setCustomValidity() {}
  addEventListener() {}
  focus() {}
  querySelectorAll() {
    return [];
  }
}
function ui(
  mockRpc: Partial<rpcModule.DevnetRpc> = {},
  saved = new Map<string, string>(),
) {
  const elements = new Map<string, Element>();
  const get = (id: string) => {
    if (!elements.has(id))
      elements.set(
        id,
        new Element(
          ["wallet", "account", "backup"].includes(id) ? "select" : "div",
        ),
      );
    return elements.get(id)!;
  };
  const moduleExports = {};
  const location = new URL("http://localhost/");
  const change = (_: unknown, __: string, path: string) => {
    location.href = new URL(path, location).href;
  };
  const context = vm.createContext({
    URL,
    location,
    history: { pushState: change, replaceState: change },
    exports: moduleExports,
    console,
    window: {
      addEventListener() {},
      scrollTo() {},
      setTimeout() {
        return 1;
      },
      clearTimeout() {},
      matchMedia: () => ({ matches: true }),
    },
    navigator: {
      locks: {
        request: async (
          _name: string,
          _options: unknown,
          callback: (lock: unknown) => unknown,
        ) => callback({}),
      },
    },
    ...pendingModule,
    localStorage: {
      getItem: (key: string) => saved.get(key) ?? null,
      setItem: (key: string, value: string) => saved.set(key, value),
      removeItem: (key: string) => saved.delete(key),
    },
    document: {
      addEventListener() {},
      getElementById: get,
      querySelector: () => get("app"),
      querySelectorAll: () => [],
      createElement: (tag: string) => new Element(tag),
    },
    Option: class extends Element {
      constructor(label: string, value: string) {
        super("option");
        this.textContent = label;
        this.value = value;
      }
    },
    require: (name: string) => {
      if (name === "@solana/kit") return kit;
      if (name === "./wallet-session") return walletSessionModule;
      if (name === "./loan-clock") return loanClock;
      if (name === "./loan-evidence-panel") return evidence;
      if (name === "./chain-index") return chainIndex;
      if (name === "./loan-screen") return loanScreen;
      if (name === "./loan-wire") return loanWire;
      if (name === "./loan-data") return loanData;
      if (name === "./routes") return routes;
      if (name === "./display") return display;
      if (name === "./review") return reviewModule;
      if (name === "./coordination") return coordinationModule;
      if (name === "./pending") return pendingModule;
      if (name === "./vault-id") return vaultIdModule;
      if (name === "./vault") return vault;
      if (name === "./rpc")
        return {
          ...rpcModule,
          DevnetRpc: class {
            constructor() {
              return mockRpc;
            }
          },
        };
      if (name === "./wallet")
        return {
          ...walletModule,
          availableWallets: () => [],
          registry: { on() {} },
        };
      if (name.endsWith(".css") || name.startsWith("@fontsource-variable/"))
        return {};
      throw new Error(`Unexpected import ${name}`);
    },
  });
  const source = readFileSync(
    new URL("../src/main.ts", import.meta.url),
    "utf8",
  ).replace("import.meta.env.DEV", "true");
  vm.runInContext(
    ts.transpileModule(source, {
      compilerOptions: {
        module: ts.ModuleKind.CommonJS,
        target: ts.ScriptTarget.ES2022,
      },
    }).outputText,
    context,
  );
  return {
    get,
    saved,
    context,
    run: (source: string) => vm.runInContext(source, context),
  };
}

test("SVW-01: an accepted send followed by an RPC polling error preserves the signature", async () => {
  const payer = await generateKeyPairSigner();
  const tx = await signTransaction(
    [payer.keyPair],
    compileTransaction(
      appendTransactionMessageInstructions(
        [vault.transferInstruction(payer.address, vault.PROGRAM, 1n)],
        setTransactionMessageLifetimeUsingBlockhash(
          { blockhash: blockhash(vault.SYSTEM), lastValidBlockHeight: 100n },
          setTransactionMessageFeePayer(
            payer.address,
            createTransactionMessage({ version: 0 }),
          ),
        ),
      ),
    ),
  );
  const signature = getSignatureFromTransaction(tx);
  const rpc = new rpcModule.DevnetRpc(
    "primary",
    new rpcModule.DevnetRpc("witness"),
  );
  let submitted = false;
  let persisted = false;
  rpc.simulate = async () => {
    assert(persisted);
    return { err: null, logs: [] };
  };
  rpc.call = async <T>(method: string): Promise<T> => {
    if (method === "sendTransaction") {
      assert(persisted, "Pending signature must be saved before submission");
      submitted = true;
      return signature as T;
    }
    if (method === "getSignatureStatuses")
      throw new Error("Devnet RPC returned HTTP 503. Try again later.");
    throw new Error(`Unexpected method ${method}`);
  };
  await assert.rejects(
    () =>
      rpc.send(tx, 100, () => {
        persisted = true;
      }),
    (error: Error) => {
      assert(submitted);
      assert(error.message.includes(signature));
      assert(
        error.message.includes(
          "Check its status before creating another transaction",
        ),
      );
      return true;
    },
  );
  submitted = false;
  await assert.rejects(
    () =>
      rpc.send(tx, 100, () => {
        throw new Error("Storage unavailable");
      }),
    /Storage unavailable/,
  );
  assert.equal(submitted, false);
});

test("SVW-02: changing the address while load is pending discards the stale result", async () => {
  const a = address("9ZXhtTro69UnsfRMPCh7YHdGFxW2gCagHsB4ZMp3aA5c");
  const b = address("TNsrASQzSg5fCPeheYDPfce2fbXT5jjTuAZFqHepQMZ");
  let complete!: (value: unknown) => void;
  const app = ui({
    vault: (() =>
      new Promise<unknown>((resolve) => {
        complete = resolve;
      })) as rpcModule.DevnetRpc["vault"],
    reserve: async () => 10n,
  });
  app.run(`route={page:"details",address:"${a}"}`);
  const loading = app.run("loadVault()");
  app.run(`invalidate(); route={page:"details",address:"${b}"}`);
  assert.equal(app.run("loaded"), undefined);
  complete({
    address: a,
    recipient: vault.PROGRAM,
    primary: vault.SYSTEM,
    id: 1n,
    bump: 255,
    balance: 100n,
  });
  await loading;
  assert.equal(app.run("route.address"), b);
  assert.equal(app.run("loaded"), undefined);
  assert.equal(app.get("vault-info").hidden, true);
});

test("SVW-03: disconnected backup stays selected and blocks creation until explicit removal", () => {
  const app = ui();
  app.run(
    `connections = [{address:'primary', wallet:{name:'Phantom'}}, {address:'backup', wallet:{name:'Backpack'}}]; renderAccounts();`,
  );
  app.get("backup").value = "backup";
  app.get("backup").onchange!();
  app.run(
    `connections = connections.filter(c => c.address !== 'backup'); renderAccounts();`,
  );
  assert.equal(app.get("backup").value, "backup");
  assert.match(
    app.get("backup").selectedOptions[0].textContent,
    /Disconnected/,
  );
  assert.throws(
    () => app.run("selectedBackup()"),
    /Reconnect the selected backup/,
  );
  app.get("backup").value = "";
  app.get("backup").onchange!();
  assert.equal(app.run("selectedBackup()"), undefined);
});

test("Boundary: a registered provider can self-identify as Phantom; metadata is not authentication", async () => {
  const fake = {
    name: "Phantom",
    version: "1.0.0",
    icon: "data:image/svg+xml;base64,PHN2Zy8+",
    accounts: [],
    chains: ["solana:devnet"],
    features: {
      "standard:connect": { connect: async () => ({ accounts: [] }) },
      "solana:signTransaction": {},
    },
  } as unknown as Parameters<typeof walletModule.registry.register>[0];
  const unregister = walletModule.registry.register(fake);
  try {
    assert.equal(
      walletModule
        .availableWallets()
        .find((w) => w.name.toLowerCase() === "phantom"),
      fake,
    );
  } finally {
    unregister();
  }
});

test("SVW-01: pending record survives reload, blocks new sends, and clears only its own signature", async () => {
  const app = ui();
  const record = {
    signature: "1".repeat(64),
    lastValidBlockHeight: 100,
    summary: "DEPOSIT 0.001 SOL",
  };
  app.context.record = record;
  app.run("savePending(localStorage, record); showPending();");
  const reloaded = ui({}, app.saved);
  assert.equal(reloaded.get("check-pending").hidden, false);
  await assert.rejects(
    () => reloaded.run('transact([], [], "new operation")'),
    /previous transaction is unresolved/,
  );
  assert.equal(app.get("check-pending").hidden, false);
  assert.equal(app.get("transaction").hidden, false);
  assert.equal(
    app.run("readPending(localStorage).signature"),
    record.signature,
  );
  await assert.rejects(
    () => app.run('transact([], [], "new operation")'),
    /previous transaction is unresolved/,
  );
  app.run('clearPending(localStorage, "different");');
  assert.equal(
    app.run("readPending(localStorage).signature"),
    record.signature,
  );
  app.run("clearPending(localStorage, record.signature); showPending();");
  assert.equal(app.run("readPending(localStorage)"), undefined);
  assert.equal(app.get("check-pending").hidden, true);
});

test("SVW-01: confirmation, failure and expiry are distinguished, including a history recheck", async () => {
  const witness = new rpcModule.DevnetRpc("witness");
  const rpc = new rpcModule.DevnetRpc("primary", witness);
  const ok = { confirmationStatus: "finalized", slot: 100, err: null };
  const failure = { ...ok, err: { InstructionError: [0, "error"] } };
  const set = (p: rpcModule.DevnetRpc, ...statuses: unknown[]) => {
    p.call = async <T>(method: string, params: unknown[] = []) => {
      if (method === "getGenesisHash") return vault.GENESIS as T;
      if (method === "getSignatureStatuses") {
        assert.deepEqual(params, [
          ["signature"],
          { searchTransactionHistory: true },
        ]);
        return { context: { slot: 150 }, value: [statuses.shift()] } as T;
      }
      if (method === "getEpochInfo") {
        assert.deepEqual(params, [{ commitment: "finalized" }]);
        return { absoluteSlot: 145, blockHeight: 101 } as T;
      }
      if (method === "getFirstAvailableBlock") return 10 as T;
      if (method === "isBlockhashValid")
        return { context: { slot: 145 }, value: false } as T;
      throw new Error(method);
    };
  };
  for (const [a, b, expected] of [
    [ok, ok, "confirmed"],
    [{ ...ok, slot: 79 }, { ...ok, slot: 79 }, "pending"],
    [failure, failure, "failed"],
    [ok, failure, "pending"],
    [ok, null, "pending"],
    [null, failure, "pending"],
    [ok, { ...ok, slot: 99 }, "pending"],
    [failure, { ...failure, err: "Other" }, "pending"],
    ...["processed", "confirmed"].map((confirmationStatus) => [
      { ...ok, confirmationStatus },
      { ...ok, confirmationStatus },
      "pending",
    ]),
  ]) {
    set(rpc, a);
    set(witness, b);
    assert.equal(
      await rpc.transactionStatus("signature", 100, {
        slot: 80,
        hash: vault.SYSTEM,
      }),
      expected,
    );
  }
  for (const [second, expected] of [
    [null, "expired"],
    [ok, "pending"],
    [failure, "pending"],
  ]) {
    set(rpc, null, null);
    set(witness, null, second);
    assert.equal(
      await rpc.transactionStatus("signature", 100, {
        slot: 80,
        hash: vault.SYSTEM,
      }),
      expected,
    );
  }
  set(rpc, null);
  set(witness, null);
  assert.equal(
    await rpc.transactionStatus("signature", 100),
    "pending",
    "legacy expiry",
  );
  set(rpc, null);
  set(witness, null);
  assert.equal(
    await rpc.transactionStatus("signature", 101, {
      slot: 80,
      hash: vault.SYSTEM,
    }),
    "pending",
    "expiry equality",
  );
  set(rpc, null);
  set(witness, null);
  assert.equal(
    await rpc.transactionStatus("signature", 100, {
      slot: 9,
      hash: vault.SYSTEM,
    }),
    "pending",
    "history truncated",
  );
});

test("agreed finalized slots set a monotonic lower bound on account and balance reads", async () => {
  const witness = new rpcModule.DevnetRpc("witness");
  const rpc = new rpcModule.DevnetRpc("primary", witness);
  let expected: number | undefined;
  for (const [confirmationStatus, slot] of [
    ["processed", 100],
    ["confirmed", 98],
    ["finalized", 95],
    ["finalized", 90],
  ] as const) {
    rpc.call = witness.call = async <T>(
      method: string,
      params: unknown[] = [],
    ) => {
      if (method === "getGenesisHash") return vault.GENESIS as T;
      if (method === "getSignatureStatuses")
        return {
          context: { slot: 110 },
          value: [{ confirmationStatus, slot, err: null }],
        } as T;
      assert.equal(
        (params[1] as { minContextSlot?: number }).minContextSlot,
        expected,
      );
      return { value: null } as T;
    };
    await rpc.transactionStatus("a", 10);
    if (confirmationStatus === "finalized") expected = 95;
    await rpc.account(vault.PROGRAM);
    await rpc.accounts([vault.PROGRAM]);
  }
});

test("SVW-02: newer load wins even when the older request completes last", async () => {
  const a = address("9ZXhtTro69UnsfRMPCh7YHdGFxW2gCagHsB4ZMp3aA5c");
  const b = address("TNsrASQzSg5fCPeheYDPfce2fbXT5jjTuAZFqHepQMZ");
  const resolvers = new Map<string, (value: unknown) => void>();
  const app = ui({
    vault: ((key: string) =>
      new Promise<unknown>((resolve) =>
        resolvers.set(key, resolve),
      )) as rpcModule.DevnetRpc["vault"],
    reserve: async () => 10n,
  });
  const state = (key: string) => ({
    address: key,
    recipient: vault.PROGRAM,
    primary: vault.SYSTEM,
    id: 1n,
    bump: 255,
    balance: 100n,
  });
  app.run(`route={page:"details",address:"${a}"}`);
  const old = app.run("loadVault()");
  app.run(`invalidate(); route={page:"details",address:"${b}"}`);
  const current = app.run("loadVault()");
  resolvers.get(b)!(state(b));
  await current;
  resolvers.get(a)!(state(a));
  await old;
  assert.equal(app.run("loaded.address"), b);
  assert.equal(app.get("vault-info").hidden, false);
});

test("SVW-03: reconnecting the chosen backup restores it without changing the choice", () => {
  const app = ui();
  app.run(
    `connections = [{address:'primary', wallet:{name:'Phantom'}}, {address:'backup', wallet:{name:'Backpack'}}]; renderAccounts();`,
  );
  app.get("backup").value = "backup";
  app.get("backup").onchange!();
  app.run(`connections = connections.slice(0,1); renderAccounts();`);
  assert.throws(() => app.run("selectedBackup()"), /Reconnect/);
  app.run(
    `connections.push({address:'backup',wallet:{name:'Backpack'}}); renderAccounts();`,
  );
  assert.equal(app.run("selectedBackup().address"), "backup");
  assert.equal(app.get("backup").value, "backup");
});

test("SVW-01: balance refresh failure preserves the confirmed outcome", async () => {
  const app = ui({
    reserve: async () => 10n,
    vault: async () => {
      throw new Error("HTTP 503");
    },
  });
  app.run(
    'route={page:"details",address:"9ZXhtTro69UnsfRMPCh7YHdGFxW2gCagHsB4ZMp3aA5c"}',
  );
  assert.equal(await app.run('refreshDetails("confirmed")'), false);
  assert.match(app.get("status").textContent, /Transaction confirmed/);
  assert.match(app.get("status").textContent, /Do not repeat/);
});

test("vault listing discards responses after the lookup wallet changes", async () => {
  let resolve!: (value: never[]) => void;
  const app = ui({
    myVaults: () =>
      new Promise((r) => {
        resolve = r;
      }),
    reserve: async () => 1n,
  });
  app.run(`route={page:"list",wallet:"${vault.PROGRAM}"}`);
  const pending = app.run("refreshVaultList()");
  await new Promise((resolve) => setImmediate(resolve)); // Wait for direct fallback to start.
  app.run('navigate("/vaults")');
  resolve([]);
  await pending;
  assert.equal(app.get("welcome").hidden, false);
  assert.equal(app.get("results").hidden, true);
  assert.equal(app.get("vault-list").children.length, 0);
});

test("confirmed creation opens My vaults for the creating wallet and survives discovery failure", async () => {
  const app = ui({
    myVaults: async () => {
      throw new Error("RPC unavailable");
    },
    reserve: async () => 1n,
  });
  app.run('history.pushState(null,"","/vaults/new")');
  await app.run(`showCreatedVault("${vault.PROGRAM}", "${vault.SYSTEM}")`);
  assert.equal(app.get("list-panel").hidden, false);
  assert.equal(app.get("create-panel").hidden, true);
  assert.equal(app.get("manage-panel").hidden, true);
  assert.equal(app.run("location.pathname"), "/vaults");
  assert.equal(
    app.get("view-wallet").children[0].children[0].textContent,
    vault.PROGRAM,
  );
  assert.equal(app.get("created").hidden, false);
  assert.match(
    app.get("creation-confirmation").textContent,
    /Vault created successfully/,
  );
  assert.match(app.get("list-status").textContent, /Creation confirmed/);
  assert.match(
    app.get("list-status").textContent,
    /Only the list refresh failed/,
  );
});

test("recovered creation returns to its vault without treating a disconnected wallet as active", async () => {
  const saved = new Map<string, string>();
  pendingModule.savePending(
    {
      getItem: (key) => saved.get(key) ?? null,
      setItem: (key, value) => saved.set(key, value),
    },
    {
      signature: "1".repeat(64),
      lastValidBlockHeight: 42,
      summary:
        "Review creation\nPrimary: " +
        vault.PROGRAM +
        "\nVault: " +
        vault.SYSTEM,
    },
  );
  const app = ui(
    {
      assertNetwork: async () => {},
      transactionStatus: async () => "confirmed",
      myVaults: async () => [],
      reserve: async () => 10n,
    },
    saved,
  );
  app.run('navigate("/vaults/new")');
  app.get("check-pending").onclick!();
  await new Promise((resolve) => setImmediate(resolve));
  assert.equal(app.run("location.pathname"), "/vaults");
  assert.equal(app.get("created").hidden, false);
  assert.equal(app.run("account()"), "");
  assert.match(app.get("view-label").textContent, /read only/);
  assert.equal(saved.size, 0);
});
