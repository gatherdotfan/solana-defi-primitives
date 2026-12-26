import * as evidence from "../src/loan-evidence-panel";
/** Regression tests for sending, recovery and stale answers.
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
import * as termsModule from "../src/terms";
import * as solana from "../src/solana";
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
  screen: Partial<typeof loanScreen> = {},
) {
  const elements = new Map<string, Element>();
  const get = (id: string) => {
    if (!elements.has(id))
      elements.set(
        id,
        new Element(["wallet", "account"].includes(id) ? "select" : "div"),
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
      if (name === "./loan-screen") return { ...loanScreen, ...screen };
      if (name === "./loan-wire") return loanWire;
      if (name === "./loan-data") return loanData;
      if (name === "./routes") return routes;
      if (name === "./display") return display;
      if (name === "./review") return reviewModule;
      if (name === "./terms") return termsModule;
      if (name === "./coordination") return coordinationModule;
      if (name === "./pending") return pendingModule;
      if (name === "./solana") return solana;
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

test("an accepted send followed by an RPC polling error preserves the signature", async () => {
  const payer = await generateKeyPairSigner();
  const tx = await signTransaction(
    [payer.keyPair],
    compileTransaction(
      appendTransactionMessageInstructions(
        [await loanWire.createAta(payer.address, payer.address)],
        setTransactionMessageLifetimeUsingBlockhash(
          { blockhash: blockhash(solana.SYSTEM), lastValidBlockHeight: 100n },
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
  // The last check before the send, and the simulation of the signed transaction.
  await assert.rejects(
    rpc.send(tx, 100, undefined, undefined, undefined, () => {
      throw new Error("Wallet changed");
    }),
    /Submission could not be confirmed/,
  );
  assert.equal(submitted, false);
  rpc.simulate = async () => ({ err: "AccountNotFound", logs: [] });
  await assert.rejects(rpc.send(tx, 100), /Submission could not be confirmed/);
  assert.equal(submitted, false);
  // A provider that answers with another signature is not believed.
  rpc.simulate = async () => ({ err: null, logs: [] });
  rpc.call = async <T>() => "1".repeat(64) as T;
  await assert.rejects(rpc.send(tx, 100), (error: Error) => {
    assert.match(error.message, /Submission could not be confirmed/);
    assert(error.message.includes(signature));
    return true;
  });
});

const a = address("9ZXhtTro69UnsfRMPCh7YHdGFxW2gCagHsB4ZMp3aA5c");
const b = address("TNsrASQzSg5fCPeheYDPfce2fbXT5jjTuAZFqHepQMZ");
// Loan reads that the test finishes by hand. Like the real page, a stale one changes nothing.
function slowLoans() {
  const finish = new Map<string, () => void>();
  const app = ui({}, undefined, {
    refreshLoanDetail: async (s, key) => {
      await new Promise<void>((resolve) => finish.set(key, resolve));
      if (s.fresh()) app.get("phase").textContent = "Phase of " + key;
    },
  });
  return { app, finish };
}

test("changing the loan while a read is pending discards the stale result", async () => {
  const { app, finish } = slowLoans();
  app.run(`route={page:"loan",address:"${a}"}`);
  const reading = app.run('refreshDetails("manual")');
  app.run(`invalidate(); route={page:"loan",address:"${b}"}`);
  finish.get(a)!();
  assert.equal(await reading, false);
  assert.equal(app.run("route.address"), b);
  assert.equal(app.get("phase").textContent, "");
});

test("the newer read wins even when the older one finishes last", async () => {
  const { app, finish } = slowLoans();
  app.run(`route={page:"loan",address:"${a}"}`);
  const old = app.run('refreshDetails("manual")');
  app.run(`invalidate(); route={page:"loan",address:"${b}"}`);
  const current = app.run('refreshDetails("manual")');
  finish.get(b)!();
  assert.equal(await current, true);
  finish.get(a)!();
  assert.equal(await old, false);
  assert.equal(app.get("phase").textContent, "Phase of " + b);
  assert.equal(app.get("loan-refresh").textContent, "Refresh");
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

test("pending record survives reload, blocks new sends, and clears only its own signature", async () => {
  const app = ui();
  const record = {
    signature: "1".repeat(64),
    lastValidBlockHeight: 100,
    summary: "Repay loan",
  };
  app.context.record = record;
  app.run("savePending(localStorage, record); showPending();");
  const reloaded = ui({}, app.saved);
  assert.equal(reloaded.get("check-pending").hidden, false);
  await assert.rejects(
    () => reloaded.run('transact({}, {}, "new operation", [], contextVersion)'),
    /previous transaction is unresolved/,
  );
  assert.equal(app.get("check-pending").hidden, false);
  assert.equal(app.get("transaction").hidden, false);
  assert.equal(
    app.run("readPending(localStorage).signature"),
    record.signature,
  );
  await assert.rejects(
    () => app.run('transact({}, {}, "new operation", [], contextVersion)'),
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

test("confirmation, failure and expiry are distinguished, including a history recheck", async () => {
  const witness = new rpcModule.DevnetRpc("witness");
  const rpc = new rpcModule.DevnetRpc("primary", witness);
  const ok = { confirmationStatus: "finalized", slot: 100, err: null };
  const failure = { ...ok, err: { InstructionError: [0, "error"] } };
  const set = (p: rpcModule.DevnetRpc, ...statuses: unknown[]) => {
    p.call = async <T>(method: string, params: unknown[] = []) => {
      if (method === "getGenesisHash") return solana.GENESIS as T;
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
        hash: solana.SYSTEM,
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
        hash: solana.SYSTEM,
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
      hash: solana.SYSTEM,
    }),
    "pending",
    "expiry equality",
  );
  set(rpc, null);
  set(witness, null);
  assert.equal(
    await rpc.transactionStatus("signature", 100, {
      slot: 9,
      hash: solana.SYSTEM,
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
      if (method === "getGenesisHash") return solana.GENESIS as T;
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
    await rpc.account(loanWire.LOAN);
    await rpc.accounts([loanWire.LOAN]);
  }
});

test("a failed reading after a confirmed transaction never hides the confirmation", async () => {
  const app = ui({}, undefined, {
    refreshLoanDetail: async () => {
      throw new Error("HTTP 503");
    },
  });
  app.run(`route={page:"loan",address:"${a}"}`);
  assert.equal(await app.run('refreshDetails("confirmed")'), false);
  assert.match(app.get("status").textContent, /Transaction confirmed/);
  assert.match(app.get("status").textContent, /Do not repeat/);
});

test("a recovered offer opens its loan without treating a disconnected wallet as active", async () => {
  const saved = new Map<string, string>();
  pendingModule.savePending(
    {
      getItem: (key) => saved.get(key) ?? null,
      setItem: (key, value) => saved.set(key, value),
    },
    {
      signature: "1".repeat(64),
      lastValidBlockHeight: 42,
      summary: "Create loan offer\nLoan: " + a,
    },
  );
  const opened: unknown[] = [];
  const app = ui({ transactionStatus: async () => "confirmed" }, saved, {
    showLoans: async (route) => void opened.push(route),
    refreshLoanDetail: async (_, key) => void opened.push(key),
  });
  app.run('navigate("/loans/new")');
  app.get("check-pending").onclick!();
  await new Promise((resolve) => setImmediate(resolve));
  assert.equal(app.run("location.pathname"), "/loans/" + a);
  assert.equal(opened.at(-1), a);
  assert.equal(app.run("account()"), "");
  assert.match(app.get("status").textContent, /Loan offer created/);
  assert.equal(saved.size, 0);
});
