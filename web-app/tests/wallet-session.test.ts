import assert from "node:assert/strict";
import { test } from "node:test";
import { address } from "@solana/kit";
import type { Wallet, WalletAccount } from "@wallet-standard/base";
import {
  WalletAccounts,
  WalletSession,
  WALLET_SESSION_KEY,
} from "../src/wallet-session";
const key = "9MeEoMizQJytAftynTfpQCg3vueBagN3PPHaVapoS6Kf";
const other = "11111111111111111111111111111111";
function fixture(exposed = true) {
  const account = {
    address: key,
    publicKey: new Uint8Array(32),
    chains: ["solana:devnet"],
    features: ["solana:signTransaction"],
  } satisfies WalletAccount;
  let accounts: readonly WalletAccount[] = exposed ? [account] : [];
  const calls: unknown[] = [];
  let authorize = async () => {
    accounts = [account];
  };
  const wallet = {
    name: "Session test",
    version: "1.0.0",
    icon: "data:image/svg+xml;base64,PHN2Zy8+",
    chains: ["solana:devnet"],
    get accounts() {
      return accounts;
    },
    features: {
      "standard:connect": {
        async connect(input: unknown) {
          calls.push(input);
          await authorize();
          return { accounts };
        },
      },
      "solana:signTransaction": {},
    },
  } satisfies Wallet;
  const values = new Map([
    [
      WALLET_SESSION_KEY,
      JSON.stringify({ version: 1, wallet: wallet.name, address: key }),
    ],
  ]);
  const storage = {
    getItem: (k: string) => values.get(k) ?? null,
    setItem: (k: string, v: string) => {
      values.set(k, v);
    },
    removeItem: (k: string) => {
      values.delete(k);
    },
  };
  let wallets: Wallet[] = [wallet];
  return {
    wallet,
    calls,
    values,
    storage,
    session: new WalletSession(
      () => storage,
      () => wallets,
    ),
    setWallets: (w: Wallet[]) => {
      wallets = w;
    },
    setAccounts: (a: readonly WalletAccount[]) => {
      accounts = a;
    },
    setAuthorize: (fn: typeof authorize) => {
      authorize = fn;
    },
    account,
  };
}
test("authorization order never overrides a manual selection", () => {
  const { wallet, account } = fixture();
  const accounts = new WalletAccounts();
  const a = { wallet, account, address: address(key) };
  const b = {
    wallet,
    account: { ...account, address: other },
    address: address(other),
  };
  accounts.update(wallet, [a, b], key);
  accounts.select(b);
  const fresh = { ...b.account };
  accounts.update(wallet, [{ ...a }, { ...b, account: fresh }]);
  assert.equal(accounts.active, b);
  assert.equal(accounts.active?.account, fresh);
  accounts.select(a);
  accounts.update(wallet, [b, a]);
  assert.equal(accounts.active, a);
  accounts.update(wallet, [b]);
  assert.equal(accounts.active, undefined);
  accounts.update(wallet, [b]);
  assert.equal(accounts.active, undefined);
});

test("adding a second wallet or receiving inactive events never changes the active provider", () => {
  const { wallet, account } = fixture();
  const accounts = new WalletAccounts();
  const a = { wallet, account, address: address(key) };
  const b = { ...a, wallet: fixture().wallet };
  accounts.update(wallet, [a], key);
  accounts.update(b.wallet, [b]);
  assert.deepEqual(accounts.choices(), [a]);
  accounts.update(b.wallet, [b], key);
  assert.equal(accounts.active, b);
  accounts.update(wallet, [{ ...a }]);
  assert.equal(accounts.choices()[0], b);
  accounts.update(b.wallet, []);
  assert.equal(accounts.active, undefined);
  assert.deepEqual(accounts.choices(), [a]);
  accounts.update(b.wallet, [b]);
  assert.equal(accounts.active, b);
  accounts.remove(b.wallet);
  accounts.update(wallet, [a]);
  assert.equal(accounts.active, undefined);
});

test("refresh restores only the saved live account without prompting or signing", async () => {
  const f = fixture();
  let restored = "";
  await f.session.restore((c) => {
    restored = c.address;
  });
  assert.equal(restored, key);
  assert.deepEqual(f.calls, []);
});
test("silent authorization restores accounts, never falls back to interactive connect", async () => {
  const f = fixture(false);
  let restored = "";
  await f.session.restore((c) => {
    restored = c.address;
  });
  assert.equal(restored, key);
  assert.deepEqual(f.calls, [{ silent: true }]);
  const locked = fixture(false);
  locked.setAuthorize(async () => {
    throw Error("locked");
  });
  await locked.session.restore(() => assert.fail("locked wallet restored"));
  await locked.session.restore(() => assert.fail("retried wallet"));
  assert.deepEqual(locked.calls, [{ silent: true }]);
});
test("changed, revoked or non-devnet accounts cannot restore a saved authority", async () => {
  for (const accounts of [
    [],
    [{ ...fixture().account, address: other }],
    [{ ...fixture().account, chains: ["solana:mainnet"] as const }],
  ]) {
    const f = fixture();
    f.setAccounts(accounts);
    f.setAuthorize(async () => {});
    await f.session.restore(() => assert.fail("stale authority restored"));
  }
});
test("explicit disconnect or manual selection cancels a late restore", async () => {
  for (const disconnect of [true, false]) {
    const f = fixture(false);
    let resolve!: () => void;
    f.setAuthorize(
      () =>
        new Promise<void>((r) => {
          resolve = r;
        }),
    );
    const pending = f.session.restore(() =>
      assert.fail("late restore applied"),
    );
    if (disconnect) f.session.remember();
    else f.session.cancel();
    f.setAccounts([f.account]);
    resolve();
    await pending;
    if (disconnect) assert.equal(f.storage.getItem(WALLET_SESSION_KEY), null);
  }
});
test("late registration restores once; duplicate or removed providers cannot restore", async () => {
  const f = fixture();
  f.setWallets([]);
  let count = 0;
  await f.session.restore(() => count++);
  f.setWallets([f.wallet]);
  await f.session.restore(() => count++);
  await f.session.restore(() => count++);
  assert.equal(count, 1);
  const duplicate = fixture();
  duplicate.setWallets([duplicate.wallet, duplicate.wallet]);
  await duplicate.session.restore(() => assert.fail("ambiguous provider"));
  const removed = fixture(false);
  removed.setAuthorize(async () => {
    removed.setAccounts([removed.account]);
    removed.setWallets([]);
  });
  await removed.session.restore(() => assert.fail("removed provider"));
});
test("corrupt or unavailable storage does not connect or break manual usage", async () => {
  const f = fixture();
  for (const raw of [
    "{",
    "null",
    JSON.stringify({ version: 2, wallet: f.wallet.name, address: key }),
    JSON.stringify({ version: 1, wallet: f.wallet.name, address: "invalid" }),
    "x".repeat(1025),
  ]) {
    f.values.set(WALLET_SESSION_KEY, raw);
    await new WalletSession(
      () => f.storage,
      () => [f.wallet],
    ).restore(() => assert.fail("invalid hint"));
  }
  const blocked = new WalletSession(() => {
    throw Error("denied");
  });
  blocked.remember();
  await blocked.restore(() => assert.fail("no storage"));
  assert.deepEqual(f.calls, []);
});
test("remember stores only public metadata; disconnect preserves pending transactions", () => {
  const f = fixture();
  f.values.set("pending-transaction", "preserve");
  f.session.remember({
    wallet: f.wallet,
    account: f.account,
    address: address(key),
  });
  assert.deepEqual(JSON.parse(f.storage.getItem(WALLET_SESSION_KEY)!), {
    version: 1,
    wallet: f.wallet.name,
    address: key,
  });
  f.session.remember();
  assert.equal(f.values.size, 1);
  assert.equal(f.values.get("pending-transaction"), "preserve");
});
