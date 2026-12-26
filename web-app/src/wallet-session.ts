import { isAddress } from "@solana/kit";
import type { Wallet } from "@wallet-standard/base";
import {
  availableWallets,
  connect,
  devnetConnections,
  type Connection,
} from "./wallet";

export const WALLET_SESSION_KEY = "solo-wallet-session-v1";
type Selection = { version: 1; wallet: string; address: string };
type Storage = Pick<globalThis.Storage, "getItem" | "setItem" | "removeItem">;

// A provider may expose several accounts, including an address also held
// by another provider. Only an explicit switch or an update from the active
// provider may select a signer. Never fall through to another one on disconnect.
export class WalletAccounts {
  private readonly providers = new Map<Wallet, Connection[]>();
  private preferred?: Wallet;
  get awaitingPhantom() {
    return !this.active && this.preferred?.name.toLowerCase() === "phantom";
  }
  active?: Connection;

  select(connection: Connection) {
    this.preferred = connection.wallet;
    this.active = connection;
  }

  update(wallet: Wallet, accounts: Connection[], select?: string) {
    const previous = this.providers.get(wallet) ?? [];
    const next = accounts.map((connection) => {
      const existing = previous.find((c) => c.address === connection.address);
      if (!existing) return connection;
      // Extensions can emit a fresh account object when signing closes.
      existing.account = connection.account;
      return existing;
    });
    this.providers.set(wallet, next);
    const requested = next.find((c) => c.address === select);
    if (requested) this.select(requested);
    else if (wallet === this.preferred) {
      // Wallet Standard exposes authorizations, not an ordered selection.
      // Keep an explicit choice while authorized. A new sole account can
      // follow a single-account switch, but never guess between accounts.
      if (!this.active || !next.includes(this.active)) {
        this.active =
          next.length === 1 && previous.length <= 1 ? next[0] : undefined;
        if (previous.length > 1) this.preferred = undefined;
      }
    }
  }

  remove(wallet: Wallet) {
    this.providers.delete(wallet);
    if (this.preferred === wallet) {
      this.preferred = undefined;
      this.active = undefined;
    }
  }

  choices() {
    const choices = new Map<string, Connection>();
    for (const accounts of this.providers.values())
      for (const c of accounts)
        if (!choices.has(c.address)) choices.set(c.address, c);
    if (this.active) choices.set(this.active.address, this.active);
    return [...choices.values()];
  }
}

// Public selection metadata is a hint, never proof of wallet authorization.
export class WalletSession {
  private epoch = 0;
  private attempted = new Set<Wallet>();
  private selection: Selection | undefined;
  constructor(
    private storage: () => Storage,
    private wallets = availableWallets,
  ) {
    try {
      const raw = storage().getItem(WALLET_SESSION_KEY);
      if (!raw || raw.length > 1024) return;
      const value = JSON.parse(raw);
      if (
        value?.version === 1 &&
        typeof value.wallet === "string" &&
        value.wallet.length > 0 &&
        value.wallet.length <= 128 &&
        typeof value.address === "string" &&
        isAddress(value.address)
      )
        this.selection = {
          version: 1,
          wallet: value.wallet,
          address: value.address,
        };
    } catch {
      /* Storage is optional; manual connection remains available. */
    }
  }
  cancel() {
    this.epoch++;
    this.selection = undefined;
  }
  remember(connection?: Connection) {
    this.cancel();
    try {
      if (connection)
        this.storage().setItem(
          WALLET_SESSION_KEY,
          JSON.stringify({
            version: 1,
            wallet: connection.wallet.name,
            address: connection.address,
          }),
        );
      else this.storage().removeItem(WALLET_SESSION_KEY);
    } catch {
      /* Private browsing/storage restrictions must not break connection. */
    }
  }
  async restore(apply: (connection: Connection) => void) {
    const saved = this.selection;
    if (!saved) return;
    const matches = this.wallets().filter((w) => w.name === saved.wallet);
    if (matches.length !== 1) return;
    const wallet = matches[0];
    if (this.attempted.has(wallet)) return;
    this.attempted.add(wallet);
    const epoch = this.epoch;
    try {
      // Already exposed accounts need no connect call. Otherwise request silent
      // authorization only; never retry with an interactive prompt.
      if (!wallet.accounts.some((a) => a.address === saved.address))
        await connect(wallet, { silent: true });
      if (epoch !== this.epoch || !this.wallets().includes(wallet)) return;
      const current = devnetConnections(wallet, wallet.accounts).find(
        (c) => c.address === saved.address,
      );
      if (current) {
        this.cancel();
        apply(current);
      }
    } catch {
      /* Locked/revoked/unsupported wallets remain disconnected. */
    }
  }
}
