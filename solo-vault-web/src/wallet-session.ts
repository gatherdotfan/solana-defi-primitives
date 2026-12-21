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
