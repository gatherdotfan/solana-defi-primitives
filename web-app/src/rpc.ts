import {
  address,
  appendTransactionMessageInstructions,
  assertIsFullySignedTransaction,
  blockhash,
  compileTransaction,
  createTransactionMessage,
  getBase64EncodedWireTransaction,
  getSignatureFromTransaction,
  getCompiledTransactionMessageDecoder,
  setTransactionMessageFeePayer,
  setTransactionMessageLifetimeUsingBlockhash,
  setTransactionMessageConfig,
  type Address,
  type Instruction,
  type Transaction,
} from "@solana/kit";
import {
  GENESIS,
  PROGRAM,
  STATE_SIZE,
  decodeState,
  deriveVault,
} from "./vault";

export type Account = {
  owner: string;
  executable: boolean;
  lamports: number;
  data: [string, string];
};
export class UnsuccessfulTransaction extends Error {
  constructor(
    readonly signature: string,
    outcome: "failed" | "expired",
  ) {
    super(
      outcome === "failed"
        ? "Transaction failed on devnet. Review the details before trying again."
        : "Transaction expired without confirmation. Review a new transaction.",
    );
  }
}

export type VerifiedLifetime = { slot: number; hash: string };
type PreparedLifetime = {
  transaction: Transaction;
  lastValidBlockHeight: number;
  lifetime: VerifiedLifetime;
};
const natural = (n: unknown): n is number =>
  Number.isSafeInteger(n) && Number(n) >= 0;
class BrowsingOnly extends Error {
  constructor() {
    super(
      "Browsing only. Independent devnet verification is not configured on this server. Signing is disabled.",
    );
  }
}
const unavailable = () =>
  new Error(
    "Independent devnet verification is unavailable right now. Check again later. Do not repeat a pending payment.",
  );

export class DevnetRpc {
  // A lagging RPC replica must not replace a confirmed result with older data.
  private confirmedSlot = 0;
  private readOptions() {
    return {
      commitment: "confirmed",
      encoding: "base64",
      ...(this.confirmedSlot ? { minContextSlot: this.confirmedSlot } : {}),
    };
  }
  constructor(
    readonly url = "https://api.devnet.solana.com",
    readonly witness?: DevnetRpc,
  ) {}
  private pair(): [DevnetRpc, DevnetRpc] {
    if (!this.witness || this.witness.url === this.url) throw unavailable();
    return [this, this.witness];
  }
  async verifyLifetime(prepared: PreparedLifetime) {
    // Read the token from the actual message, including after wallet return.
    const hash = blockhash(
      getCompiledTransactionMessageDecoder().decode(
        prepared.transaction.messageBytes,
      ).lifetimeToken,
    );
    const { slot } = prepared.lifetime;
    if (hash !== prepared.lifetime.hash)
      throw new Error("Transaction lifetime changed. Review again.");
    if (!natural(slot) || !natural(prepared.lastValidBlockHeight))
      throw unavailable();
    const results = await Promise.all(
      this.pair().map(async (provider) => {
        await provider.assertNetwork();
        const answer = await provider.call<{
          context: { slot: number };
          value: boolean;
        }>("isBlockhashValid", [
          hash,
          { commitment: "confirmed", minContextSlot: slot },
        ]);
        return (
          answer?.value === true &&
          natural(answer.context?.slot) &&
          answer.context.slot >= slot
        );
      }),
    );
    if (!results.every(Boolean))
      throw new Error(
        "The reviewed blockhash could not be verified on devnet. Review again.",
      );
  }
  async verifyVault(vault: Awaited<ReturnType<DevnetRpc["vault"]>>) {
    const [, witness] = this.pair();
    const other = await witness.vault(vault.address);
    if (
      other.bytes.length !== vault.bytes.length ||
      other.bytes.some((b, i) => b !== vault.bytes[i])
    )
      throw new Error(
        "Devnet providers disagree about this vault. Refresh and check its settings again.",
      );
  }
  async call<T>(method: string, params: unknown[] = []): Promise<T> {
    try {
      return await this.request<T>(method, params);
    } catch (error) {
      if (this.url !== "/witness" || error instanceof BrowsingOnly) throw error;
      throw unavailable();
    }
  }
  private async request<T>(method: string, params: unknown[]): Promise<T> {
    for (let attempt = 0; attempt < 4; attempt++) {
      const response = await fetch(this.url, {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }),
        signal: AbortSignal.timeout(30_000),
        redirect: "error",
      }).catch(() => {
        throw new Error(
          "Devnet connection failed or reached its timeout. Check your connection and try again.",
        );
      });
      if (
        response.status === 429 &&
        method !== "sendTransaction" &&
        attempt < 3
      ) {
        await new Promise((resolve) =>
          setTimeout(resolve, 2000 * (attempt + 1)),
        );
        continue;
      }
      if (
        this.url === "/witness" &&
        response.status === 503 &&
        response.headers.get("X-Solo-Verification") === "unconfigured"
      )
        throw new BrowsingOnly();
      if (!response.ok)
        throw new Error(
          `Devnet RPC returned HTTP ${response.status}. Try again later.`,
        );
      const body = await response.json().catch(() => null);
      if (body?.error)
        throw new Error(
          "Devnet could not process this request. Refresh and try again.",
        );
      if (
        body?.jsonrpc !== "2.0" ||
        body.id !== 1 ||
        !Object.hasOwn(body, "result")
      )
        throw new Error("Invalid response from devnet. Try again shortly.");
      return body.result as T;
    }
    throw new Error("Devnet RPC rate limit. Try again later.");
  }
  async assertNetwork() {
    if ((await this.call<string>("getGenesisHash")) !== GENESIS)
      throw new Error("Refusing to transact: RPC is not Solana devnet.");
  }
  async assertDevnet(expected: Address = PROGRAM) {
    await this.assertNetwork();
    const program = await this.account(expected);
    if (!program?.executable)
      throw new Error(
        "Program is not deployed at the configured devnet address.",
      );
  }
  async account(key: Address) {
    return (
      await this.call<{ value: Account | null }>("getAccountInfo", [
        key,
        this.readOptions(),
      ])
    ).value;
  }
  async accounts(keys: Address[]) {
    return (
      await this.call<{ value: (Account | null)[] }>("getMultipleAccounts", [
        keys,
        this.readOptions(),
      ])
    ).value;
  }
  async reserve(size = STATE_SIZE) {
    return safeLamports(
      await this.call<number>("getMinimumBalanceForRentExemption", [size]),
    );
  }
  async vault(key: Address) {
    return this.validateVault(key, await this.account(key));
  }
  async validateVault(key: Address, account: Account | null) {
    if (!account || account.owner !== PROGRAM || account.executable)
      throw new Error("No valid Solo Vault at this address.");
    const bytes = base64Bytes(account.data[0]);
    const state = decodeState(bytes);
    const [canonical, bump] = await deriveVault(state.recipient, state.id);
    if (canonical !== key || state.bump !== bump)
      throw new Error("Vault PDA or bump does not match its stored state.");
    return {
      ...state,
      address: key,
      balance: safeLamports(account.lamports),
      bytes,
    };
  }
  async myVaults(wallet: Address) {
    await this.assertDevnet();
    const groups = await Promise.all(
      [42, 74, 10].map((offset) =>
        this.call<{ pubkey: string; account: Account }[]>(
          "getProgramAccounts",
          [
            PROGRAM,
            {
              encoding: "base64",
              commitment: "confirmed",
              filters: [
                { dataSize: STATE_SIZE },
                { memcmp: { offset, bytes: wallet } },
              ],
            },
          ],
        ),
      ),
    );
    const unique = new Map(groups.flat().map((row) => [row.pubkey, row]));
    const vaults = await Promise.all(
      [...unique.values()].map((row) =>
        this.validateVault(publicAddress(row.pubkey), row.account),
      ),
    );
    if (
      vaults.some(
        (v) =>
          v.primary !== wallet && v.backup !== wallet && v.recipient !== wallet,
      )
    )
      throw new Error("RPC returned a vault unrelated to the selected wallet.");
    return vaults.sort((a, b) => a.address.localeCompare(b.address));
  }
  async prepare(
    payer: Address,
    instructions: Instruction[],
    version: 0 | 1 = 0,
    program: Address = PROGRAM,
  ) {
    // A standalone client may prepare unsigned simulations. The browser always
    // uses the fixed public witness for the lifetime, never a fallback provider.
    const source = this.witness ?? this;
    if (this.witness) {
      this.pair();
      await source.assertNetwork();
    }
    await this.assertDevnet(program);
    const { context, value } = await source.call<{
      context: { slot: number };
      value: { blockhash: string; lastValidBlockHeight: number };
    }>("getLatestBlockhash", [{ commitment: "confirmed" }]);
    if (
      !natural(context?.slot) ||
      !Number.isSafeInteger(value?.lastValidBlockHeight) ||
      value.lastValidBlockHeight < 0
    )
      throw new Error(
        "Devnet returned an invalid transaction lifetime. Review again.",
      );
    const message = appendTransactionMessageInstructions(
      instructions,
      setTransactionMessageLifetimeUsingBlockhash(
        {
          blockhash: blockhash(value.blockhash),
          lastValidBlockHeight: BigInt(value.lastValidBlockHeight),
        },
        setTransactionMessageFeePayer(
          payer,
          createTransactionMessage({ version }),
        ),
      ),
    );
    // v1 limits are measured, then buffered for state changes between simulation and execution.
    let transaction: Transaction;
    if (message.version === 1) {
      const v1 = { ...message, version: 1 as const };
      const provisional = compileTransaction(
        setTransactionMessageConfig(
          {
            computeUnitLimit: 1_400_000,
            loadedAccountsDataSizeLimit: 67_108_864,
            priorityFeeLamports: 1000n,
          },
          v1,
        ),
      );
      const estimate = await this.simulate(provisional, false);
      if (estimate.err !== null)
        throw new Error(
          "Simulation failed: Check the account, amount and network costs. Nothing was sent.",
        );
      if (!estimate.unitsConsumed || !estimate.loadedAccountsDataSize)
        throw new Error("RPC did not return resource estimates.");
      transaction = compileTransaction(
        setTransactionMessageConfig(
          {
            computeUnitLimit: Math.min(
              1_400_000,
              Math.ceil(estimate.unitsConsumed * 1.2) + 1000,
            ),
            loadedAccountsDataSizeLimit: Math.min(
              67_108_864,
              estimate.loadedAccountsDataSize + 4096,
            ),
            priorityFeeLamports: 1000n,
          },
          v1,
        ),
      );
    } else transaction = compileTransaction(message);
    return {
      transaction,
      lastValidBlockHeight: value.lastValidBlockHeight,
      lifetime: { slot: context.slot, hash: value.blockhash },
    };
  }
  async simulate(transaction: Transaction, sigVerify = true) {
    return (
      await this.call<{ value: Simulation }>("simulateTransaction", [
        getBase64EncodedWireTransaction(transaction),
        { encoding: "base64", commitment: "confirmed", sigVerify },
      ])
    ).value;
  }
  async transactionStatus(
    signature: string,
    lastValidBlockHeight: number,
    lifetime?: VerifiedLifetime,
  ): Promise<"confirmed" | "failed" | "pending" | "expired"> {
    const providers = this.pair();
    const invalid = () =>
      new Error(
        "Devnet could not verify the transaction status. Check again before retrying.",
      );
    const lookup = async (provider: DevnetRpc, floor = 0) => {
      const result = await provider.call<{
        context: { slot: number };
        value: ({
          err: unknown;
          confirmationStatus: string;
          slot: number;
        } | null)[];
      }>("getSignatureStatuses", [
        [signature],
        { searchTransactionHistory: true },
      ]);
      if (
        !natural(result?.context?.slot) ||
        result.context.slot < floor ||
        !Array.isArray(result.value) ||
        result.value.length !== 1
      )
        throw invalid();
      const status = result.value[0];
      if (status === null) return null;
      if (
        !status ||
        !["processed", "confirmed", "finalized"].includes(
          status.confirmationStatus,
        ) ||
        !natural(status.slot) ||
        status.slot > result.context.slot ||
        !(
          status.err === null ||
          (typeof status.err === "string" && status.err.length > 0) ||
          (typeof status.err === "object" &&
            !Array.isArray(status.err) &&
            Object.keys(status.err).length === 1)
        )
      )
        throw invalid();
      return status;
    };
    await Promise.all(providers.map((p) => p.assertNetwork()));
    const statuses = await Promise.all(providers.map((p) => lookup(p)));
    const [a, b] = statuses;
    if (a || b) {
      if (
        !a ||
        !b ||
        a.confirmationStatus !== "finalized" ||
        b.confirmationStatus !== "finalized" ||
        a.slot !== b.slot ||
        (lifetime !== undefined && a.slot < lifetime.slot) ||
        JSON.stringify(a.err) !== JSON.stringify(b.err)
      )
        return "pending";
      if (a.err !== null) return "failed";
      this.confirmedSlot = Math.max(this.confirmedSlot, a.slot);
      return "confirmed";
    }
    // Old records have a single-provider expiry. Absence cannot clear them.
    if (!lifetime || !natural(lifetime.slot) || !natural(lastValidBlockHeight))
      return "pending";
    const { slot: blockhashSlot, hash } = lifetime;
    const expired = await Promise.all(
      providers.map(async (p) => {
        const bank = await p.call<{
          absoluteSlot: number;
          blockHeight: number;
        }>("getEpochInfo", [{ commitment: "finalized" }]);
        if (!natural(bank?.absoluteSlot) || !natural(bank.blockHeight))
          throw invalid();
        if (
          bank.blockHeight <= lastValidBlockHeight ||
          bank.absoluteSlot <= blockhashSlot
        )
          return false;
        const first = await p.call<number>("getFirstAvailableBlock");
        if (!natural(first) || first > blockhashSlot) return false;
        // A height alone is not evidence that the actual signed hash has expired.
        const validity = await p.call<{
          context: { slot: number };
          value: boolean;
        }>("isBlockhashValid", [
          blockhash(hash),
          { commitment: "finalized", minContextSlot: bank.absoluteSlot },
        ]);
        if (
          validity?.value !== false ||
          !natural(validity.context?.slot) ||
          validity.context.slot < bank.absoluteSlot
        )
          return false;
        return (await lookup(p, validity.context.slot)) === null;
      }),
    );
    return expired.every(Boolean) ? "expired" : "pending";
  }
  async send(
    transaction: Transaction,
    lastValidBlockHeight: number,
    beforeBroadcast?: (signature: string) => void,
    onSubmitted?: () => void,
    lifetime?: VerifiedLifetime,
    beforeSubmit?: () => void,
  ) {
    assertIsFullySignedTransaction(transaction);
    const signature = getSignatureFromTransaction(transaction);
    this.pair();
    // Even signed simulation discloses broadcastable bytes. Persist first.
    beforeBroadcast?.(signature);
    try {
      const sim = await this.simulate(transaction);
      if (sim.err !== null) throw new Error("Signed simulation failed.");
      beforeSubmit?.();
      const returned = await this.call<string>("sendTransaction", [
        getBase64EncodedWireTransaction(transaction),
        {
          encoding: "base64",
          skipPreflight: false,
          preflightCommitment: "confirmed",
          maxRetries: 3,
        },
      ]);
      if (returned !== signature)
        throw new Error("RPC returned an unexpected signature.");
    } catch {
      throw new Error(
        `Submission could not be confirmed. Check transaction ${signature} before retrying.`,
      );
    }
    onSubmitted?.();
    try {
      for (let n = 0; n < 60; n++) {
        await new Promise((resolve) => setTimeout(resolve, 2000));
        const outcome = await this.transactionStatus(
          signature,
          lastValidBlockHeight,
          lifetime,
        );
        if (outcome === "confirmed") return signature;
        if (outcome !== "pending")
          throw new UnsuccessfulTransaction(signature, outcome);
      }
      throw new Error("Confirmation timed out.");
    } catch (error) {
      if (error instanceof UnsuccessfulTransaction) throw error;
      throw new Error(
        `Transaction ${signature}: Check its status before creating another transaction.`,
      );
    }
  }
}
export type Simulation = {
  fee?: number | null;
  err: unknown;
  logs: string[] | null;
  unitsConsumed?: number;
  loadedAccountsDataSize?: number;
};
export function safeLamports(value: number): bigint {
  if (!Number.isSafeInteger(value) || value < 0)
    throw new Error("RPC lamport value exceeds safe JSON precision.");
  return BigInt(value);
}
export function base64Bytes(value: string) {
  return Uint8Array.from(atob(value), (c) => c.charCodeAt(0));
}
export const publicAddress = (value: string) => address(value.trim());
