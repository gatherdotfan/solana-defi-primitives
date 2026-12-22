import {
  address,
  appendTransactionMessageInstructions,
  assertIsFullySignedTransaction,
  blockhash,
  compileTransaction,
  createTransactionMessage,
  getBase64EncodedWireTransaction,
  getSignatureFromTransaction,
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
  constructor(readonly url = "https://api.devnet.solana.com") {}
  async call<T>(method: string, params: unknown[] = []): Promise<T> {
    for (let attempt = 0; attempt < 4; attempt++) {
      const response = await fetch(this.url, {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }),
        signal: AbortSignal.timeout(30_000),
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
    await this.assertDevnet(program);
    const { value } = await this.call<{
      value: { blockhash: string; lastValidBlockHeight: number };
    }>("getLatestBlockhash", [{ commitment: "confirmed" }]);
    if (
      !Number.isSafeInteger(value.lastValidBlockHeight) ||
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
    return { transaction, lastValidBlockHeight: value.lastValidBlockHeight };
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
  ): Promise<"confirmed" | "failed" | "pending" | "expired"> {
    const invalid = () =>
      new Error(
        "Devnet could not verify the transaction status. Check again before retrying.",
      );
    const lookup = async () => {
      const result = await this.call<{
        value: ({
          err: unknown;
          confirmationStatus: string;
          slot?: number;
        } | null)[];
      }>("getSignatureStatuses", [
        [signature],
        { searchTransactionHistory: true },
      ]);
      if (!Array.isArray(result?.value) || result.value.length !== 1)
        throw invalid();
      const status = result.value[0];
      // Only an explicit null means history has no entry. Malformed replies
      // must never clear a pending record or authorize another submission.
      if (status === null) return "absent";
      if (
        !status ||
        !["processed", "confirmed", "finalized"].includes(
          status.confirmationStatus,
        ) ||
        (status.slot !== undefined &&
          (!Number.isSafeInteger(status.slot) || status.slot < 0)) ||
        (status.err !== null &&
          typeof status.err !== "string" &&
          typeof status.err !== "object")
      )
        throw invalid();
      if (status.confirmationStatus === "processed") return "pending";
      if (status.err !== null) {
        if (Array.isArray(status.err) || !Object.keys(status.err).length)
          throw invalid();
        return "failed";
      }
      if (status.slot !== undefined)
        this.confirmedSlot = Math.max(this.confirmedSlot, status.slot);
      return "confirmed";
    };
    const first = await lookup();
    if (first !== "absent") return first;
    const height = await this.call<number>("getBlockHeight", [
      { commitment: "finalized" },
    ]);
    if (!Number.isSafeInteger(height) || height < 0) throw invalid();
    if (height <= lastValidBlockHeight) return "pending";
    // Recheck history after finalized height passes expiry.
    const final = await lookup();
    return final === "absent" ? "expired" : final;
  }
  async send(
    transaction: Transaction,
    lastValidBlockHeight: number,
    beforeBroadcast?: (signature: string) => void,
    onSubmitted?: () => void,
  ) {
    assertIsFullySignedTransaction(transaction);
    const signature = getSignatureFromTransaction(transaction);
    const sim = await this.simulate(transaction);
    if (sim.err !== null)
      throw new Error(
        "Simulation rejected the signed transaction. Nothing was sent. Check the latest details and review again.",
      );
    beforeBroadcast?.(signature);
    try {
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
        await new Promise((resolve) => setTimeout(resolve, 1500));
        const outcome = await this.transactionStatus(
          signature,
          lastValidBlockHeight,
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
