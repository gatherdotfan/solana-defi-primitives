import { PENDING_KEY } from "./pending";

export async function withTransactionLock<T>(
  locks: Pick<LockManager, "request"> | undefined,
  work: () => Promise<T>,
): Promise<T> {
  if (!locks)
    throw new Error(
      "This browser cannot safely coordinate transactions across tabs. Use an up-to-date browser on HTTPS or localhost.",
    );
  return locks.request(
    `${PENDING_KEY}:lock`,
    { mode: "exclusive", ifAvailable: true },
    async (lock) => {
      if (!lock)
        throw new Error(
          "Another tab is reviewing or submitting a transaction. Finish it there first.",
        );
      return work();
    },
  );
}
