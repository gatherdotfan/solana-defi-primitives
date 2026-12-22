import postgres from "postgres";
import { Indexer } from "./worker";
import { scope, transport } from "./evidence";
import { setTimeout as wait } from "node:timers/promises";

const db = postgres({
  max: 2,
  connect_timeout: 3,
  connection: { statement_timeout: 15000 },
});
const [, , command, run] = process.argv;
const index = new Indexer(
  db,
  run,
  transport(process.env.RPC_URL ?? "https://api.devnet.solana.com"),
);
let stop = false;
for (const signal of ["SIGINT", "SIGTERM"])
  process.once(signal, () => {
    stop = true;
  });
async function sweep() {
  console.log(JSON.stringify({ accounts: await index.reconcile(), run }));
}
try {
  switch (command) {
    case "reconcile":
      await sweep();
      break;
    case "promote":
      await index.promote();
      break;
    case "history":
      await index.history();
      break;
    case "watch": {
      let next = 0,
        errors = 0;
      while (!stop) {
        try {
          if (Date.now() >= next) {
            await sweep();
            next = Date.now() + 60000;
            await db`delete from chain.inbox where scope=${scope} and outcome is not null and received<now()-interval '24 hours'`;
          }
          await index.hint().catch(() => console.warn("Delivery deferred."));
          await index.history();
          errors = 0;
        } catch {
          console.warn("Worker read unavailable. Retrying.");
          errors++;
        }
        await wait(5000 * 2 ** Math.min(errors, 5));
      }
      break;
    }
    default:
      throw new Error();
  }
} catch {
  console.error(
    "Index command failed. Check database, generation and devnet availability.",
  );
  process.exitCode = 1;
} finally {
  await db.end();
}
