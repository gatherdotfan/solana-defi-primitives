import postgres from "postgres";
import { indexHandler } from "./http";
// @ts-expect-error The portable server is standalone JavaScript.
import { start } from "../../server/index.mjs";
const reader = postgres({
  max: 6,
  connect_timeout: 2,
  idle_timeout: 15,
  connection: { statement_timeout: 1500 },
});
const secret = process.env.INDEX_HOOK_AUTH,
  user = process.env.INDEX_HOOK_USER;
if (!!secret !== !!user)
  throw new Error("Configure both hook settings or neither");
const hook =
  secret && user
    ? {
        secret,
        db: postgres({
          user,
          password: process.env.INDEX_HOOK_PASSWORD ?? "",
          max: 3,
          connect_timeout: 1,
          idle_timeout: 15,
          connection: { statement_timeout: 600 },
        }),
      }
    : undefined;
if (!process.env.PORT) throw new Error("Set a dedicated PORT");
start(indexHandler(reader, hook));
for (const signal of ["SIGINT", "SIGTERM"])
  process.once(signal, () => {
    void reader.end();
    void hook?.db.end();
  });
