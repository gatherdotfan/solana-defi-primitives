import type { Sql } from "postgres";
import { createHash } from "node:crypto";
import { isAddress } from "@solana/kit";
import { LOAN, phases } from "../../src/loan-wire";
import { PROGRAM, SYSTEM } from "../../src/vault";
import { scope } from "./evidence";

export class InvalidQuery extends Error {}
function requireValid(value: unknown): asserts value {
  if (!value) throw new InvalidQuery();
}
function parse(url: URL) {
  const endpoint = url.pathname.slice("/api/index/".length);
  const allowed: Record<string, string[]> = {
    status: [],
    invitations: ["wallet"],
    loans: [
      "wallet",
      "view",
      "sort",
      "principal",
      "collateral",
      "status",
      "role",
      "by",
    ],
    vaults: ["wallet", "role"],
    notifications: ["wallet"],
    history: ["address"],
  };
  requireValid(Object.hasOwn(allowed, endpoint) && url.search.length <= 1600);
  const q = Object.fromEntries(url.searchParams);
  requireValid(Object.keys(q).length === url.searchParams.size);
  for (const [key, value] of Object.entries(q))
    requireValid(
      value && [...allowed[endpoint], "limit", "cursor"].includes(key),
    );
  const {
    view = "public",
    wallet = "",
    address = "",
    principal,
    collateral,
    status,
    role,
    by,
    sort = view === "mine" ? "current" : "soonest",
    limit = "12",
    cursor,
  } = q;
  requireValid(/^(?:[1-9]|1[0-9]|20)$/.test(limit));
  requireValid(["public", "mine", "offers"].includes(view));
  if (
    wallet ||
    view !== "public" ||
    ["vaults", "notifications", "invitations"].includes(endpoint)
  )
    requireValid(isAddress(wallet) && wallet !== SYSTEM);
  if (endpoint === "history") requireValid(isAddress(address));
  requireValid(
    (view === "mine"
      ? ["current", "recent", "status"]
      : ["soonest", "latest"]
    ).includes(sort),
  );
  for (const a of [principal, collateral])
    requireValid(!a || ["SOL", "USDC"].includes(a));
  requireValid(!by || /^\d{1,12}$/.test(by));
  requireValid(
    !status ||
      [...phases, "Offer expired", "Past due", "Delivery pending"].includes(
        status,
      ),
  );
  requireValid(
    !role ||
      (endpoint === "vaults"
        ? ["primary", "backup", "recipient"]
        : view === "mine"
          ? ["borrower", "lender"]
          : []
      ).includes(role),
  );
  url.searchParams.delete("cursor");
  url.searchParams.sort();
  const filter = createHash("sha256")
    .update(url.pathname + url.search)
    .digest("hex");
  return {
    endpoint,
    view,
    wallet,
    address,
    principal,
    collateral,
    status,
    role,
    by,
    sort,
    limit: Number(limit),
    cursor,
    filter,
  };
}
function unpack(cursor: string, filter: string, generation: string) {
  try {
    const c = JSON.parse(Buffer.from(cursor, "base64url").toString());
    requireValid(
      c.filter === filter &&
        c.generation === generation &&
        typeof c.group === "string" &&
        c.group.length < 30 &&
        typeof c.key === "string" &&
        c.key.length <= 48,
    );
    for (const n of [c.max, c.time])
      requireValid(
        typeof n === "string" &&
          /^-?\d{1,19}$/.test(n) &&
          BigInt(n) >= -9223372036854775807n &&
          BigInt(n) <= 9223372036854775807n,
      );
    return c as {
      max: string;

      group: string;
      time: string;
      key: string;
    };
  } catch {
    throw new InvalidQuery();
  }
}
export async function readIndex(db: Sql, url: URL) {
  const {
    endpoint,
    view,
    wallet,
    address,
    principal,
    collateral,
    status,
    role,
    by,
    sort,
    limit,
    cursor,
    filter,
  } = parse(url);
  return db.begin("isolation level repeatable read read only", async (sql) => {
    const [run] =
      await sql`select generation,checkpoint,clock,reserve,synced,progress,
 greatest(0,extract(epoch from now())::bigint-clock) as lag_seconds,
 degraded or abs(extract(epoch from now())-clock)>180 or synced<now()-interval '2 minutes' as stale from chain.runs where scope=${scope} and active`;
    if (!run?.synced) throw new Error("Index offline");
    const { generation } = run;
    const { progress, ...state } = run;
    const meta = {
      ...state,
      ...progress,
      finality: "finalized",
      stale: Boolean(run.stale),
      scope,
    };
    if (endpoint === "status") return { meta, rows: [] };
    const after = cursor ? unpack(cursor, filter, generation) : null;
    const history = endpoint === "history";
    const max =
      after?.max ??
      (
        await sql`select coalesce(max(seq),0) as high from ${history ? sql`chain.events` : sql`chain.accounts`}`
      )[0].high;
    const now = run.clock;
    const invite = sql`program=${LOAN} and phase='Open' and invited=${wallet} and deadline>${now} and borrower<>${wallet}`;
    const count =
      wallet && (endpoint === "loans" || endpoint === "invitations")
        ? (
            await sql`select count(*)::int as n,min(deadline) as expires from chain.accounts where generation=${generation} and ${invite}`
          )[0]
        : null;
    if (endpoint === "invitations")
      return { meta, rows: [], invitations: count!.n, expires: count!.expires };
    const phase = sql`case when phase='Open' and deadline<=${now} then 'Offer expired' when phase='Active' and maturity<=${now} then 'Past due' when pending>0 then 'Delivery pending' else phase end`;
    const condition =
      endpoint === "vaults"
        ? sql`program=${PROGRAM} and ${role === "primary" ? sql`authority=${wallet}` : role === "backup" ? sql`backup=${wallet}` : role === "recipient" ? sql`recipient=${wallet}` : sql`(authority=${wallet} or backup=${wallet} or recipient=${wallet})`}`
        : history
          ? sql`address=${address}`
          : endpoint === "notifications"
            ? sql`program=${LOAN} and (borrower=${wallet} or lender=${wallet} or payer=${wallet} or (${invite}))`
            : sql`program=${LOAN} and ${view === "offers" ? invite : view === "public" ? sql`phase='Open' and deadline>${now} and invited=${SYSTEM}` : role === "borrower" ? sql`borrower=${wallet}` : role === "lender" ? sql`lender=${wallet}` : sql`(borrower=${wallet} or lender=${wallet})`}
 ${principal ? sql`and principal=${principal}` : sql``} ${collateral ? sql`and collateral=${collateral}` : sql``}
 ${by ? sql`and (case when phase='Active' then maturity else deadline end)<=${by}` : sql``}
 ${status ? sql`and (${phase})=${status}` : sql``}`;
    const notices = endpoint === "notifications";
    const labels = sql`array_remove(array[
 case when ${invite} then 'Offer for you' end,
 case when (borrower=${wallet} or lender=${wallet}) and phase='Active' then 'Funded' end,
 case when borrower=${wallet} and phase='Open' and deadline<=${now} then 'Unfunded offer expired' end,
 case when lender=${wallet} and phase='Active' and maturity<=${now} then 'Collateral claim ready' end,
 case when borrower=${wallet} and phase='Active' and maturity<=${now} then 'Repayment window closed' end,
 case when (borrower=${wallet} or lender=${wallet}) and phase not in ('Open','Active') then phase end,
 case when payer=${wallet} and refund>0 then 'Rent refund available' end,
 case when lender=${wallet} and pending>0 then 'USDC delivery pending' end
 ],null)`;
    const rank =
      sort === "status"
        ? phase
        : sort === "recent"
          ? sql`case when ended>0 then '0' else '1' end`
          : sort === "current"
            ? sql`case when (${phase}) in ('Active','Open') then '0' when ended=0 or pending>0 then '1' else '2' end`
            : sql`'0'::text`;
    const timing =
      endpoint === "vaults"
        ? sql`0::bigint`
        : sort === "soonest"
          ? sql`deadline`
          : sort === "latest"
            ? sql`-deadline`
            : sql`case when ended>0 then -ended else coalesce(nullif(maturity,0),deadline,0) end`;
    if (history && after) requireValid(/^\d{1,18}$/.test(after.key));
    const fields = notices
      ? sql`address,slot,origin,${labels} as labels,'0'::text as grp,-seq as stamp,address as k`
      : sql`address,program,data,lamports,slot,${rank} as grp,${timing} as stamp,address as k`;
    const page = history
      ? await sql`select signature,slot,occurred,kind,amount,ix,'0' as grp,-slot as stamp,seq::text as k from chain.events
 where generation=${generation} and address=${address} and seq<=${max}
 ${after ? sql`and (slot,seq)<(-${after.time}::bigint,${after.key}::bigint)` : sql``}
 order by slot desc,seq desc limit ${limit + 1}`
      : await sql`select * from (select ${fields} from chain.accounts
 where generation=${generation} and seq<=${max} and ${condition}) page
 where ${notices ? sql`cardinality(labels)>0` : sql`true`}
 ${after ? sql`and (grp collate "C",stamp,k collate "C")>(${after.group},${after.time}::bigint,${after.key})` : sql``}
 order by grp collate "C",stamp,k collate "C" limit ${limit + 1}`;
    const last = page[limit - 1];
    const next =
      page.length > limit
        ? Buffer.from(
            JSON.stringify({
              filter,
              generation,
              max,
              group: last.grp,
              time: String(last.stamp),
              key: last.k,
            }),
          ).toString("base64url")
        : null;
    const archive = history
      ? (
          await sql`select program,origin,origin_slot,terms,terms_slot,scanned,gap,errors from chain.accounts where generation=${generation} and address=${address}`
        )[0]
      : null;
    return {
      meta: { ...meta, clock: now },
      invitations: count?.n,
      expires: count?.expires,
      archive,
      next,
      rows: page.slice(0, limit).map(({ grp, stamp, k, ...row }) => row),
    };
  });
}
