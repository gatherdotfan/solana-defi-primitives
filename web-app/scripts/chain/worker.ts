import type { Sql, ISql } from "postgres";
import { signature } from "@solana/kit";
import {
  clock,
  scope,
  creation,
  instructions,
  project,
  finalized,
  validSlot,
  type Call,
  type Projection,
  type Evidence,
  type Event,
} from "./evidence";
import type { Account } from "../../src/rpc";
import { GENESIS, PROGRAM } from "../../src/vault";
import { check, LOAN } from "../../src/loan-wire";

type Context<T> = { context: { slot: number }; value: T };
async function batch(call: Call, keys: string[], minContextSlot: number) {
  check(keys.length > 0 && keys.length <= 100);
  const r = await call<Context<Account[]>>("getMultipleAccounts", [
    keys,
    { ...finalized, encoding: "base64", minContextSlot },
  ]);
  check(r.value.length === keys.length);
  return { slot: validSlot(r.context.slot, minContextSlot), accounts: r.value };
}
async function store(sql: ISql, generation: string, rows: Projection[]) {
  for (let i = 0; i < rows.length; i += 200) {
    const chunk = rows.slice(i, i + 200).map((r) => ({ ...r, generation }));
    await sql`insert into chain.accounts as a ${sql(chunk)} on conflict (generation,program,address) do update set
 slot=excluded.slot, data=excluded.data, lamports=excluded.lamports,lender=excluded.lender,
 phase=excluded.phase,deadline=coalesce(a.deadline,excluded.deadline),invited=coalesce(a.invited,excluded.invited),
 maturity=excluded.maturity, ended=excluded.ended, refund=excluded.refund,pending=excluded.pending,
 terms=coalesce(a.terms,excluded.terms),terms_slot=coalesce(a.terms_slot,excluded.terms_slot),
 next_scan=case when a.data<>excluded.data or a.lamports<>excluded.lamports then now() else a.next_scan end
 where excluded.slot>=a.slot`;
  }
}
async function record(
  sql: ISql,
  generation: string,
  event: Event,
  row: Projection,
) {
  const origin = creation(event, row);
  const { bytes, accounts, transfer, ...entry } = event;
  await sql`insert into chain.events ${sql({ ...entry, generation })} on conflict do nothing`;
  if (origin) {
    await sql`update chain.accounts set origin=${entry.signature},origin_slot=${entry.slot},
 terms=coalesce(terms,${origin.terms}), terms_slot=case when terms is null and ${origin.terms}::text is not null then ${entry.slot} else terms_slot end,
 deadline=coalesce(deadline,${origin.terms ? bytes.readBigInt64LE(35).toString() : null}::bigint)
 where generation=${generation} and program=${row.program} and address=${row.address}`;
  }
}
export class Indexer {
  constructor(
    readonly db: Sql,
    readonly run: string,
    readonly call: Call,
  ) {
    check(/^[a-z0-9_-]{1,48}$/.test(run));
  }
  async guard() {
    check((await this.call("getGenesisHash")) === GENESIS);
  }
  async reconcile() {
    const { db, run, call } = this;
    await db`insert into chain.runs(generation,scope) values(${run},${scope}) on conflict do nothing`;
    try {
      await this.guard();
      const [state] =
        await db`select checkpoint from chain.runs where generation=${run} and scope=${scope}`;
      const {
        slot,
        accounts: [vault, loan, c],
      } = await batch(
        call,
        [PROGRAM, LOAN, clock],
        Number(state.checkpoint ?? 0),
      );
      check(
        vault?.executable === true &&
          loan?.executable === true &&
          c.owner === "Sysvar1111111111111111111111111111111111111" &&
          c.data[1] === "base64" &&
          !c.executable,
      );
      const bytes = Buffer.from(c.data[0], "base64");
      check(bytes.length === 40);
      const now = bytes.readBigInt64LE(32);
      const reserve = await call<number>("getMinimumBalanceForRentExemption", [
        115,
        finalized,
      ]);
      check(Number.isSafeInteger(reserve) && reserve > 0 && now > 0);
      const rows = new Map<string, Projection>();
      // Scan the live layout first so a simultaneous settlement is also seen as a receipt.
      let floor = slot;
      for (const [owner, size] of [
        [LOAN, 224],
        [LOAN, 144],
        [PROGRAM, 115],
      ] as const) {
        const r = await call<Context<{ pubkey: string; account: Account }[]>>(
          "getProgramAccounts",
          [
            owner,
            {
              ...finalized,
              withContext: true,
              minContextSlot: floor,
              encoding: "base64",
              filters: [{ dataSize: size }],
            },
          ],
        );
        floor = validSlot(r.context.slot, floor);
        check(Array.isArray(r.value) && r.value.length <= 5000);
        for (const { pubkey, account } of r.value) {
          check(Buffer.from(account.data[0], "base64").length === size);
          const row = await project(pubkey, owner, account, floor);
          const old = rows.get(pubkey);
          check(!old || (old.phase && old.terms && size === 144));
          if (old) {
            row.terms = old.terms;
            row.terms_slot = old.terms_slot;
            row.deadline = old.deadline;
          }
          rows.set(pubkey, row);
        }
      }
      await db.begin(async (sql) => {
        const [current] =
          await sql`select checkpoint from chain.runs where generation=${run} for update`;
        check(Number(current.checkpoint) <= slot);
        // Both programs retain their accounts, even after settlement. Never erase on a partial response.
        const missing =
          await sql`select 1 from chain.accounts where generation=${run} and slot<=${slot} and not(address=any(${[...rows.keys()]}::text[])) limit 1`;
        check(!missing.length);
        await store(sql, run, [...rows.values()]);
        await sql`update chain.runs set checkpoint=${slot},clock=${String(now)},reserve=${reserve},synced=now(),degraded=false,
        progress=(select jsonb_build_object('total',count(*),'scanned',count(*) filter(where scanned),
          'gaps',count(*) filter(where gap or scanned and origin is null),
          'retrying',count(*) filter(where errors>0)) from chain.accounts where generation=${run})
        || (select jsonb_build_object('queued',count(*) filter(where outcome is null),
          'unresolved',count(*) filter(where outcome='unresolved')) from chain.inbox where scope=${scope})
        where generation=${run}`;
      });
      return rows.size;
    } catch (e) {
      await db`update chain.runs set degraded=true where generation=${run} and scope=${scope}`;
      throw e;
    }
  }
  async promote() {
    const { db, run } = this;
    await db.begin(async (sql) => {
      await sql`select pg_advisory_xact_lock(601184)`;
      await sql`select generation from chain.runs where active and scope=${scope} for update`;
      const [candidate] =
        await sql`select checkpoint from chain.runs where generation=${run} and scope=${scope} and not degraded and synced>now()-interval '2 minutes' for update`;
      check(candidate);
      const [loss] =
        await sql`select 1 from chain.accounts a join chain.runs r using(generation)
 left join chain.accounts b on b.generation=${run} and a.program=b.program and a.address=b.address
 where r.active and r.scope=${scope} and (b.slot is null or b.slot<a.slot or (a.terms is not null and b.terms is null)) limit 1`;
      check(!loss);
      // A replacement may lack archived transactions the provider has pruned.
      // Carry verified history forward within the very same chain/program/decoder scope.
      await sql`insert into chain.events(generation,program,address,signature,ix,slot,occurred,kind,amount)
      select ${run},program,address,signature,ix,slot,occurred,kind,amount from chain.events join chain.runs using(generation)
      where active and scope=${scope} and generation<>${run} on conflict do nothing`;
      await sql`update chain.accounts b set origin=a.origin,origin_slot=a.origin_slot
        from chain.accounts a join chain.runs r using(generation)
        where r.active and r.scope=${scope} and b.generation=${run} and b.address=a.address and b.program=a.program and b.origin is null and a.origin is not null`;
      await sql`update chain.runs set active=false where active and scope=${scope}`;
      await sql`update chain.runs set active=true where generation=${run}`;
    });
  }
  private transaction(sig: string) {
    return this.call<Evidence | null>("getTransaction", [
      signature(sig),
      { ...finalized, encoding: "json", maxSupportedTransactionVersion: 1 },
    ]);
  }
  async hint() {
    const { db, run, call } = this;
    const [item] =
      await db`select signature from chain.inbox where scope=${scope} and retry<=now() and outcome is null
 and exists(select from chain.runs where active and generation=${run} and scope=${scope})
 order by retry,signature limit 1`;
    if (!item) return false;
    const sig = item.signature;
    try {
      await this.guard();
      const tx = await this.transaction(sig);
      check(tx);
      const events = instructions(sig, tx).filter((e) => !e.transfer);
      const keys = [...new Set(events.map((e) => e.address))];
      const rows: Projection[] = [];
      if (keys.length) {
        const { slot, accounts } = await batch(call, keys, tx.slot);
        for (const [i, key] of keys.entries()) {
          rows.push(
            await project(
              key,
              events.find((e) => e.address === key)!.program,
              accounts[i],
              slot,
            ),
          );
        }
      }
      await db.begin(async (sql) => {
        const [active] =
          await sql`select 1 from chain.runs where active and generation=${run} and scope=${scope} for share`;
        check(active);
        await store(sql, run, rows);
        for (const event of events)
          await record(
            sql,
            run,
            event,
            rows.find(
              (r) => r.address === event.address && r.program === event.program,
            )!,
          );
        await sql`update chain.inbox set outcome=${events.length ? "verified" : tx.meta.err === null ? "unrelated" : "failed"} where scope=${scope} and signature=${sig}`;
      });
      return true;
    } catch (e) {
      await db`update chain.inbox set attempts=attempts+1,retry=now()+least(900,5*power(2,least(attempts,8)))*interval '1 second',
 outcome=case when attempts>=15 then 'unresolved' end where scope=${scope} and signature=${sig} and outcome is null`;
      throw e;
    }
  }
  // Freeze the new head while walking back to the last committed head. Commit a page and its cursor together.
  async history() {
    const { db, run, call } = this;
    const [a] =
      await db`select a.* from chain.accounts a join chain.runs r using(generation) where generation=${run} and r.scope=${scope} and next_scan<=now() order by next_scan,seq limit 1`;
    if (!a) return false;
    try {
      await this.guard();
      const page = await call<
        { signature: string; slot: number; err: unknown }[]
      >("getSignaturesForAddress", [
        a.address,
        {
          ...finalized,
          limit: 5,
          minContextSlot: Number(a.slot),
          before: a.before_sig ?? undefined,
        },
      ]);
      check(Array.isArray(page) && page.length <= 5);
      if (!page.length && a.head_sig && !a.before_sig)
        throw new Error("Missing signature page");
      check(
        new Set(page.map((p) => signature(p.signature))).size === page.length,
      );
      const stop = page.findIndex((p) => p.signature === a.head_sig);
      const work = stop === -1 ? page : page.slice(0, stop);
      const events: Event[] = [];
      let gap = false;
      for (const p of work) {
        signature(p.signature);
        if (p.err !== null) {
          check(p.err !== undefined);
          continue;
        }
        const tx = await this.transaction(p.signature);
        if (!tx) {
          if (a.errors < 3) throw new Error("History not yet available");
          gap = true;
          continue;
        }
        check(tx.slot === p.slot && tx.meta.err === null);
        const matching = instructions(p.signature, tx).filter(
          (e) => e.address === a.address && e.program === a.program,
        );
        if (!matching.length) gap = true;
        events.push(...matching);
      }
      const done = stop !== -1 || page.length < 5;
      const next = done ? null : page.at(-1)!.signature;
      check(!next || next !== a.before_sig);
      const head = a.collecting ?? page[0]?.signature ?? a.head_sig;
      await db.begin(async (sql) => {
        await sql`select generation from chain.runs where generation=${run} for share`;
        const [current] =
          await sql`select * from chain.accounts where seq=${a.seq} for update`;
        check(
          current.before_sig === a.before_sig &&
            current.head_sig === a.head_sig,
        );
        for (const event of events)
          await record(sql, run, event, current as Projection);
        await sql`update chain.accounts set before_sig=${next},collecting=${done ? null : head},head_sig=${done ? head : a.head_sig},
 scanned=${done},gap=gap or ${gap || (done && !!a.head_sig && stop === -1)},errors=0,
 next_scan=now()+${done ? 900 : 1}*interval '1 second' where seq=${a.seq}`;
      });
      return true;
    } catch (e) {
      await db`update chain.accounts set next_scan=now()+least(900,10*power(2,least(errors,7)))*interval '1 second',errors=errors+1 where seq=${a.seq}`;
      throw e;
    }
  }
}
