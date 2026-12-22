import { address, signature } from "@solana/kit";
import { base64Bytes, type DevnetRpc } from "./rpc";
import { LOAN, check, creationTerms, decodeLoan, type Loan } from "./loan-wire";
import { GENESIS, PROGRAM, SYSTEM, explorer } from "./vault";
import { short, sol } from "./display";

type Meta = {
  clock: string;
  reserve: string;
  synced: string;
  stale: boolean;
  checkpoint: string;
  finality: string;
  scope: string;
  total: number;
  scanned: number;
  gaps: number;
  retrying: number;
};
type Page<T> = {
  meta: Meta;
  rows: T[];
  next?: string;
  invitations?: number;
  expires?: string;
  archive?: {
    program: string;
    origin?: string;
    terms?: string;
    terms_slot?: string;
    scanned: boolean;
    gap: boolean;
    errors: number;
  };
};
type Row = { address: string; program: string; lamports: string; data: string };
type Activity = {
  signature: string;
  slot: string;
  kind: string;
  amount?: string;
};
type Notice = { address: string; labels: string[]; slot: string };
type Params = Record<string, string>;
const find = (id: string) =>
  typeof document === "undefined" ? null : document.getElementById(id);
async function query<T>(path: string, params: Params) {
  if (typeof document === "undefined") return;
  try {
    const result = await fetch(
      "/api/index/" + path + "?" + new URLSearchParams(params),
      {
        signal: AbortSignal.timeout(3500),
        cache: "no-store",
        redirect: "error",
      },
    );
    if (!result.ok) return;
    const page = (await result.json()) as Page<T>;
    check(
      Array.isArray(page.rows) &&
        page.meta.scope === [GENESIS, PROGRAM, LOAN, "v1"].join("/") &&
        page.meta.finality === "finalized" &&
        page.rows.length <= 20 &&
        BigInt(page.meta.clock) > 0n,
    );
    return page;
  } catch {
    return;
  }
}
export async function invitationCount(wallet: string) {
  const page = await query<never>("invitations", { wallet });
  if (!page || page.invitations == null) return;
  return {
    count: page.invitations,
    expires: page.expires,
    now: BigInt(page.meta.clock),
    stale: page.meta.stale,
  };
}
function account(r: Row) {
  check(String(Number(r.lamports)) === r.lamports);
  return {
    lamports: Number(r.lamports),
    executable: false,
    owner: r.program,
    data: [r.data, "base64"] as [string, string],
  };
}
function source(meta?: Meta) {
  if (!meta) return "Direct devnet lookup · Index and filters unavailable";
  const state = meta.stale ? "Updates delayed · Last finalized" : "Finalized";
  return (
    state +
    " " +
    new Date(Number(meta.clock) * 1000).toLocaleString(undefined, {
      timeZoneName: "short",
    }) +
    " · History checked for " +
    meta.scanned +
    " of " +
    meta.total +
    " accounts" +
    (meta.gaps ? " · History incomplete" : "") +
    (meta.retrying ? " · Retrying reads" : "")
  );
}
function action(label: string, run: () => void) {
  const b = document.createElement("button");
  b.type = "button";
  b.className = "text";
  b.textContent = label;
  b.onclick = run;
  return b;
}
function pager(
  target: HTMLElement,
  stack: string[],
  next: string | undefined,
  refresh: () => void,
) {
  target.replaceChildren();
  const go = (forward: boolean) => {
    if (forward && next) stack.push(next);
    else stack.pop();
    target.querySelectorAll("button").forEach((b) => (b.disabled = true));
    refresh();
  };
  if (stack.length || next) {
    const prev = action("Previous", () => go(false)),
      more = action("Next", () => go(true));
    prev.disabled = !stack.length;
    more.disabled = !next;
    target.append(prev, "Page " + (stack.length + 1), more);
  }
}
export function activity(target: string, key: string, fresh: () => boolean) {
  const box = find(target);
  if (!box) return;
  if (box.dataset.key !== key) {
    box.dataset.key = key;
    box.hidden = true;
    box.replaceChildren();
  }
  const stack: string[] = [];
  const render = async () => {
    const page = await query<Activity>("history", {
      address: key,
      ...(stack.length ? { cursor: stack.at(-1)! } : {}),
    });
    if (!fresh()) return;
    if (!page) {
      box.hidden = true;
      return;
    }
    const { archive } = page;
    const status = document.createElement("p");
    status.className = "hint";
    status.textContent =
      source(page.meta) +
      (!archive?.scanned
        ? " · Checking older transactions"
        : archive.gap || !archive.origin
          ? " · Some transactions unavailable"
          : "");
    box.replaceChildren(status);
    for (const row of page.rows) {
      const link = document.createElement("a");
      link.href = explorer(signature(row.signature), "tx");
      link.target = "_blank";
      link.rel = "noopener noreferrer";
      link.textContent =
        row.kind +
        (row.amount ? " · " + sol(BigInt(row.amount)) : "") +
        " · Slot " +
        row.slot +
        " ↗";
      box.append(link);
    }
    const controls = document.createElement("div");
    controls.className = "index-pager";
    box.append(controls);
    pager(controls, stack, page.next, () => void render());
    box.hidden = false;
    return page;
  };
  return render();
}
// Receipt enrichment is display only. Reviews continue to use direct chain evidence.
export function archived(page: Page<Activity> | undefined, l: Loan) {
  try {
    const a = page?.archive;
    if (!a?.terms || a.program !== LOAN) return;
    const t = creationTerms(base64Bytes(a.terms), l.borrower);
    check(
      t.id === l.id &&
        t.principalAsset === l.principalAsset &&
        t.collateralAsset === l.collateralAsset &&
        (!l.pending || t.repayment === l.pending) &&
        (l.lender === SYSTEM || t.allowed === SYSTEM || t.allowed === l.lender),
    );
    return {
      terms: t,
      signature: a.origin ? signature(a.origin) : undefined,
      slot: a.terms_slot,
      indexed: true as const,
    };
  } catch {
    return;
  }
}
function notifications(wallet: string, fresh: () => boolean) {
  const box = find("loan-alerts") as HTMLDetailsElement | null;
  if (!box) return;
  box.hidden = !wallet;
  const feed = find("alert-feed")!;
  feed.replaceChildren();
  if (!wallet) return;
  const stack: string[] = [];
  const storage = "dismissed-v1-" + LOAN + wallet;
  const dismissed = new Set<string>();
  try {
    for (const id of JSON.parse(localStorage.getItem(storage) ?? "[]"))
      dismissed.add(id);
  } catch {
    /* optional */
  }
  async function refresh() {
    const page = await query<Notice>("notifications", {
      wallet,
      ...(stack.length ? { cursor: stack.at(-1)! } : {}),
    });
    if (!fresh()) return;
    feed.replaceChildren();
    if (!page) {
      feed.textContent = "Updates unavailable. Refresh to try again.";
      return;
    }
    for (const row of page.rows) {
      const key = address(row.address);
      for (const label of row.labels) {
        const id = key + "-" + label;
        if (dismissed.has(id)) continue;
        const item = document.createElement("div"),
          link = document.createElement("a");
        link.href = "/loans/" + key;
        link.dataset.route = "";
        link.textContent = label + " · " + short(key);
        const dismiss = action("Dismiss", () => {
          dismissed.add(id);
          try {
            localStorage.setItem(
              storage,
              JSON.stringify([...dismissed].slice(-256)),
            );
          } catch {
            /* session only */
          }
          item.remove();
          empty();
          box?.querySelector("summary")?.focus();
        });
        dismiss.setAttribute("aria-label", "Dismiss " + link.textContent);
        item.append(link, dismiss);
        feed.append(item);
      }
    }
    function empty() {
      if (!feed.querySelector("a"))
        feed.prepend("No new updates on this page.");
    }
    empty();
    const nav = document.createElement("div");
    nav.className = "index-pager";
    feed.append(nav);
    pager(nav, stack, page.next, () => void refresh());
  }
  box.ontoggle = () => {
    if (box.open) void refresh();
  };
  if (box.open) void refresh();
}

class Discovery {
  private context = "";
  private stack: string[] = [];
  constructor(private path: "loans" | "vaults") {}
  reset() {
    this.context = "";
    for (const suffix of ["filters", "source", "pager"]) {
      const box = find(this.path + "-" + suffix);
      if (box) box.hidden = true;
    }
    if (this.path === "loans") {
      const alerts = find("loan-alerts");
      if (alerts) alerts.hidden = true;
    }
  }
  private async load(
    wallet: string,
    view: string,
    fresh: () => boolean,
    refresh: () => void,
    direct = false,
  ) {
    const filters = find(this.path + "-filters"),
      label = find(this.path + "-source"),
      nav = find(this.path + "-pager");
    if (!filters || !label || !nav) return;
    const loans = this.path === "loans",
      mine = view === "mine",
      key = wallet + view;
    const params: Params = wallet ? { wallet } : {};
    const controls = filters.querySelectorAll<
      HTMLInputElement | HTMLSelectElement
    >("input,select");
    if (this.context !== key) {
      this.reset();
      this.context = key;
      this.stack = [];
      controls.forEach((c) => (c.value = ""));
    }
    const change = () => {
      this.stack = [];
      refresh();
    };
    if (loans) {
      params.view = view;
      const sort = find("loan-sort") as HTMLSelectElement;
      params.sort = sort.value;
      filters
        .querySelectorAll<HTMLElement>("[data-mine]")
        .forEach((c) => (c.hidden = !mine));
    }
    for (const c of Array.from(controls)) {
      c.onchange = change;
      if (c.value && !c.closest("[hidden][data-mine]"))
        params[c.name] =
          c.name === "by"
            ? String(Date.parse(c.value + "T23:59:59Z") / 1000)
            : c.value;
    }
    if (this.stack.length) params.cursor = this.stack.at(-1)!;
    const page = direct ? undefined : await query<Row>(this.path, params);
    if (!fresh()) return;
    label.hidden = false;
    label.textContent = direct
      ? "Checking confirmed devnet data after creation"
      : source(page?.meta);
    filters.hidden = nav.hidden = !page;
    if (!page) {
      this.stack = [];
      this.context = "";
      if (loans) find("loan-alerts")!.hidden = true;
      return;
    }
    pager(nav, this.stack, page.next, () => {
      label.tabIndex = -1;
      label.textContent = "Loading page " + (this.stack.length + 1) + "…";
      label.focus({ preventScroll: true });
      label.scrollIntoView({ block: "start" });
      refresh();
    });
    if (loans) {
      notifications(wallet, fresh);
    }
    return page;
  }
  sort(refresh: () => void) {
    (find("loan-sort") as HTMLSelectElement).onchange = () => {
      this.stack = [];
      queueMicrotask(refresh);
    };
  }
  async loans(
    wallet: string,
    view: string,
    fresh: () => boolean,
    refresh: () => void,
  ) {
    const page = await this.load(wallet, view, fresh, refresh);
    if (!page) return;
    const loans = await Promise.all(
      page.rows.map((r) => decodeLoan(address(r.address), account(r))),
    );
    const now = BigInt(page.meta.clock);
    for (const loan of loans)
      check(
        view === "mine"
          ? loan.borrower === wallet || loan.lender === wallet
          : loan.phase === "Open" &&
              loan.terms!.deadline > now &&
              loan.terms!.allowed === (view === "public" ? SYSTEM : wallet),
      );
    return {
      loans,
      now: BigInt(page.meta.clock),
      invitations: page.invitations,
      expires: page.expires,
    };
  }
  async vaults(
    rpc: DevnetRpc,
    wallet: string,
    fresh: () => boolean,
    refresh: () => void,
    direct: boolean,
  ) {
    const page = await this.load(wallet, "", fresh, refresh, direct);
    if (!page) return;
    const rows = await Promise.all(
      page.rows.map((r) => {
        check(r.program === PROGRAM);
        return rpc.validateVault(address(r.address), account(r));
      }),
    );
    for (const v of rows)
      check(
        v.primary === wallet || v.recipient === wallet || v.backup === wallet,
      );
    return [rows, BigInt(page.meta.reserve)] as const;
  }
}
export const vaultPages = new Discovery("vaults");
export const loanPages = new Discovery("loans");
