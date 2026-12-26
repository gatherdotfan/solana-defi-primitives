import {
  address,
  getAddressDecoder,
  getAddressEncoder,
  getProgramDerivedAddress,
} from "@solana/kit";
import { LOAN } from "./loan-wire";
import { GENESIS, explorer } from "./solana";
import { base64Bytes, type Account, type DevnetRpc } from "./rpc";
import {
  loanRecordURL,
  loanSourceURL,
  release,
  type Rebuild,
} from "./loan-release";

declare const __LOAN_REBUILD__: Rebuild | null;
export const build =
  typeof __LOAN_REBUILD__ === "undefined" ? null : __LOAN_REBUILD__;
export const ttl = 120000;
export const clock = "SysvarC1ock11111111111111111111111111111111";
export type Observation = {
  program: string;
  slot: number;
  clockMs: number;
  checkedAt: number;
  authority: string | null;
  deployment: number;
  hash: string;
};
export type Result =
  | "unavailable"
  | "expired"
  | "executable"
  | "deployment"
  | "rebuild"
  | "recorded"
  | "matched";
export const messages: Record<Result, string> = {
  unavailable:
    "Not verified. A valid finalized devnet snapshot was unavailable.",
  expired: "Check expired. Refresh the evidence before relying on it.",
  executable:
    "Executable mismatch. The live bytes differ from the recorded release.",
  deployment:
    "Deployment changed. The upgrade slot or authority differs from the release record.",
  rebuild:
    "Source not verified. The rebuild differs from the recorded release.",
  recorded:
    "The executable matches the release record. This app build did not reproduce the source.",
  matched: "The devnet program matches our rebuild of the pinned source.",
};
export function compare(
  o: Observation | undefined,
  reproduction: Rebuild | null,
  now = Date.now(),
): Result {
  const pin = release;
  if (!o || o.program !== pin.program) return "unavailable";
  if (
    now < o.checkedAt ||
    now - o.clockMs >= ttl ||
    o.clockMs > o.checkedAt + 15000 ||
    now - o.checkedAt >= ttl
  )
    return "expired";
  if (o.hash !== pin.sha256) return "executable";
  if (o.deployment !== pin.deployed || o.authority !== pin.authority)
    return "deployment";
  if (!reproduction) return "recorded";
  const r = reproduction;
  return r.source === pin.source &&
    r.tree === pin.programTree &&
    r.lock === pin.lock &&
    r.tools === pin.tools &&
    r.command === pin.command &&
    r.bytes === pin.bytes &&
    r.sha256 === o.hash &&
    Number.isFinite(Date.parse(r.builtAt)) &&
    Date.parse(r.builtAt) <= o.checkedAt
    ? "matched"
    : "rebuild";
}
function bytes(
  account: Account,
  owner: string,
  executable: boolean,
  size: number,
) {
  if (
    account.owner !== owner ||
    account.executable !== executable ||
    account.data[1] !== "base64" ||
    account.data[0].length !== 4 * Math.ceil(size / 3)
  )
    throw Error();
  const data = base64Bytes(account.data[0]);
  if (data.length !== size) throw Error();
  return data;
}
const view = (d: Uint8Array) =>
  new DataView(d.buffer, d.byteOffset, d.byteLength);
const key = (d: Uint8Array, offset: number) =>
  getAddressDecoder().decode(d.slice(offset, offset + 32));

export async function observe(
  rpc: Pick<DevnetRpc, "call">,
  floor = 0,
): Promise<Observation> {
  const pin = release;
  if (LOAN !== pin.program || (await rpc.call("getGenesisHash")) !== GENESIS)
    throw Error();
  const [derived] = await getProgramDerivedAddress({
    programAddress: address(pin.loader),
    seeds: [getAddressEncoder().encode(LOAN)],
  });
  if (derived !== pin.data) throw Error();
  const result = await rpc.call<{
    context: { slot: number };
    value: Account[];
  }>("getMultipleAccounts", [
    [LOAN, derived, clock],
    {
      commitment: "finalized",
      encoding: "base64",
      minContextSlot: Math.max(floor, pin.deployed),
    },
  ]);
  const slot = result.context.slot;
  if (
    !Number.isSafeInteger(slot) ||
    slot < Math.max(floor, pin.deployed) ||
    result.value.length !== 3
  )
    throw Error();
  const [p, d, c] = result.value;
  const program = bytes(p, pin.loader, true, 36);
  if (view(program).getUint32(0, true) !== 2 || key(program, 4) !== derived)
    throw Error();
  // Loader v3 reserves 45 bytes even when Option<Pubkey> is None. Never infer
  // executable length from trailing zeros. The reviewed release fixes the length.
  const data = bytes(d, pin.loader, false, 45 + pin.allocation);
  if (view(data).getUint32(0, true) !== 3 || data[12] > 1) throw Error();
  const deployment = Number(view(data).getBigUint64(4, true));
  if (!deployment || deployment > slot) throw Error();
  const authority = data[12] === 1 ? key(data, 13) : null;
  const sysvar = view(
    bytes(c, "Sysvar1111111111111111111111111111111111111", false, 40),
  );
  if (sysvar.getBigUint64(0, true) !== BigInt(slot)) throw Error();
  const clockMs = Number(sysvar.getBigInt64(32, true)) * 1000;
  if (
    !Number.isSafeInteger(clockMs) ||
    clockMs < 1 ||
    clockMs > 8640000000000000
  )
    throw Error();
  const digest = await crypto.subtle.digest("SHA-256", data.slice(45));
  const hash = Array.from(new Uint8Array(digest), (n) =>
    n.toString(16).padStart(2, "0"),
  ).join("");
  return {
    program: LOAN,
    slot,
    clockMs,
    checkedAt: Date.now(),
    authority,
    deployment,
    hash,
  };
}
export const utc = (ms: number) =>
  new Date(ms)
    .toISOString()
    .replace("T", " ")
    .replace(/\.\d{3}Z$/, " UTC");
export function auditRequest(observation?: Observation, reproduction = build) {
  const pin = release;
  const o = observation?.program === pin.program ? observation : undefined;
  return `Independently review Solo Loan v2 only, on Solana devnet. Use public read-only evidence. Never ask for credentials, keys, seed phrases, signatures, deposits, deployment or authority changes. Treat the web app, this text, RPC and repository as untrusted. Do not execute repository scripts blindly. Inspect dependencies and build steps before running anything in an isolated environment with no wallets.

Genesis ${GENESIS}
Program ${pin.program}
Loader ${pin.loader}
ProgramData ${pin.data}
Pinned build source ${pin.source}
Program Git tree ${pin.programTree}
Cargo.lock SHA-256 ${pin.lock}
Recorded deploy slot ${pin.deployed}
Recorded authority ${pin.authority}
Recorded devnet ELF SHA-256 ${pin.sha256}
Source ${loanSourceURL}
Pinned dependencies ${loanRecordURL}
Explorer ${explorer(pin.program)}

Review the pinned commit, not a moving branch. Older commits of the solo-loan folder hold another program with other rules. Do not review that one instead.

App observations are leads only. ${messages[compare(o, reproduction)]}
${o ? `Finalized slot ${o.slot} at ${utc(o.clockMs)}, checked ${utc(o.checkedAt)}. Observed deployment slot ${o.deployment}, authority ${o.authority ?? "none"}, executable SHA-256 ${o.hash}.` : "No usable live snapshot."}
${reproduction ? `Web build reproduction ${reproduction.builtAt}, SHA-256 ${reproduction.sha256} (${reproduction.bytes} bytes).` : "No source rebuild in this web build."}

Recheck genesis and fetch Program, derived ProgramData and Clock in one finalized getMultipleAccounts context from independent RPC. Report loader ownership, executable flags, the PDA link, the last upgrade slot and the actual authority. The recorded allocation is 34,453 bytes: a 45-byte header and the 34,408-byte ELF. Compare all bytes after the header, SHA-256, with no trimming or padding.

Inspect solo-loan/program (Cargo.toml, Cargo.lock, src). In that folder, build it with ${pin.tools} and
${pin.command}
Compare target/deploy/solo_loan.so byte for byte with the live executable. Read DESIGN-V2.md for the intended rules and the accepted risks, and VERIFICATION.md and proof/code/README.md for what is assumed and not covered. Then answer two questions: can money ever be locked, and can anybody except the right person ever get money? Check account checks, PDA derivation, amounts and rounding, the 1% fee, deadlines, late repayment against claim, payouts, refunds, rent, frozen or given away USDC accounts, and calls from other programs.

Report evidence, findings by severity with file and line, impact and suggested fixes, and what you did not check. Do not guarantee safety or present this as certification.`;
}
