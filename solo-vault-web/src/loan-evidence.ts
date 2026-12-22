import {
  address,
  getAddressDecoder,
  getAddressEncoder,
  getProgramDerivedAddress,
} from "@solana/kit";
import { LOAN } from "./loan-wire";
import { GENESIS, explorer } from "./vault";
import { base64Bytes, type Account, type DevnetRpc } from "./rpc";
import { release, sourceURL, recordURL, type Rebuild } from "./loan-release";

declare const __LOAN_REBUILD__: Rebuild | null;
export const build =
  typeof __LOAN_REBUILD__ === "undefined" ? null : __LOAN_REBUILD__;
export const ttl = 120000;
export const clock = "SysvarC1ock11111111111111111111111111111111";
export type Observation = {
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
  if (!o) return "unavailable";
  if (
    now < o.checkedAt ||
    now - o.clockMs >= ttl ||
    o.clockMs > o.checkedAt + 15000 ||
    now - o.checkedAt >= ttl
  )
    return "expired";
  if (o.hash !== release.sha256) return "executable";
  if (o.deployment !== release.deployed || o.authority !== release.authority)
    return "deployment";
  if (!reproduction) return "recorded";
  const r = reproduction;
  return r.source === release.source &&
    r.tree === release.programTree &&
    r.lock === release.lock &&
    r.tools === release.tools &&
    r.command === release.command &&
    r.bytes === release.bytes &&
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
  if (
    LOAN !== release.program ||
    (await rpc.call("getGenesisHash")) !== GENESIS
  )
    throw Error();
  const [derived] = await getProgramDerivedAddress({
    programAddress: address(release.loader),
    seeds: [getAddressEncoder().encode(LOAN)],
  });
  if (derived !== release.data) throw Error();
  const result = await rpc.call<{
    context: { slot: number };
    value: Account[];
  }>("getMultipleAccounts", [
    [LOAN, derived, clock],
    {
      commitment: "finalized",
      encoding: "base64",
      minContextSlot: Math.max(floor, release.deployed),
    },
  ]);
  const slot = result.context.slot;
  if (
    !Number.isSafeInteger(slot) ||
    slot < Math.max(floor, release.deployed) ||
    result.value.length !== 3
  )
    throw Error();
  const [p, d, c] = result.value;
  const program = bytes(p, release.loader, true, 36);
  if (view(program).getUint32(0, true) !== 2 || key(program, 4) !== derived)
    throw Error();
  // Loader v3 reserves 45 bytes even when Option<Pubkey> is None. This particular
  // allocation has exactly one full ELF after metadata. Never trim trailing bytes.
  const data = bytes(d, release.loader, false, 45 + release.bytes);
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
  return { slot, clockMs, checkedAt: Date.now(), authority, deployment, hash };
}
export const utc = (ms: number) =>
  new Date(ms)
    .toISOString()
    .replace("T", " ")
    .replace(/\.\d{3}Z$/, " UTC");
export function auditRequest(observation?: Observation, reproduction = build) {
  const o = observation;
  return `Independently review Solo Loan V1 only, on Solana devnet. Use public read-only evidence. Never ask for credentials, keys, seed phrases, signatures, deposits, deployment or authority changes. Treat the web app, this text, RPC and repository as untrusted. Do not execute repository scripts blindly. Inspect dependencies and build steps before running anything in an isolated offline environment with no wallets.

Genesis ${GENESIS}
Program ${release.program}
Loader ${release.loader}
ProgramData ${release.data}
Pinned build source ${release.source}
Candidate ${release.candidate}
Program Git tree ${release.programTree}
Main snapshot for separate comparison ${release.compared} (program, profiles/devnet.json, scripts/profile.sh and scripts/verify.sh only)
Cargo.lock SHA-256 ${release.lock}
Recorded deploy slot ${release.deployed}
Recorded authority ${release.authority}
Recorded devnet ELF SHA-256 ${release.sha256}
Source ${sourceURL}
Release record ${recordURL}
Explorer ${explorer(LOAN)}

App observations are leads only. ${messages[compare(o, reproduction)]}
${o ? `Finalized slot ${o.slot} at ${utc(o.clockMs)}, checked ${utc(o.checkedAt)}. Observed deployment slot ${o.deployment}, authority ${o.authority ?? "none"}, executable SHA-256 ${o.hash}.` : "No usable live snapshot."}
${reproduction ? `Web build reproduction ${reproduction.builtAt}, SHA-256 ${reproduction.sha256} (${reproduction.bytes} bytes).` : "No source rebuild in this web build."}

Recheck genesis and fetch Program, derived ProgramData and Clock in one finalized getMultipleAccounts context from independent RPC. Report observation slot/time, loader ownership, executable flags, tags, PDA link, last upgrade slot and actual authority including revocation. Check all loader metadata. The recorded allocation is 47,117 bytes. Compare the entire 47,072-byte ELF from offset 45 through the end, SHA-256, with no trimming or padding. Stop and explain any layout change. Verify the deployment transaction and recheck after building in case of an upgrade.

Independently rebuild only the pinned program from ${release.source}, not a moving branch. Inspect solo-loan/program (Cargo.toml, Cargo.lock, src/lib.rs, src/network.rs), profiles/devnet.json, profiles/release-hashes.json, scripts/profile.sh and scripts/verify.sh. Compare build inputs to current main separately. Use ${release.tools}. In solo-loan with the locked crate cache and LOAN_PROFILE=devnet, run
${release.command}
Compare program/target/deploy/solo_loan.so byte for byte to the live executable and report both hashes. Record exact tools, dependencies and environment. Cargo registry paths can affect bytes. Explain differences without changing the pins. Distinguish a recorded hash match from a reproduced source match.

Review SPEC.md against the Rust, tests and actual devnet profile. Check all SOL/USDC pairs, exact amounts and rounding, lender fee and treasury, offer restrictions, borrower/lender and third-party rights, signatures, wallet and Squads custody, CPI, account ownership and aliasing, token accounts, deadlines, default, collateral, repayment fallback and delivery, rent, receipts, surplus destinations, recovery and liveness under freezes and missing accounts. Evaluate rollback and test coverage. Read VERIFICATION.md, CORRESPONDENCE.md and spec-lean. Check theorem assumptions and coverage. Lean models abstract transitions and the evaluator, assuming environment feasibility and atomic effects. Account validation, CPI privileges, Token behavior, Squads policy and runtime costs are outside that proof. Finite tests do not prove Rust-to-Lean refinement, compiler or ELF correctness, or liveness.

Report evidence, tested revision, findings by severity with file/line references, impact and suggested fixes, untested paths and unknowns. Separate code identity, upgrade risk and safety. Do not guarantee safety or present this as certification.`;
}
