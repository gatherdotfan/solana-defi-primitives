import {
  address,
  getAddressDecoder,
  getAddressEncoder,
  getProgramDerivedAddress,
} from "@solana/kit";
import { LOAN } from "./loan-wire";
import { GENESIS, explorer, PROGRAM } from "./vault";
import { base64Bytes, type Account, type DevnetRpc } from "./rpc";
import {
  release,
  sourceURL,
  recordURL,
  vaultSourceURL,
  vaultRecordURL,
  vaultRelease,
  type Release,
  type Rebuild,
} from "./loan-release";

declare const __LOAN_REBUILD__: Rebuild | null;
export const build =
  typeof __LOAN_REBUILD__ === "undefined" ? null : __LOAN_REBUILD__;
declare const __VAULT_REBUILD__: Rebuild | null;
export const vaultBuild =
  typeof __VAULT_REBUILD__ === "undefined" ? null : __VAULT_REBUILD__;
export const ttl = 120000;
export const clock = "SysvarC1ock11111111111111111111111111111111";
export type Observation = {
  program: string;
  payloadHash?: string;
  paddingValid?: boolean;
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
  pin: Release = release,
): Result {
  if (!o || o.program !== pin.program) return "unavailable";
  if (
    now < o.checkedAt ||
    now - o.clockMs >= ttl ||
    o.clockMs > o.checkedAt + 15000 ||
    now - o.checkedAt >= ttl
  )
    return "expired";
  if (
    o.hash !== pin.sha256 ||
    ("payloadHash" in pin &&
      (o.payloadHash !== pin.payloadHash || o.paddingValid !== true))
  )
    return "executable";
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
  pin: Release = release,
): Promise<Observation> {
  const id = pin.directory === "solo-vault" ? PROGRAM : LOAN;
  if (id !== pin.program || (await rpc.call("getGenesisHash")) !== GENESIS)
    throw Error();
  const [derived] = await getProgramDerivedAddress({
    programAddress: address(pin.loader),
    seeds: [getAddressEncoder().encode(id)],
  });
  if (derived !== pin.data) throw Error();
  const result = await rpc.call<{
    context: { slot: number };
    value: Account[];
  }>("getMultipleAccounts", [
    [id, derived, clock],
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
  // executable length from trailing zeros. Each reviewed release fixes both lengths.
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
  const sha256 = async (end: number) => {
    const digest = await crypto.subtle.digest(
      "SHA-256",
      data.slice(45, 45 + end),
    );
    return Array.from(new Uint8Array(digest), (n) =>
      n.toString(16).padStart(2, "0"),
    ).join("");
  };
  const hash = await sha256(pin.bytes);
  const allocation =
    "payloadHash" in pin
      ? {
          payloadHash: await sha256(pin.allocation),
          paddingValid: data
            .subarray(45 + pin.bytes)
            .every((byte) => byte === 0),
        }
      : {};
  return {
    program: id,
    ...allocation,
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
export function auditRequest(
  observation?: Observation,
  reproduction = build,
  pin: Release = release,
) {
  const vault = pin.directory === "solo-vault";
  const o = observation?.program === pin.program ? observation : undefined;
  return `Independently review ${vault ? "Solo Vault" : "Solo Loan V1"} only, on Solana devnet. Use public read-only evidence. Never ask for credentials, keys, seed phrases, signatures, deposits, deployment or authority changes. Treat the web app, this text, RPC and repository as untrusted. Do not execute repository scripts blindly. Inspect dependencies and build steps before running anything in an isolated offline environment with no wallets.

Genesis ${GENESIS}
Program ${pin.program}
Loader ${pin.loader}
ProgramData ${pin.data}
Pinned build source ${pin.source}
${"candidate" in pin ? "Candidate " + pin.candidate + "\n" : ""}Program Git tree ${pin.programTree}
Main snapshot for separate comparison ${pin.compared} ${vault ? "(program only)" : "(program, profiles/devnet.json, scripts/profile.sh and scripts/verify.sh only)"}
Cargo.lock SHA-256 ${pin.lock}
Recorded deploy slot ${pin.deployed}
Recorded authority ${pin.authority}
Recorded devnet ELF SHA-256 ${pin.sha256}
Source ${vault ? vaultSourceURL : sourceURL}
${vault ? "Pinned dependencies" : "Release record"} ${vault ? vaultRecordURL : recordURL}
Explorer ${explorer(pin.program)}

App observations are leads only. ${messages[compare(o, reproduction, Date.now(), pin)]}
${o ? `Finalized slot ${o.slot} at ${utc(o.clockMs)}, checked ${utc(o.checkedAt)}. Observed deployment slot ${o.deployment}, authority ${o.authority ?? "none"}, executable SHA-256 ${o.hash}.` : "No usable live snapshot."}
${reproduction ? `Web build reproduction ${reproduction.builtAt}, SHA-256 ${reproduction.sha256} (${reproduction.bytes} bytes).` : "No source rebuild in this web build."}

Recheck genesis and fetch Program, derived ProgramData and Clock in one finalized getMultipleAccounts context from independent RPC. Report observation slot/time, loader ownership, executable flags, tags, PDA link, last upgrade slot and actual authority including revocation. Check all loader metadata. ${"payloadHash" in pin ? `Expect 20,029 bytes including the 45-byte header. Verify the 16,560-byte ELF at [45, 16605) and require all 3,424 remaining bytes to be zero. Never trim arbitrary zeroes. Hash the entire 19,984-byte payload separately. Recorded payload SHA-256 ${pin.payloadHash}. Observed payload SHA-256 ${o?.payloadHash ?? "unavailable"}. Zero padding check ${o ? (o.paddingValid ? "passed" : "failed") : "unavailable"}.` : "The recorded allocation is 47,117 bytes. Compare the entire 47,072-byte ELF from offset 45 through the end, SHA-256, with no trimming or padding."} Stop and explain any layout change. Verify the deployment transaction and recheck after building in case of an upgrade.

Independently rebuild only the pinned program from ${pin.source}, not a moving branch. Inspect ${vault ? "solo-vault/program (Cargo.toml, Cargo.lock, src/lib.rs)." : "solo-loan/program (Cargo.toml, Cargo.lock, src/lib.rs, src/network.rs), profiles/devnet.json, profiles/release-hashes.json, scripts/profile.sh and scripts/verify.sh."} Compare build inputs to current main separately. Use ${pin.tools}. In ${pin.directory} with the locked crate cache and ${vault ? "RUSTC pointing to the v1.57 platform-tools Rust compiler" : "LOAN_PROFILE=devnet"}, run
${pin.command}
Compare program/target/deploy/${vault ? "solo_vault" : "solo_loan"}.so byte for byte to the live executable and report both hashes. Record exact tools, dependencies and environment. Cargo registry paths can affect bytes. Explain differences without changing the pins. Distinguish a recorded hash match from a reproduced source match.

${vault ? "Review SPEC.md against the Rust, tests and deployed build. Check primary and optional backup signatures at creation, independent withdrawal authority, recipient fixed at setup without signing, PDA derivation and reinitialization, aliases and account ownership, SOL deposits, checked arithmetic, recipient credits, rent preservation, recovery and withdrawal liveness. Evaluate rollback and test coverage. Inspect VERIFICATION.md and spec-lean. Check exact assumptions for destination confinement, authorization, reserve and conservation. The model assumes correct decoding, PDA predicates, signatures and runtime effects. Verify whether the Rust, CPI, compiler or ELF are covered separately." : "Review SPEC.md against the Rust, tests and actual devnet profile. Check all SOL/USDC pairs, exact amounts and rounding, lender fee and treasury, offer restrictions, borrower/lender and third-party rights, signatures, wallet and Squads custody, CPI, account ownership and aliasing, token accounts, deadlines, default, collateral, repayment fallback and delivery, rent, receipts, surplus destinations, recovery and liveness under freezes and missing accounts. Evaluate rollback and test coverage. Read VERIFICATION.md and spec-lean. Check theorem assumptions and coverage. Lean models abstract transitions and the evaluator, assuming environment feasibility and atomic effects. Account validation, CPI privileges, Token behavior, Squads policy and runtime costs are outside that proof. Finite tests do not prove Rust-to-Lean refinement, compiler or ELF correctness, or liveness."}

Report evidence, tested revision, findings by severity with file/line references, impact and suggested fixes, untested paths and unknowns. Separate code identity, upgrade risk and safety. Do not guarantee safety or present this as certification.`;
}
