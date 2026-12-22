import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import {
  mkdirSync,
  mkdtempSync,
  readFileSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { release, type Rebuild } from "../src/loan-release.ts";

const digest = (bytes: Buffer) =>
  createHash("sha256").update(bytes).digest("hex");
function requirePin(ok: boolean) {
  if (!ok)
    throw new Error(
      "Solo Loan source, toolchain or artifact format does not match the release pins.",
    );
}
// Called only by the explicit evidence build. No contract checkout edits, deployment
// commands, unverified repository scripts, downloaded executables or keypair reads.
export function rebuild(): Rebuild {
  const { source, programTree: tree, lock, command, tools } = release;
  const tmp = mkdtempSync(join(tmpdir(), "loan-reproduction-"));
  const env = {
    PATH: process.env.PATH,
    HOME: process.env.HOME,
    NO_DNA: "1",
    CARGO_NET_OFFLINE: "true",
    LOAN_PROFILE: "devnet",
  };
  const run = (file: string, args: string[], cwd = tmp) =>
    execFileSync(file, args, {
      cwd,
      env,
      timeout: 180000,
      maxBuffer: 4_000_000,
      stdio: ["ignore", "pipe", "pipe"],
    });
  const git = (...args: string[]) =>
    run("git", ["--no-replace-objects", ...args], process.cwd());
  try {
    requirePin(
      git("rev-parse", source + ":solo-loan/program")
        .toString()
        .trim() === tree,
    );
    // Snapshot comparison is explicitly limited to these paths and commits.
    for (const path of [
      "program",
      "profiles/devnet.json",
      "scripts/profile.sh",
      "scripts/verify.sh",
    ]) {
      const ids = [source, release.candidate, release.compared].map((rev) =>
        git("rev-parse", rev + ":solo-loan/" + path)
          .toString()
          .trim(),
      );
      requirePin(new Set(ids).size === 1);
    }
    mkdirSync(join(tmp, "program/src"), { recursive: true });
    for (const path of [
      "Cargo.lock",
      "Cargo.toml",
      "src/lib.rs",
      "src/network.rs",
    ]) {
      const data = git(
        "cat-file",
        "blob",
        source + ":solo-loan/program/" + path,
      );
      if (path === "Cargo.lock") requirePin(digest(data) === lock);
      writeFileSync(join(tmp, "program", path), data);
    }
    for (const tool of ["rustc", "cargo"])
      requirePin(
        run(tool, ["-V"])
          .toString()
          .startsWith(tool + " 1.100.0 "),
      );
    const versions = run("cargo", ["build-sbf", "--version"])
      .toString()
      .split(/\r?\n/);
    for (const pin of [
      "cargo-build-sbf 4.1.0",
      "platform-tools v1.54",
      "rustc 1.89.0",
    ])
      requirePin(versions.includes(pin));
    const [cargo, ...args] = command.split(" ");
    run(cargo, args);
    const elf = readFileSync(join(tmp, "program/target/deploy/solo_loan.so"));
    requirePin(
      elf.subarray(0, 6).toString("hex") === "7f454c460201" &&
        elf.readUInt32LE(48) === 3,
    );
    const sha256 = digest(elf);
    console.log("Solo Loan rebuild", source, elf.length, sha256);
    if (sha256 !== release.sha256)
      console.warn(
        "Rebuild differs from the deployment record. Check Cargo registry paths.",
      );
    return {
      source,
      tree,
      lock,
      command,
      tools,
      sha256,
      bytes: elf.length,
      builtAt: new Date().toISOString(),
    };
  } catch {
    throw new Error(
      "Could not rebuild pinned Solo Loan offline. Check Git history, Rustup Cargo, platform tools and the locked crate cache. See LOAN-EVIDENCE.md.",
    );
  } finally {
    rmSync(tmp, { recursive: true, force: true });
  }
}
