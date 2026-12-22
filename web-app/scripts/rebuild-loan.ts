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
import { join, isAbsolute } from "node:path";
import { release, type Release, type Rebuild } from "../src/loan-release.ts";

const digest = (bytes: Buffer) =>
  createHash("sha256").update(bytes).digest("hex");
function requirePin(ok: boolean) {
  if (!ok)
    throw new Error(
      "Program source, toolchain or artifact format does not match the release pins.",
    );
}
// Called only by the explicit evidence build. No contract checkout edits, deployment
// commands, unverified repository scripts, downloaded executables or keypair reads.
export function rebuild(pin: Release = release): Rebuild {
  const { source, programTree: tree, lock, command, tools } = pin;
  const vault = pin.directory === "solo-vault";
  const prefix = ":" + pin.directory + "/";
  const bin = process.env.VAULT_SBF_BIN || "";
  const rustc = process.env.VAULT_SBF_RUSTC || "";
  if (vault && (!isAbsolute(bin) || !isAbsolute(rustc)))
    throw Error(
      "Set absolute VAULT_SBF_BIN and VAULT_SBF_RUSTC paths. See LOAN-EVIDENCE.md.",
    );
  const tmp = mkdtempSync(join(tmpdir(), "program-reproduction-"));
  const env: NodeJS.ProcessEnv = {
    PATH: vault ? bin + ":" + process.env.PATH : process.env.PATH,
    HOME: process.env.HOME,
    NO_DNA: "1",
    CARGO_NET_OFFLINE: "true",
    ...(!vault && { LOAN_PROFILE: "devnet" }),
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
      git("rev-parse", source + prefix + "program")
        .toString()
        .trim() === tree,
    );
    // Snapshot comparison is explicitly limited to these paths and commits.
    for (const path of vault
      ? ["program"]
      : [
          "program",
          "profiles/devnet.json",
          "scripts/profile.sh",
          "scripts/verify.sh",
        ]) {
      const ids = (
        vault
          ? [source, pin.compared]
          : [source, release.candidate, pin.compared]
      ).map((rev) =>
        git("rev-parse", rev + prefix + path)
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
      ...(vault ? [] : ["src/network.rs"]),
    ]) {
      const data = git("cat-file", "blob", source + prefix + "program/" + path);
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
    if (vault) {
      requirePin(
        run(rustc, ["-V"]).toString().trim() ===
          "rustc 1.95.0-dev (ae660768a 2026-08-17)",
      );
      env.RUSTC = rustc;
    }
    for (const version of vault
      ? [
          "cargo-build-sbf 4.5.0",
          "Default platform-tools: v1.57",
          "Default Rust: 1.95.0",
        ]
      : ["cargo-build-sbf 4.1.0", "platform-tools v1.54", "rustc 1.89.0"])
      requirePin(versions.includes(version));
    const [cargo, ...args] = command.split(" ");
    run(cargo, args);
    const elf = readFileSync(
      join(
        tmp,
        "program/target/deploy",
        vault ? "solo_vault.so" : "solo_loan.so",
      ),
    );
    requirePin(
      elf.subarray(0, 6).toString("hex") === "7f454c460201" &&
        elf.readUInt32LE(48) === 3,
    );
    const sha256 = digest(elf);
    console.log(pin.name + " rebuild", source, elf.length, sha256);
    if (sha256 !== pin.sha256)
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
      "Could not rebuild pinned " +
        pin.name +
        " offline. Check Git history, Rustup Cargo, platform tools and the locked crate cache. See LOAN-EVIDENCE.md.",
    );
  } finally {
    rmSync(tmp, { recursive: true, force: true });
  }
}
