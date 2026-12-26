import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import {
  mkdirSync,
  mkdtempSync,
  readFileSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import { homedir, tmpdir } from "node:os";
import { join } from "node:path";
import { release, type Rebuild } from "../src/loan-release.ts";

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
export function rebuild(): Rebuild {
  const { source, programTree: tree, lock, command, tools } = release;
  const program = source + ":" + release.directory + "/program";
  const tmp = mkdtempSync(join(tmpdir(), "program-reproduction-"));
  const home = homedir();
  const env: NodeJS.ProcessEnv = {
    PATH: process.env.PATH,
    HOME: home,
    NO_DNA: "1",
    CARGO_NET_OFFLINE: "true",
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
    requirePin(git("rev-parse", program).toString().trim() === tree);
    mkdirSync(join(tmp, "src"));
    for (const path of [
      "Cargo.lock",
      "Cargo.toml",
      "src/lib.rs",
      "src/actions.rs",
      "src/logic.rs",
    ]) {
      const data = git("cat-file", "blob", program + "/" + path);
      if (path === "Cargo.lock") requirePin(digest(data) === lock);
      writeFileSync(join(tmp, path), data);
    }
    for (const tool of ["rustc", "cargo"])
      requirePin(
        run(tool, ["-V"])
          .toString()
          .startsWith(tool + " 1.100.0 "),
      );
    requirePin(
      run("cargo", ["build-sbf", "--version"])
        .toString()
        .split(/\r?\n/)
        .includes("cargo-build-sbf 4.1.0"),
    );
    // The build tool would download missing platform-tools. Require them first.
    requirePin(
      run(join(home, ".cache/solana/v1.56/platform-tools/rust/bin/rustc"), [
        "-V",
      ])
        .toString()
        .trim() === "rustc 1.89.0-dev (e57530ef2 2026-08-14)",
    );
    const [cargo, ...args] = command.split(" ");
    run(cargo, args);
    const elf = readFileSync(join(tmp, "target/deploy/solo_loan.so"));
    requirePin(
      elf.subarray(0, 6).toString("hex") === "7f454c460201" &&
        elf.readUInt32LE(48) === 3,
    );
    const sha256 = digest(elf);
    console.log(release.name + " rebuild", source, elf.length, sha256);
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
      "Could not rebuild pinned " +
        release.name +
        " offline. Check Git history, Rustup Cargo, platform tools and the locked crate cache. See LOAN-EVIDENCE.md.",
    );
  } finally {
    rmSync(tmp, { recursive: true, force: true });
  }
}
