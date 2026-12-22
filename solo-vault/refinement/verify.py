#!/usr/bin/env python3
"""Regenerate the single balances root and check the proofs and semantic controls."""
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
proof = root / "refinement"
tools = root / "artifacts/refine"
backend = tools / "backends/lean"
libraries = [backend / ".lake/build/lib/lean"] + sorted(backend.glob(".lake/packages/*/.lake/build/lib/lean"))
env = {k: os.environ[k] for k in ("PATH", "HOME", "TMPDIR") if k in os.environ}
env.update(RUSTUP_HOME=str(tools / "rustup"), RUSTUP_TOOLCHAIN="nightly-2026-11-25",
           CARGO_HOME=str(tools / "cargo"), LC_ALL="C", TERM="dumb")


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def run(cwd, *args, negative=False):
    p = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if negative:
        require(p.returncode == 1, "expected Lean proof rejection: " + p.stdout.decode())
    elif p.returncode:
        raise SystemExit(p.stdout.decode())
    return p.stdout


def backend_hash():
    digest = hashlib.sha256()
    for path in libraries:
        for obj in sorted(path.rglob("*.olean*")):
            if obj.name.endswith((".olean", ".olean.private", ".olean.server")):
                digest.update(str(obj.relative_to(backend)).encode() + b"\0")
                digest.update(hashlib.sha256(obj.read_bytes()).digest())
    return digest.hexdigest()


def check_pins():
    require(sha((proof / "pins.sha256").read_bytes()) ==
            "ce839392d2eabb8b7419321dacb8602581ed92672b0a7927183faa1331a23645", "pin manifest drift")
    require(tools.resolve() == tools, "use a physical export")
    require(list((root / "program/src").iterdir()) == [root / "program/src/lib.rs"], "source set")
    binaries = tools / "rustup/toolchains/nightly-2026-11-25-aarch64-apple-darwin/bin"
    env["PATH"] = str(binaries) + os.pathsep + env["PATH"]
    for line in (proof / "pins.sha256").read_text().splitlines():
        digest, name = line.split("  ")
        path = root / name
        require(not path.is_symlink() and sha(path.read_bytes()) == digest, "drift: " + name)
    require(backend_hash() == "313e848d85b86192529eba47a0d35194cc681d6998c1972e21e06a5d8486a3bf",
            "backend .olean drift")
    require(sha(Path(shutil.which("lean", path=env["PATH"])).read_bytes()) ==
            "a4c5d3dfc1672faf014e59bd17724035259ff0d22a4ffbdf5a75e142f564817e", "use native Lean binary")
    require(b"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in run(tools, "lean", "--version"), "Lean")
    require(b"739adecd444342128b4ef32cbbd8352856cb1651" in run(tools, "rustc", "-Vv"), "rustc")
    require(sha(run(tools, "rustc", "--print", "cfg")) ==
            "704401fe95407bc4833520c7ad44021075bcf07599aece59a663ea07c5f27167", "host cfg")
    for parent in (tools, *tools.parents, tools / "cargo"):
        for config in ("config", "config.toml"):
            path = (parent if parent == tools / "cargo" else parent / ".cargo") / config
            require(not path.exists(), "unexpected Cargo config: " + str(path))


def once(data, old, new):
    require(data.count(old) == 1, "unexpected pattern: " + old.decode())
    return data.replace(old, new)


def extract(work, src):
    (work / "src").mkdir(parents=True)
    (work / "src/lib.rs").write_bytes(src)
    (work / "Cargo.lock").write_bytes((root / "program/Cargo.lock").read_bytes())
    manifest = once((root / "program/Cargo.toml").read_bytes(), b'"cdylib", ', b'')
    manifest = once(manifest, b"[dev-dependencies]\n", b"")
    require(sha(manifest) == "fb53f2baa7604b25f8e9e21b60d6597bfd51a454b1b4faf3e72bfb87a141c63a", "manifest")
    (work / "Cargo.toml").write_bytes(manifest)
    build = run(work, tools / "charon", "cargo", "--preset", "aeneas", "--sysroot", "default",
                "--start-from", "crate::balances", "--dest-file", work / "solo_vault.llbc",
                "--", "--locked", "--offline", "--features", "no-entrypoint")
    require(b"Finished " in build and b"dev" in build, "missing dev build")
    run(work, tools / "aeneas", "-backend", "lean", "-no-progress-bar",
        "-warnings-as-errors", "-checks", "solo_vault.llbc")
    generated = work / "SoloVault.lean"
    generated.rename(work / "Extracted.lean")
    env["LEAN_PATH"] = os.pathsep.join(map(str, [work, *libraries]))
    run(work, "lean", "-DwarningAsError=true", "-o", "Extracted.olean", "Extracted.lean")
    return (work / "Extracted.lean").read_bytes()


def verify(work, src, controls, mutant=None):
    generated = extract(work, src)
    require((generated == (proof / "Extracted.lean").read_bytes()) == (mutant is None),
            "baseline mismatch or unchanged mutation")
    (work / "Proof.lean").write_bytes((proof / "Proof.lean").read_bytes())
    (work / "Controls.lean").write_bytes(controls)
    result = run(work, "lean", "-DwarningAsError=true", "Controls.lean")
    expected = "".join(f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
                       for name in ("boundary", "precedence"))
    require(result.decode() == expected, "control audit: " + result.decode())
    if mutant is None:
        audit = run(work, "lean", "-DwarningAsError=true", "Proof.lean")
        print(audit.decode(), flush=True)
        require(sha(audit) == "8ede9d59837c6ab1feb60f314b6cbb0d0c8707032e93588b58d7e057ee1d415e",
                "statement or transitive axiom audit changed")
    else:
        errors = run(work, "lean", "Proof.lean", negative=True).decode()
        match = re.search(r"^Proof\.lean:(\d+):\d+: error: (.+)", errors, re.M)
        require(match and int(match[1]) == {"boundary": 48, "precedence": 42}[mutant], errors)
        print(mutant, sha(generated), "witness proved, universal proof rejected:", match[0])


check_pins()
source = (root / "program/src/lib.rs").read_bytes()
witness = (proof / "Controls.lean").read_bytes()
with tempfile.TemporaryDirectory(dir=tools) as tmp:
    scratch = Path(tmp)
    verify(scratch / "baseline", source, witness)
    verify(scratch / "boundary", once(source, b"after < reserve", b"after <= reserve"),
           once(witness, b".Ok (1#u64, 1#u64)", b".Err .Reserve"), "boundary")
    add = b"r.checked_add(amount).ok_or(Error::Overflow)?"
    guard = b"    if after < reserve"
    reordered = once(once(source, add, b"credit"), guard, b"    let credit = " + add + b";\n" + guard)
    verify(scratch / "precedence", reordered, once(witness, b".Err .Reserve", b".Err .Overflow"),
           "precedence")
print("PASS: regenerated balances, both universal theorems, audits and two semantic controls")

