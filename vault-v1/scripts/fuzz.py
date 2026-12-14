#!/usr/bin/env python3
"""Run replayable sBPF property campaigns and retain hash-bound evidence."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def positive(value):
    number = int(value)
    if number <= 0:
        raise argparse.ArgumentTypeError("must be positive")
    return number


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seeds", type=positive, default=64)
    parser.add_argument("--steps", type=positive, default=16384)
    parser.add_argument("--mutations", type=positive, default=2048)
    parser.add_argument("--seed", type=int, default=0x5641554C545F5631)
    args = parser.parse_args()
    if not 0 <= args.seed < 2**64:
        parser.error("seed must fit unsigned 64 bits")
    elf = Path(os.environ.get("VAULT_V1_ELF", ROOT / "build/vault-v1.so")).resolve()
    if not elf.is_file():
        parser.error(f"ELF does not exist: {elf}")
    parent = ROOT / "build/fuzz"
    parent.mkdir(parents=True, exist_ok=True)
    output = Path(tempfile.mkdtemp(prefix=datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ-"), dir=parent))
    inputs = [ROOT / p for p in ("tests/src/lib.rs", "tests/src/tests/fuzz.rs", "tests/Cargo.lock", "scripts/fuzz.py")]
    hashes = {str(p.relative_to(ROOT)): sha256(p) for p in inputs}
    elf_hash = sha256(elf)
    env = os.environ.copy()
    env.update({
        "VAULT_V1_ELF": str(elf),
        "VAULT_FUZZ_SEEDS": str(args.seeds),
        "VAULT_FUZZ_STEPS": str(args.steps),
        "VAULT_FUZZ_MUTATIONS": str(args.mutations),
        "VAULT_FUZZ_SEED": str(args.seed),
        "RUSTFLAGS": env.get("RUSTFLAGS", "") + " -Dwarnings",
        "CARGO_TARGET_DIR": env.get("CARGO_TARGET_DIR", "/tmp/defi-primitives-review.dIuJle/runtime-target"),
    })
    command = ["cargo", "test", "--manifest-path", "tests/Cargo.toml", "--locked", "--offline", "--lib", "fuzz_", "--", "--nocapture"]
    start = time.monotonic()
    print(f"Fuzz evidence: {output}", flush=True)
    with (output / "run.log").open("w") as log:
        result = subprocess.run(command, cwd=ROOT, env=env, stdout=log, stderr=subprocess.STDOUT)
    elapsed = time.monotonic() - start
    contents = (output / "run.log").read_text()
    rows = []
    pattern = r"^FUZZ campaign=(\S+) seed=(\d+) transactions=(\d+) accepted=(\d+) rejected=(\d+) executed=(\d+) max_cu=(\d+) classes=(\[[^\n]+\])$"
    for match in re.finditer(pattern, contents, re.MULTILINE):
        values = match.groups()
        row = dict(zip(("campaign", "seed", "transactions", "accepted", "rejected", "executed", "max_cu", "classes"), values))
        for key in ("seed", "transactions", "accepted", "rejected", "executed", "max_cu"):
            row[key] = int(row[key])
        row["classes"] = json.loads(row["classes"])
        rows.append(row)
    unchanged = sha256(elf) == elf_hash and all(sha256(p) == hashes[str(p.relative_to(ROOT))] for p in inputs)
    warnings = bool(re.search(r"(?m)^\s*warning(?:\[|:)", contents))
    counts = {
        "stateful": max(args.steps, 20),
        "bytes-metas": max(args.mutations, 16),
        "creation-fixture": max(args.mutations, 32),
        "arithmetic-fixture": 245,
        "permissions": 527,
    }
    complete = len(rows) == args.seeds * len(counts)
    complete = complete and all(sum(r["campaign"] == name and r["transactions"] == count for r in rows) == args.seeds for name, count in counts.items())
    complete = complete and all(r["accepted"] + r["rejected"] == r["transactions"] and all(r["classes"]) for r in rows)
    passed = result.returncode == 0 and unchanged and complete and not warnings
    report = {
        "passed": passed, "exit_code": result.returncode,
        "artifact_unchanged": unchanged, "complete_campaigns": complete,
        "warnings_detected": warnings, "elapsed_seconds": elapsed,
        "elf": str(elf), "elf_sha256": elf_hash, "inputs_sha256": hashes,
        "configuration": vars(args), "command": command,
        "transactions": sum(r["transactions"] for r in rows),
        "accepted": sum(r["accepted"] for r in rows),
        "rejected": sum(r["rejected"] for r in rows), "campaigns": rows,
    }
    (output / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k: report[k] for k in ("passed", "transactions", "accepted", "rejected", "elapsed_seconds", "elf_sha256")}))
    if not passed:
        print(contents[-12000:], file=sys.stderr)
    return 0 if passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
