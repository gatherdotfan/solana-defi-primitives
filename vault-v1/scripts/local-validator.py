#!/usr/bin/env python3
"""Run signed transactions on an isolated local Agave validator and retain evidence."""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
SQUADS_SHA256 = "26e2ba150db168da272b350b01aac45f20d2f3443fa4cebb9a0eb406c49b4769"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    squads = Path(os.environ.get("SQUADS_V4_ELF", "missing-squads-elf")).resolve()
    vault = Path(os.environ.get("VAULT_V1_ELF", ROOT / "build/vault-v1.so")).resolve()
    if not squads.is_file() or digest(squads) != SQUADS_SHA256:
        raise SystemExit("SQUADS_V4_ELF must match the pinned production-feature local build")
    if not vault.is_file():
        raise SystemExit("VAULT_V1_ELF does not exist")
    validator = shutil.which("solana-test-validator")
    if validator is None:
        raise SystemExit("solana-test-validator is required; LiteSVM is not a substitute")
    parent = ROOT / "build/local-validator"
    parent.mkdir(parents=True, exist_ok=True)
    output = Path(tempfile.mkdtemp(prefix=datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ-"), dir=parent))
    inputs = [vault, squads, Path(validator).resolve(), Path(__file__).resolve(),
              *sorted((ROOT / "local-validator").glob("*.rs")),
              ROOT / "local-validator/Cargo.toml", ROOT / "local-validator/Cargo.lock"]
    hashes = {str(path): digest(path) for path in inputs}
    command = ["cargo", "test", "--manifest-path", "local-validator/Cargo.toml",
               "--locked", "--offline", "--", "--nocapture"]
    env = os.environ.copy()
    flags = env.get("RUSTFLAGS", "")
    if "-Dwarnings" not in flags.split():
        flags += " -Dwarnings"
    env.update({"VAULT_LOCAL_EVIDENCE": str(output / "validator"),
                "VAULT_V1_ELF": str(vault), "SQUADS_V4_ELF": str(squads),
                "RUSTFLAGS": flags,
                "CARGO_TARGET_DIR": env.get("CARGO_TARGET_DIR", "/tmp/vault-v1-local-validator-target"),
                "NO_DNA": "1"})
    print(f"Local validator evidence: {output}", flush=True)
    start = time.monotonic()
    with (output / "run.log").open("w") as log:
        result = subprocess.run(command, cwd=ROOT, env=env, stdout=log, stderr=subprocess.STDOUT)
    log = (output / "run.log").read_text()
    transactions_path = output / "validator/transactions.json"
    transactions = json.loads(transactions_path.read_text()) if transactions_path.exists() else []
    unchanged = all(path.is_file() and digest(path) == hashes[str(path)] for path in inputs)
    rejected = sum(tx["transaction"]["meta"]["err"] is not None for tx in transactions)
    signatures = {tx["signature"] for tx in transactions}
    complete = (len(transactions) == 30 and len(signatures) == 30 and rejected == 6
                and "LOCAL_VALIDATOR_PASS transactions=30" in log
                and (output / "validator/final-accounts.json").is_file())
    report = {"passed": result.returncode == 0 and unchanged and complete,
              "exit_code": result.returncode, "inputs_unchanged": unchanged,
              "complete": complete, "transactions": len(transactions), "rejected": rejected,
              "elapsed_seconds": time.monotonic() - start, "command": command,
              "inputs_sha256": hashes, "evidence": str(output),
              "scope": "Loopback Agave; programs and Squads global config loaded at genesis; fresh signed transactions; no deployment or immutability claim"}
    (output / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))
    if not report["passed"]:
        print(log[-12000:])
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
