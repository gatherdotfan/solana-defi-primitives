#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p artifacts
NO_DNA=1 cargo build-sbf --manifest-path program/Cargo.toml -- --locked
NO_DNA=1 cargo build-sbf --manifest-path tests/cpi-caller/Cargo.toml -- --locked
export SOLO_VAULT_CPI_SO="$PWD/tests/cpi-caller/target/deploy/solo_vault_cpi_caller.so"
export SOLO_VAULT_SO="$PWD/program/target/deploy/solo_vault.so"
cargo test --locked --manifest-path tests/Cargo.toml
(cd spec-lean && "${LAKE:-lake}" build)
(cd spec-lean && "${LAKE:-lake}" env lean SoloVault.lean) | tee artifacts/axioms.txt
python3 - <<'PYTHON'
import re
from pathlib import Path
text = Path("artifacts/axioms.txt").read_text()
assert "sorryAx" not in text
lines = [line for line in text.splitlines() if "axioms" in line]
assert len(lines) == 9, f"Expected nine theorem audits, got {len(lines)}"
for line in lines:
    match = re.search(r"axioms: \[(.*?)\]", line)
    if match:
        names = {name.strip() for name in match[1].split(",") if name.strip()}
        assert names <= {"propext", "Classical.choice", "Quot.sound"}, line
    else:
        assert "does not depend on any axioms" in line, line
source = Path("spec-lean/SoloVault.lean").read_text()
assert not re.search(r"\b(sorry|axiom)\b", source)
PYTHON
shasum -a 256 program/target/deploy/solo_vault.so tests/cpi-caller/target/deploy/solo_vault_cpi_caller.so
