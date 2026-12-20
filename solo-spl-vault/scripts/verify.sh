#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p artifacts
export PROPTEST_RNG_SEED="${PROPTEST_RNG_SEED:-20261220}"
for manifest in program/Cargo.toml tests/cpi-caller/Cargo.toml; do
  NO_DNA=1 cargo build-sbf --manifest-path "$manifest" -- --locked
done
export SOLO_SPL_VAULT_CPI_SO="$PWD/tests/cpi-caller/target/deploy/solo_spl_vault_cpi_caller.so"
export SOLO_SPL_VAULT_SO="$PWD/program/target/deploy/solo_spl_vault.so"
for manifest in program/Cargo.toml tests/Cargo.toml tests/cpi-caller/Cargo.toml; do
  cargo fmt --manifest-path "$manifest" -- --check
  cargo clippy --locked --manifest-path "$manifest" --all-targets -- -D warnings
done
cargo test --locked --manifest-path tests/Cargo.toml
(cd spec-lean && "${LAKE:-lake}" build)
(cd spec-lean && "${LAKE:-lake}" env lean SoloSplVault.lean) | tee artifacts/axioms.txt
python3 - <<'PY'
import re
from pathlib import Path
text=Path('artifacts/axioms.txt').read_text()
assert 'sorryAx' not in text
lines=[line for line in text.splitlines() if 'axioms' in line]
assert len(lines)==8, lines
for line in lines:
    match=re.search(r'axioms: \[(.*?)\]',line)
    if match:
        assert {n.strip() for n in match[1].split(',') if n.strip()} <= {'propext','Classical.choice','Quot.sound'},line
    else:
        assert 'does not depend on any axioms' in line,line
assert not re.search(r'\b(sorry|axiom)\b',Path('spec-lean/SoloSplVault.lean').read_text())
PY
shasum -a 256 "$SOLO_SPL_VAULT_SO" "$SOLO_SPL_VAULT_CPI_SO" | tee artifacts/elf-sha256.txt
