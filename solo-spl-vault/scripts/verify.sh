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
python3 scripts/token-fixtures.py | tee artifacts/token-elf-sha256.txt
export SOLO_SPL_ATA_SO="$PWD/artifacts/token-fixtures/spl_associated_token_account-1.1.1.so"
for token_elf in spl_token-3.5.0.so pinocchio_token_program.so; do
  export SOLO_SPL_TOKEN_SO="$PWD/artifacts/token-fixtures/$token_elf"
  export AUDIT_CLASSIC_TOKEN_SO="$SOLO_SPL_TOKEN_SO"
  echo "Executing complete suite against $token_elf"
  cargo test --locked --manifest-path tests/Cargo.toml
done
(cd spec-lean && "${LAKE:-lake}" build)
(cd spec-lean && "${LAKE:-lake}" env lean SoloSplVault.lean) | tee artifacts/axioms.txt
python3 - <<'PY'
import re
from pathlib import Path
text=Path('artifacts/axioms.txt').read_text()
assert 'sorryAx' not in text
lines=[line for line in text.splitlines() if 'axioms' in line]
source=Path('spec-lean/SoloSplVault.lean').read_text()
declared=set(re.findall(r'^theorem\s+(\w+)', source, re.MULTILINE))
required={'immutable','no_reinitialization','authorization','conservation',
          'destination_confinement','positive_transfer','mint_confinement','trace_immutable',
          'creation_authorization','step_wellFormed','trace_wellFormed','trace_conservation',
          'withdrawal_ledger_correspondence','configBytes_length','step_bytes_immutable',
          'trace_bytes_immutable','creation_records_recipient_owner',
          'recipient_owner_confinement','changed_recipient_owner_rejected'}
assert required <= declared, required - declared
reported=[re.search(r"'SoloSplVault\.(\w+)'",line).group(1) for line in lines]
assert len(reported)==len(set(reported)), 'duplicate axiom reports'
assert set(reported)==declared, (declared-set(reported),set(reported)-declared)
for line in lines:
    match=re.search(r'axioms: \[(.*?)\]',line)
    if match:
        assert {n.strip() for n in match[1].split(',') if n.strip()} <= {'propext','Classical.choice','Quot.sound'},line
    else:
        assert 'does not depend on any axioms' in line,line
assert not re.search(r'\b(sorry|axiom)\b',Path('spec-lean/SoloSplVault.lean').read_text())
PY
shasum -a 256 "$SOLO_SPL_VAULT_SO" "$SOLO_SPL_VAULT_CPI_SO" | tee artifacts/elf-sha256.txt
