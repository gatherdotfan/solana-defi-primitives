#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export CARGO_TERM_COLOR=never PYTHONDONTWRITEBYTECODE=1
export LAKE="${LAKE:-lake}" NO_DNA=1
unset CARGO_TARGET_DIR
mkdir -p artifacts
rm -f artifacts/verified.sha256
for tool in cargo rustc solana-test-validator solana-keygen python3 curl shasum "$LAKE"; do
  command -v "$tool" >/dev/null || { echo "Missing $tool" >&2; exit 1; }
done
rustc -V | grep '^rustc 1.100.0 '
cargo -V | grep '^cargo 1.100.0 '
cargo build-sbf --version | tee artifacts/sbf-version.txt
grep -Fx 'cargo-build-sbf 4.1.0' artifacts/sbf-version.txt
grep -Fx 'platform-tools v1.54' artifacts/sbf-version.txt
grep -Fx 'rustc 1.89.0' artifacts/sbf-version.txt
solana-test-validator --version | grep '^solana-test-validator 4.1.2 '
(cd spec-lean && "$LAKE" --version | grep 'Lean version 4.36.0)')
python3 scripts/test-verification.py
for dir in program tests/cpi-caller; do
  cargo build-sbf --manifest-path "$dir/Cargo.toml" -- --locked
done
program=program/target/deploy/solo_loan.so
caller=tests/cpi-caller/target/deploy/solo_loan_cpi_caller.so
shasum -a 256 "$program" "$caller" | tee artifacts/candidate.sha256
for dir in program tests/cpi-caller tests; do
  cargo fmt --manifest-path "$dir/Cargo.toml" -- --check
  cargo clippy --locked --manifest-path "$dir/Cargo.toml" --all-targets -- -D warnings
done
python3 scripts/token-fixtures.py
for elf in spl_token-3.5.0.so pinocchio_token_program.so; do
  export LOAN_TOKEN="$PWD/artifacts/token-fixtures/$elf"
  echo "Testing with $elf"
  cargo test --locked --manifest-path tests/Cargo.toml --tests | tee "artifacts/$elf.txt"
  python3 - "artifacts/$elf.txt" <<'PY'
import re,sys,pathlib
out=pathlib.Path(sys.argv[1]).read_text()
for src in pathlib.Path('tests/tests').glob('*.rs'):
    names=re.findall(r'#\[test\]\s*fn (\w+)',src.read_text())
    if not names or any('test '+n+' ... ok' not in out for n in names):
        raise SystemExit('test omitted in '+str(src))
required={'decoding','rounding','wire_offsets','matrix','sequence_oracle','malformed_state',
          'fallback_and_freeze','mock_squads','nested','adverse','limits_and_prefunding',
          'serialization_and_aliases','live_destination_changes_and_retries',
          'one_second_and_replacement','separate_refund_and_sweep','malformed_wire_runtime'}
if any('test '+n+' ... ok' not in out for n in required):
    raise SystemExit('runtime gates missing')
PY
done
(cd spec-lean && "$LAKE" build && python3 ../scripts/axioms.py)
scripts/local-validator.sh | tee artifacts/validator.txt
python3 scripts/validator-results.py artifacts/validator.txt artifacts/validator-results.json
shasum -a 256 -c artifacts/candidate.sha256
cp artifacts/candidate.sha256 artifacts/verified.sha256
echo 'PASS local verification'
