#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p artifacts
rm -f artifacts/verified.sha256 artifacts/verified.json artifacts/verification-input.json
trap 'rm -f artifacts/verified.sha256 artifacts/verified.json' ERR
source scripts/profile.sh
export CARGO_TERM_COLOR=never PYTHONDONTWRITEBYTECODE=1
export LAKE="${LAKE:-lake}" NO_DNA=1
unset CARGO_TARGET_DIR
python3 scripts/verification-record.py start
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
  if [[ "$dir" == program ]]; then
    cargo build-sbf --arch v3 --manifest-path "$dir/Cargo.toml" -- --locked ${loan_features[@]+"${loan_features[@]}"}
  else
    cargo build-sbf --manifest-path "$dir/Cargo.toml" -- --locked
  fi
done
program=program/target/deploy/solo_loan.so
caller=tests/cpi-caller/target/deploy/solo_loan_cpi_caller.so
shasum -a 256 "$program" "$caller" | tee artifacts/candidate.sha256
for dir in program tests/cpi-caller tests; do
  cargo fmt --manifest-path "$dir/Cargo.toml" -- --check
  extra=()
  if [[ "$dir" != tests/cpi-caller ]]; then extra=(${loan_features[@]+"${loan_features[@]}"}); fi
  cargo clippy --locked --manifest-path "$dir/Cargo.toml" ${extra[@]+"${extra[@]}"} --all-targets -- -D warnings
done
python3 scripts/check-release.py
(cd spec-lean && "$LAKE" build)
python3 scripts/token-fixtures.py
for elf in spl_token-3.5.0.so pinocchio_token_program.so; do
  export LOAN_TOKEN="$PWD/artifacts/token-fixtures/$elf"
  echo "Testing with $elf"
  cargo test --locked --manifest-path tests/Cargo.toml ${loan_features[@]+"${loan_features[@]}"} --tests -- --show-output | tee "artifacts/$elf.txt"
  python3 - "artifacts/$elf.txt" <<'PY'
import re,sys,pathlib
out=pathlib.Path(sys.argv[1]).read_text()
for src in pathlib.Path('tests/tests').glob('*.rs'):
    names=re.findall(r'#\[test\]\s*fn (\w+)',src.read_text())
    if not names or any('test '+n+' ... ok' not in out for n in names):
        raise SystemExit('test omitted in '+str(src))
expected = 'DIFF seed=20261221 checked=1184 environment=35 reject_accept=[[198, 70], [101, 13], [99, 15], [180, 39], [90, 22], [87, 11], [68, 8], [112, 51], [4, 4], [4, 2], [4, 2]]'
if [line for line in out.splitlines() if line.startswith('DIFF ')] != [expected]:
    raise SystemExit('missing or incomplete differential comparisons')
required={'differential','decoding','rounding','wire_offsets','matrix','sequence_oracle','malformed_state',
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
scripts/squads-validator.sh | tee artifacts/squads-validator.txt
python3 scripts/squads-results.py artifacts/squads-results.json "$LOAN_PROFILE"
shasum -a 256 -c artifacts/candidate.sha256
python3 scripts/verification-record.py finish
echo "PASS $LOAN_PROFILE verification"
