#!/usr/bin/env bash
# Takes the samples out of the developer guide, unchanged, builds them and runs them on the compiled loan program.
#   ./run.sh             everything, on three Token programs
#   ./run.sh one LABEL TOKENFILE [test arguments]     only the tests (mutate.py uses this)
# LOAN_PROGRAM: another loan program. GUIDE: another guide. OUT: another folder for the samples and logs.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
fixtures="$here/../../artifacts/token-fixtures"
out="${OUT:-$here/target/guide}"
export GUIDE_DIR="$out" GUIDE_RS="$out/guide.rs" GUIDE_TERMS="$out/example_terms.txt"
export LOAN_PROGRAM="${LOAN_PROGRAM:-$here/../../program/target/deploy/solo_loan.so}"
export LOAN_ATA="$fixtures/spl_associated_token_account-1.1.1.so"
export HAND_PROGRAM="${HAND_PROGRAM:-$here/hand/target/deploy/hand.so}"
if [[ "${1:-}" == one ]]; then
  label="$2"; export LOAN_TOKEN="$fixtures/$3"; shift 3
  cd "${CRATE:-$here}"
  code=0
  nice -n 15 cargo test --offline --locked -j 2 --test guide -- --test-threads=2 --nocapture "$@" > "$out/$label.log" 2>&1 || code=$?
  echo "$label: exit $code, $(grep '^test result' "$out/$label.log" | tail -1)"
  exit "$code"
fi
python3 -I "$here/extract.py" "${GUIDE:-$here/../../docs/INTEGRATION.md}" "$out"
for c in client client-new client-nostd; do
  (cd "$here/$c" && touch src/lib.rs && nice -n 15 cargo build --offline --locked -j 2)
done
(cd "$here/hand" && touch src/lib.rs && nice -n 15 cargo build-sbf --arch v3 --tools-version v1.56 --offline -- -j 2 --locked)
rm -f "$here/hand/target/deploy/hand-keypair.json" # made by the tool, never used
(cd "$here" && nice -n 15 cargo test --offline --locked -j 4 --test guide --no-run)
jobs=()
for k in p-token-1.0.0 spl_token-3.5.0 pinocchio_token_program; do "$here/run.sh" one "$k" "$k.so" & jobs+=($!); done
bad=0
for j in "${jobs[@]}"; do wait "$j" || bad=1; done
exit "$bad"
