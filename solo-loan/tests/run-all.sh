#!/usr/bin/env bash
# Builds the program and its helpers, then runs every test file on the compiled program.
#   ./run-all.sh            JOBS=2 test files at the same time; a file needs up to about 1 GB of memory
#   LOAN_TREASURY=address         tests the mainnet build with this treasury. Type it by hand, never copy it from lib.rs
# All ten files run on Token program p-token-1.0.0 (what mainnet and devnet run), eight of them also on two others.
# Not in here: run-validator.sh (a real validator), guide/run.sh (the samples of the guide), plant.py (mistakes on purpose).
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
export FIXTURES="$here/../artifacts/token-fixtures" LOGS="${LOGS:-$here/target/logs}"
export LOAN_PROGRAM="${LOAN_PROGRAM:-$here/../program/target/deploy/solo_loan.so}"
export LOAN_ATA="$FIXTURES/spl_associated_token_account-1.1.1.so"
mkdir -p "$LOGS"
network=devnet; [[ -z "${LOAN_TREASURY:-}" ]] || network=mainnet
(cd "$here/../program" && cargo build-sbf --arch v3 --tools-version v1.56 -- --features "$network" --locked)
(cd "$here/relay" && cargo build-sbf --arch v3 --tools-version v1.56 -- --locked)
(cd "$here/example-vault" && cargo build-sbf --arch v3 --tools-version v1.56 -- --features "$network" --locked)
shasum -a 256 "$LOAN_PROGRAM"
cd "$here"
cargo test --locked --lib # the answer key itself
cargo test --locked --tests --no-run --message-format json | python3 -c 'import json, sys
for line in sys.stdin:
    x = json.loads(line)
    if x.get("executable") and x["target"]["kind"] == ["test"]: print(x["target"]["name"], x["executable"])' > "$LOGS/list"
[[ "$(wc -l < "$LOGS/list")" -eq 10 ]] || { echo "not ten test files"; exit 1; }
one() {
  log="$LOGS/$1-$3.log"
  code=0
  LOAN_TOKEN="$FIXTURES/$1.so" nice "$2" --test-threads=2 > "$log" 2>&1 || code=$?
  result="$(grep '^test result' "$log" | tail -1 | cut -c1-60)"
  echo "$1 $3: exit $code, ${result:-NO RESULT}"
  [[ $code == 0 && "$result" == "test result: ok."* ]]
}
export -f one
{
  while read -r name file; do echo "p-token-1.0.0 $file $name"; done < "$LOGS/list"
  for token in spl_token-3.5.0 pinocchio_token_program; do
    while read -r name file; do
      [[ $name == slots || $name == races ]] || echo "$token $file $name"
    done < "$LOGS/list"
  done
} | xargs -P "${JOBS:-2}" -L 1 bash -c 'one "$@"' one && echo "ALL PASS" || { echo "SOMETHING FAILED"; exit 1; }
