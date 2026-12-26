#!/usr/bin/env bash
# Runs the loan on a real validator on this computer, in a private folder, and stops it again.
#   ./run-validator.sh loan   [part]      examples/local_validator.rs; part: first, rent, life, races,
#                                         wallets, all, or the name of a scene
#   ./run-validator.sh squads [folder]    examples/squads.mjs; the folder holds squads-v4.so and config.json
# RULES=today (default): the network rules that mainnet has now, as far as this validator knows them.
# RULES=tomorrow: every rule that this validator knows.
# The validator always starts with the old rent of 6960 per byte. After 80 blocks the network lowers it, to
# the 2575 of mainnet today, or to the last announced step of 696.
# LOAN_PROGRAM, LOAN_TOKEN and LOAN_ATA name other files, with absolute paths.
# Never reads the user's Solana settings or keys, and connects to nothing outside this computer.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
artifacts="${ARTIFACTS:-$here/../artifacts}"
export LOAN_PROGRAM="${LOAN_PROGRAM:-$here/../program/target/deploy/solo_loan.so}"
export LOAN_TOKEN="${LOAN_TOKEN:-$artifacts/token-fixtures/p-token-1.0.0.so}"
export LOAN_ATA="${LOAN_ATA:-$artifacts/token-fixtures/spl_associated_token_account-1.1.1.so}"
what="${1:-loan}"; extra="${2:-}"
port="${PORT:-41899}"
rules="${RULES:-today}"
run="$(mktemp -d "${TMPDIR:-/tmp}/loan-validator.XXXXXX")"
pid=""
stop() {
  status=$?
  if [[ -n "$pid" ]]; then
    kill "$pid" 2>/dev/null || true
    wait "$pid" 2>/dev/null || true
    if kill -0 "$pid" 2>/dev/null || nc -z 127.0.0.1 "$port" 2>/dev/null; then
      echo "THE VALIDATOR IS STILL THERE: $pid"; status=1
    else
      echo "validator $pid stopped, port $port is free"
    fi
  fi
  rm -rf "$run"
  exit "$status"
}
trap stop EXIT
trap 'exit 130' INT TERM
python3 - "$port" <<'PY'
import socket, sys
p = int(sys.argv[1])
for kind, ports in [(socket.SOCK_STREAM, [p, p+1, p+2]), (socket.SOCK_DGRAM, range(p+3, p+51))]:
    for x in ports:
        with socket.socket(socket.AF_INET, kind) as s:
            s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1) # closed connections of the last run
            s.bind(('127.0.0.1', x))
PY
(cd "$here" && nice cargo build --quiet --offline -j 2 --example local_validator)
bin="$(cd "$here" && cargo build --quiet --offline --example local_validator --message-format json |
  python3 -c 'import json,sys
for l in sys.stdin:
    x = json.loads(l)
    if x.get("executable") and x["target"]["name"] == "local_validator": print(x["executable"])')"
read -r program mint issuer < <("$bin" genesis "$run")
cat > "$run/cli.yml" <<YML
json_rpc_url: http://127.0.0.1:$port
websocket_url: ws://127.0.0.1:$((port+1))
keypair_path: $run/issuer.json
commitment: confirmed
YML
args=()
if [[ "$rules" == today ]]; then
  while read -r id _; do
    [[ "$id" == "#" ]] || args+=(--deactivate-feature "$id")
  done < "$here/examples/mainnet-inactive-features.txt"
fi
rent=Ftxb3ZKq7aNqgxDBbP7EonvR2RszZk9ctjdsTX38kQaz # SIMD-0437-3: 2575
[[ "$rules" == today ]] || rent=mZdnRh9T2EbDNvqKjkCR3bvo5c816tJaojtE9Xs7iuY # SIMD-0437-5: 696
# A feature that waits for the next epoch: 9 bytes, the first of them 0.
echo "{\"pubkey\":\"$rent\",\"account\":{\"lamports\":1000000000,\"data\":[\"AAAAAAAAAAAA\",\"base64\"],
  \"owner\":\"Feature111111111111111111111111111111111111\",\"executable\":false,\"rentEpoch\":0}}" > "$run/rent.json"
args+=(--slots-per-epoch 80 --deactivate-feature "$rent" --account "$rent" "$run/rent.json")
if [[ "$what" == squads ]]; then
  squads="$(cd "${extra:-$artifacts/squads}" && pwd)"
  args+=(--bpf-program SQDS4ep65T869zMMBKyuUq6aD6EgTu8psMjkvj52pCf "$squads/squads-v4.so"
    --account BSTq9w3kZwNwpBXJEvTZz2G9ZTNyKBvoSeXMvwb4cNZr "$squads/config.json")
fi
# A relative ledger: the path of its socket must stay short.
cd "$run"
nice solana-test-validator --config cli.yml --ledger ledger --bind-address 127.0.0.1 --rpc-port "$port" \
  --faucet-port "$((port+2))" --gossip-port "$((port+3))" --dynamic-port-range "$((port+10))-$((port+50))" \
  --mint "$issuer" --account "$mint" mint.json --upgradeable-program "$program" "$LOAN_PROGRAM" none \
  --bpf-program TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA "$LOAN_TOKEN" \
  --bpf-program ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL "$LOAN_ATA" \
  ${args[@]+"${args[@]}"} --quiet > validator.log 2>&1 &
pid=$!
ready=""
for _ in $(seq 1 120); do
  kill -0 "$pid" 2>/dev/null || break
  if curl --silent --noproxy '*' --max-time 1 -H 'Content-Type: application/json' \
    --data '{"jsonrpc":"2.0","id":1,"method":"getSlot","params":[{"commitment":"confirmed"}]}' "http://127.0.0.1:$port" |
    grep -qE '"result":([5-9]|[0-9]{2,})'; then ready=1; break; fi # programs work after the first slots
  sleep 0.5
done
[[ -n "$ready" ]] || { cat validator.log; echo "the validator does not start"; exit 1; }
echo "$(solana-test-validator --version), rules of $rules, program $(shasum -a 256 "$LOAN_PROGRAM" | cut -c1-16)"
if [[ "$what" == squads ]]; then
  echo "Squads program $(shasum -a 256 "$squads/squads-v4.so" | cut -c1-16)"
  SQUADS_PROGRAM="$squads/squads-v4.so" SQUADS_MODULES="${SQUADS_MODULES:-$here/squads}" node "$here/examples/squads.mjs" "$port" "$run/issuer.json"
else
  "$bin" "$port" "$run" ${extra:+"$extra"}
fi
