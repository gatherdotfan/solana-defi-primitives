#!/usr/bin/env bash
# Disposable loopback validator only; never reads the user's Solana CLI config.
set -euo pipefail
cd "$(dirname "$0")/.."
rm -f artifacts/squads-results.json
source scripts/profile.sh
for tool in cargo cargo-build-sbf solana-test-validator solana-keygen curl python3; do
  command -v "$tool" >/dev/null || { echo "Missing tool: $tool" >&2; exit 1; }
done
port="${SOLO_VALIDATOR_PORT:-26899}"
python3 - "$port" <<'PY'
import socket, sys
port = int(sys.argv[1])
assert 1024 <= port <= 65000
for kind, ports in [(socket.SOCK_STREAM, [port, port+1, port+2]),
                    (socket.SOCK_DGRAM, [port+3, *range(port+10, port+51)])]:
    for number in ports:
        with socket.socket(socket.AF_INET, kind) as sock:
            sock.bind(('127.0.0.1', number))
PY
mkdir -p artifacts
(cd tests/squads && npm ci --ignore-scripts --no-audit --no-fund && node fetch-fixtures.mjs)
python3 scripts/token-fixtures.py
export AUDIT_ATA_SO="$PWD/artifacts/token-fixtures/spl_associated_token_account-1.1.1.so"
export AUDIT_CLASSIC_TOKEN_SO="$PWD/artifacts/token-fixtures/spl_token-3.5.0.so"
run_dir="$(mktemp -d "$PWD/artifacts/squads-validator.XXXXXX")"
validator_pid=""
cleanup() {
  if [[ -n "$validator_pid" ]]; then
    kill "$validator_pid" 2>/dev/null || true
    wait "$validator_pid" 2>/dev/null || true
  fi
  rm -rf "$run_dir"
}
trap cleanup EXIT
trap 'exit 130' INT
trap 'exit 143' TERM
echo "Local-only run artifacts: $run_dir"
NO_DNA=1 cargo build-sbf --arch v3 --manifest-path program/Cargo.toml -- --locked ${loan_features[@]+"${loan_features[@]}"} > "$run_dir/build.log" 2>&1
cargo build --locked --manifest-path tests/Cargo.toml ${loan_features[@]+"${loan_features[@]}"} --example local_validator >> "$run_dir/build.log" 2>&1
# cargo run locates the executable even with a customized Cargo target directory.
program_id="$(cargo run --quiet --locked --manifest-path tests/Cargo.toml ${loan_features[@]+"${loan_features[@]}"} --example local_validator -- --program-id)"
solana-keygen new --no-bip39-passphrase --silent --outfile "$run_dir/mint.json" >/dev/null
mint="$(solana-keygen pubkey "$run_dir/mint.json")"
cat > "$run_dir/cli.yml" <<CONFIG
json_rpc_url: http://127.0.0.1:$port
websocket_url: ws://127.0.0.1:$((port+1))
keypair_path: $run_dir/mint.json
commitment: confirmed
CONFIG
# Load the exact ELF as an immutable loader-v2 genesis account. This avoids
# depending on test-validator's upgradeable-program authority conventions.
python3 - "$program_id" "$PWD/program/target/deploy/solo_loan.so" "$run_dir/program.json" <<'PYTHON'
import base64, json, pathlib, sys
pubkey, elf, output = sys.argv[1:]
pathlib.Path(output).write_text(json.dumps({"pubkey": pubkey, "account": {
    "lamports": 1000000000, "owner": "BPFLoader2111111111111111111111111111111111",
    "executable": True, "rentEpoch": 0,
    "data": [base64.b64encode(pathlib.Path(elf).read_bytes()).decode(), "base64"]}}))
PYTHON
solana-test-validator --version > "$run_dir/versions.txt"
cargo-build-sbf --version >> "$run_dir/versions.txt"
usdc=$(cargo run --quiet --locked --manifest-path tests/Cargo.toml ${loan_features[@]+"${loan_features[@]}"} --example local_validator -- --mint)
python3 - "$usdc" "$run_dir/usdc.json" <<'PY'
import base64,json,sys
json.dump(dict(pubkey=sys.argv[1],account=dict(lamports=2000000,owner='TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA',executable=False,rentEpoch=0,data=[base64.b64encode(bytes(82)).decode(),'base64'])),open(sys.argv[2],'w'))
PY
solana-test-validator --config "$run_dir/cli.yml" --ledger "${run_dir#"$PWD/"}/ledger" \
  --bind-address 127.0.0.1 --rpc-port "$port" --faucet-port "$((port+2))" \
  --gossip-port "$((port+3))" --dynamic-port-range "$((port+10))-$((port+50))" \
  --mint "$mint" --account "$program_id" "$run_dir/program.json" \
  --bpf-program TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA "${AUDIT_CLASSIC_TOKEN_SO:?set classic token ELF}" \
  --account "$usdc" "$run_dir/usdc.json" --bpf-program ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL "$PWD/artifacts/token-fixtures/spl_associated_token_account-1.1.1.so" \
  --bpf-program SQDS4ep65T869zMMBKyuUq6aD6EgTu8psMjkvj52pCf "$PWD/artifacts/squads/squads-v4.so" \
  --account BSTq9w3kZwNwpBXJEvTZz2G9ZTNyKBvoSeXMvwb4cNZr "$PWD/artifacts/squads/config.json" \
  --quiet > "$run_dir/validator.log" 2>&1 &
validator_pid=$!
ready=false
for _ in $(seq 1 90); do
  kill -0 "$validator_pid" 2>/dev/null || { cat "$run_dir/validator.log" >&2; exit 1; }
  if curl --silent --noproxy '*' --max-time 1 -H 'Content-Type: application/json' \
    --data '{"jsonrpc":"2.0","id":1,"method":"getHealth"}' "http://127.0.0.1:$port" | python3 -c 'import json,sys; sys.exit(json.load(sys.stdin).get("result") != "ok")' 2>/dev/null; then
    ready=true; break
  fi
  sleep 1
done
[[ "$ready" == true ]] || { echo 'Validator readiness timeout' >&2; exit 1; }
node tests/squads/lifecycle.mjs "$port" | tee "$run_dir/lifecycle.log"
python3 scripts/squads-results.py artifacts/squads-results.json "$LOAN_PROFILE"
