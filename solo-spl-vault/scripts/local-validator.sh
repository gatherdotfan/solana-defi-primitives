#!/usr/bin/env bash
# Disposable loopback validator only; never reads the user's Solana CLI config.
set -euo pipefail
cd "$(dirname "$0")/.."
for tool in cargo cargo-build-sbf solana-test-validator solana-keygen curl python3; do
  command -v "$tool" >/dev/null || { echo "Missing tool: $tool" >&2; exit 1; }
done
port="${SOLO_VALIDATOR_PORT:-20899}"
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
python3 scripts/token-fixtures.py
export AUDIT_CLASSIC_TOKEN_SO="$PWD/artifacts/token-fixtures/spl_token-3.5.0.so"
run_dir="$(mktemp -d "$PWD/artifacts/local-validator.XXXXXX")"
echo "Local-only run artifacts: $run_dir"
NO_DNA=1 cargo build-sbf --manifest-path program/Cargo.toml -- --locked > "$run_dir/build.log" 2>&1
cargo build --locked --manifest-path tests/Cargo.toml --example local_validator >> "$run_dir/build.log" 2>&1
# cargo run locates the executable even with a customized Cargo target directory.
program_id="$(cargo run --quiet --locked --manifest-path tests/Cargo.toml --example local_validator -- --program-id)"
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
python3 - "$program_id" "$PWD/program/target/deploy/solo_spl_vault.so" "$run_dir/program.json" <<'PYTHON'
import base64, json, pathlib, sys
pubkey, elf, output = sys.argv[1:]
pathlib.Path(output).write_text(json.dumps({"pubkey": pubkey, "account": {
    "lamports": 1000000000, "owner": "BPFLoader2111111111111111111111111111111111",
    "executable": True, "rentEpoch": 0,
    "data": [base64.b64encode(pathlib.Path(elf).read_bytes()).decode(), "base64"]}}))
PYTHON
solana-test-validator --version > "$run_dir/versions.txt"
cargo-build-sbf --version >> "$run_dir/versions.txt"
validator_pid=""
cleanup() {
  if [[ -n "$validator_pid" ]]; then
    kill "$validator_pid" 2>/dev/null || true
    wait "$validator_pid" 2>/dev/null || true
  fi
}
trap cleanup EXIT
trap 'exit 130' INT
trap 'exit 143' TERM
solana-test-validator --config "$run_dir/cli.yml" --ledger "${run_dir#"$PWD/"}/ledger" \
  --bind-address 127.0.0.1 --rpc-port "$port" --faucet-port "$((port+2))" \
  --gossip-port "$((port+3))" --dynamic-port-range "$((port+10))-$((port+50))" \
  --mint "$mint" --account "$program_id" "$run_dir/program.json" \
  --bpf-program TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA "${AUDIT_CLASSIC_TOKEN_SO:?set classic token ELF}" \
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
cargo run --quiet --locked --manifest-path tests/Cargo.toml --example local_validator -- \
  "$port" "$run_dir/results.json" "$PWD/program/target/deploy/solo_spl_vault.so" | tee "$run_dir/lifecycle.log"
python3 - "$run_dir" <<'PYRESULT'
import json, pathlib, sys
root = pathlib.Path(sys.argv[1])
lines = (root / 'lifecycle.log').read_text().splitlines()
transactions = []
for line in lines:
    if line.startswith('signature='):
        signature, status = line[len('signature='):].split(' status=', 1)
        transactions.append({'signature': json.loads(signature), 'status': json.loads(status)})
assert any(line.startswith('PASS local validator') for line in lines)
assert len(transactions) == 21
assert len({t["signature"] for t in transactions}) == 21, "duplicate transaction signatures"
assert all(t["status"]["confirmationStatus"] in ("confirmed", "finalized") for t in transactions)
assert sum(t['status']['err'] is None for t in transactions) == 13
(root / 'results.json').write_text(json.dumps({'passed': True, 'transactions': transactions}, indent=2)+'\n')
PYRESULT
shasum -a 256 program/target/deploy/solo_spl_vault.so | tee "$run_dir/program.sha256"
echo "Complete; validator stopped on exit. Evidence: $run_dir"
