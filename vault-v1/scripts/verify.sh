#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
verify_script="$PWD/scripts/verify.sh"
mode="${1:-release}"
lean_svm_dir="$(python3 scripts/check-toolchain.py)"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-/tmp/defi-primitives-review.dIuJle/runtime-target}"
case " ${RUSTFLAGS:-} " in
  *" -Dwarnings "*) ;;
  *) export RUSTFLAGS="${RUSTFLAGS:+$RUSTFLAGS }-Dwarnings" ;;
esac
case "$mode" in
  source)
    # Check the proof-backed compiler extension and its regression theorems.
    python3 - "$lean_svm_dir" <<'PYSDK'
import subprocess
import sys
subprocess.run([
    "lake", "build", "--wfail", "lean-svm", "LeanSVM.Compiler.VaultCursorRegression"
], cwd=sys.argv[1], check=True)
PYSDK
    # Check every shipped module, including a proof omitted from the root imports.
    python3 - <<'PY'
from pathlib import Path
import subprocess
modules = ["VaultV1"] + [
    ".".join(path.with_suffix("").parts)
    for path in sorted(Path("VaultV1").rglob("*.lean"))
]
subprocess.run(["lake", "build", "--wfail", *modules], check=True)
PY
    cargo fmt --manifest-path tests/Cargo.toml --check
    cargo check --manifest-path tests/Cargo.toml --tests --locked --offline
    cargo fmt --manifest-path local-validator/Cargo.toml --check
    cargo check --manifest-path local-validator/Cargo.toml --tests --locked --offline
    ;;
  runtime)
    # This verifies the selected ELF's behavior; it does not certify translation.
    if [[ -z "${SQUADS_V4_ELF:-}" || ! -f "$SQUADS_V4_ELF" ]]; then
      echo "Set SQUADS_V4_ELF to the pinned-source production-feature Squads ELF." >&2
      exit 1
    fi
    python3 - "$SQUADS_V4_ELF" <<'PYSQUADS'
import hashlib
from pathlib import Path
import sys

expected = "26e2ba150db168da272b350b01aac45f20d2f3443fa4cebb9a0eb406c49b4769"
actual = hashlib.sha256(Path(sys.argv[1]).read_bytes()).hexdigest()
if actual != expected:
    raise SystemExit(f"Pinned Squads ELF mismatch: expected {expected}, got {actual}")
print(f"Pinned Squads ELF SHA-256: {actual}")
PYSQUADS
    cargo test --manifest-path tests/Cargo.toml --locked --offline
    ;;
  local)
    python3 scripts/local-validator.py
    ;;
  release)
    "$verify_script" source
    staging="$(mktemp -d "${TMPDIR:-/tmp}/vault-v1-release.XXXXXX")"
    trap 'rm -rf "$staging"' EXIT
    lake env "$lean_svm_dir/.lake/build/bin/lean-svm" build \
      VaultV1.Program VaultV1.entrypoint -o "$staging/vault-v1.so" \
      --certify --certify-strict --certify-artifact "$staging/certificate.artifact"
    VAULT_V1_ELF="$staging/vault-v1.so" "$verify_script" runtime
    VAULT_V1_ELF="$staging/vault-v1.so" "$verify_script" local
    # Source certification alone is not the complete protocol proof gate.
    echo "Source-to-artifact, inbound CPI and production dependency verification are still open." >&2
    exit 1
    ;;
  *)
    echo "Usage: $0 [source|runtime|local|release]" >&2
    exit 2
    ;;
esac
