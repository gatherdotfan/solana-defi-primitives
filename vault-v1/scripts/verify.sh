#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mode="${1:-release}"
lean_svm_dir="$(python3 scripts/check-toolchain.py)"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-/tmp/defi-primitives-review.dIuJle/runtime-target}"
export RUSTFLAGS="${RUSTFLAGS:+$RUSTFLAGS }-Dwarnings"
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
    ;;
  runtime)
    # This verifies the selected ELF's behavior; it does not certify translation.
    if [[ -z "${SQUADS_V4_ELF:-}" || ! -f "$SQUADS_V4_ELF" ]]; then
      echo "Set SQUADS_V4_ELF to the pinned-source production-feature Squads ELF." >&2
      exit 1
    fi
    cargo test --manifest-path tests/Cargo.toml --locked --offline
    ;;
  release)
    "$0" source
    staging="$(mktemp -d "${TMPDIR:-/tmp}/vault-v1-release.XXXXXX")"
    trap 'rm -rf "$staging"' EXIT
    lake env "$lean_svm_dir/.lake/build/bin/lean-svm" build \
      VaultV1.Program VaultV1.entrypoint -o "$staging/vault-v1.so" \
      --certify --certify-strict --certify-artifact "$staging/certificate.artifact"
    VAULT_V1_ELF="$staging/vault-v1.so" "$0" runtime
    # Source certification alone is not the complete protocol proof gate.
    echo "Source-to-artifact, inbound CPI and production dependency verification are still open." >&2
    exit 1
    ;;
  *)
    echo "Usage: $0 [source|runtime|release]" >&2
    exit 2
    ;;
esac
