#!/usr/bin/env bash
# Install the pinned Charon/Aeneas toolchain for the Solo Loan proofs.
# Apple Silicon only.
# Requires Lean 4.36 (commit 611c117) and rustup on PATH. Installs privately
# under artifacts/refine; nothing outside this directory is modified.
set -euo pipefail
cd "$(dirname "$0")/.."
[[ "$(uname -sm)" == "Darwin arm64" ]]
D="$PWD/artifacts/refine"
[[ ! -e "$D" && ! -L "$D" && ! -L artifacts ]] || { echo "artifacts/refine already exists" >&2; exit 1; }
lean --version | grep -F 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
mkdir -p "$D"
export CARGO_HOME="$D/cargo" RUSTUP_HOME="$D/rustup" MATHLIB_CACHE_DIR="$D/cache"
cd "$D"
fetch() {
  local url="$1" file="$2" sha="$3"
  [[ -f "$file" ]] || curl --fail --location --retry 3 "$url" -o "$file"
  echo "$sha  $file" | shasum -a 256 -c -
  tar xf "$file"
}
fetch https://github.com/AeneasVerif/charon/releases/download/nightly-2026.12.21/charon-macos-aarch64.tar.gz charon.tar.gz 74a966935e3e84f65dfcf02dee1044285b741b98fb24c35e49fb3e61f3fd4d91
fetch https://github.com/AeneasVerif/aeneas/releases/download/nightly-2026.12.22-6aaefc2/aeneas-macos-aarch64.tar.gz aeneas-macos-aarch64.tar.gz 51798f32c5e2db773696590a8d83199102883920b433c994b3c961bde4a36acb
rustup toolchain install nightly-2026-11-25 --profile minimal -c rustc-dev -c rust-src --no-self-update
export RUSTUP_TOOLCHAIN=nightly-2026-11-25
cargo fetch --manifest-path ../../program/Cargo.toml --locked
cd backends/lean
lake exe cache get
lake build
