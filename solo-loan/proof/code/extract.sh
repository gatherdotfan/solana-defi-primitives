#!/usr/bin/env bash
# Translates logic.rs and actions.rs, unchanged, to Lean: Core/Types.lean and Core/Funs.lean.
# Usage: extract.sh PROGRAM_FOLDER     (the folder with Cargo.toml and src/)
# Needs proof/setup.sh to have run. The hashes of the sources go to Core/sources.sha256.
set -euo pipefail
[ $# = 1 ] || { echo 'usage: extract.sh PROGRAM_FOLDER' >&2; exit 1; }
program="$(cd "$1" && pwd)"
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/../.." && pwd)"
T="$root/artifacts/refine"
[ -d "$T" ] || { echo 'run proof/setup.sh first' >&2; exit 1; }
# Aeneas treats an overflow as a panic, so the real build must do the same.
grep -q '^overflow-checks = true' "$program/Cargo.toml" || { echo 'the release build must check overflows' >&2; exit 1; }

W="$(mktemp -d)"; trap 'rm -rf "$W"' EXIT
mkdir "$W/src"
cp "$program/src/logic.rs" "$program/src/actions.rs" "$W/src/"
printf '#![no_std]\npub mod actions;\npub mod logic;\n' >"$W/src/lib.rs"
printf '[package]\nname = "loan_core"\nversion = "0.1.0"\nedition = "2021"\n[workspace]\n' >"$W/Cargo.toml"
cd "$W"
export RUSTUP_HOME="$T/rustup" CARGO_HOME="$T/cargo" RUSTUP_TOOLCHAIN=nightly-2026-11-25
export PATH="$T/rustup/toolchains/nightly-2026-11-25-aarch64-apple-darwin/bin:$PATH"
nice "$T/charon" cargo --preset aeneas --sysroot default --start-from crate::actions::run --dest-file core.llbc -- --offline
nice "$T/aeneas" -backend lean -no-progress-bar -checks -split-files core.llbc | tee aeneas.log
if grep -qi 'error' aeneas.log; then echo 'aeneas reported errors' >&2; exit 1; fi
if ls ./*External* >/dev/null 2>&1; then echo 'something was left without a definition' >&2; exit 1; fi

mkdir -p "$here/Core"
mv Types.lean Funs.lean "$here/Core/"
# check.sh compares these. lib.rs is not translated, but Solana.lean describes it line by line.
(cd "$program/src" && shasum -a 256 logic.rs actions.rs lib.rs) >"$here/Core/sources.sha256"
echo "extracted from $program"
