#!/usr/bin/env bash
# Builds the proofs about the Rust and audits them.
# Usage: check.sh PROGRAM_FOLDER            everything, then the axioms of every theorem
#        check.sh PROGRAM_FOLDER Module ... only these modules, no audit
# What the theorems say is in README.md.
# Compiled files go to artifacts/code (or $OUT).
set -euo pipefail
[ $# -ge 1 ] || { echo 'usage: check.sh PROGRAM_FOLDER [Module ...]' >&2; exit 1; }
program="$(cd "$1" && pwd)"; shift
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/../.." && pwd)"
spec="$root/proof/spec"
out="${OUT:-$root/artifacts/code}"
aeneas="$root/artifacts/refine/backends/lean"
[ -d "$aeneas" ] || { echo 'run proof/setup.sh first' >&2; exit 1; }

# The proofs must be about the present source, and the assumptions about the present lib.rs.
(cd "$program/src" && shasum -a 256 -c --status "$here/Core/sources.sha256") || {
  echo 'the program changed since the last extraction: read lib.rs against Solana.lean, then run extract.sh' >&2; exit 1; }
grep -q '^overflow-checks = true' "$program/Cargo.toml" || { echo 'the release build must check overflows' >&2; exit 1; }

mkdir -p "$out/Core"
LEAN_PATH="$out:$aeneas/.lake/build/lib/lean"
for p in "$aeneas"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$p"; done
export LEAN_PATH PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"

# In the order of their imports. Everything after Core is written by hand.
mine=(Solana Bytes View Network Rules Money Decide Step PayOut Cancel Claim Repay Refund Accept Create Examples Whole History Life Gains WayOut Main Lives)
# The theorems that a reader should know. Their axioms are printed one by one.
main=(run_is_step step_runs not_a_loan history_life
  only_these_people exact_amounts only_with_permission who_has_what who_gets_what_really made_and_accepted no_fakes
  always_enough maker_can_cancel lender_can_claim anybody_can_repay sol_can_be_paid usdc_can_be_paid rest_can_be_refunded always_a_way_out out_means_paid
  machine_solana machine_live every_life)

folder() { case $1 in Model|Lemmas|Theorems) echo "$spec";; *) echo "$here";; esac; }
compile() {                                    # fails on any error and on any `sorry`
  local log="$out/$1.log" t=$SECONDS
  if ! (cd "$(folder "$1")" && nice lean -R . -o "$out/$1.olean" -i "$out/$1.ilean" "$1.lean") >"$log" 2>&1; then
    grep -v '^$' "$log" | head -80; echo "failed: $1"; exit 1; fi
  if grep -q "declaration uses .*sorry" "$log"; then echo "$1 uses sorry"; exit 1; fi
  echo "$1 $((SECONDS - t)) s"
}
if [ $# -gt 0 ]; then for m in "$@"; do compile "$m"; done; exit 0; fi

if grep -nE '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|debug\.)\b' "$here"/*.lean; then
  echo 'forbidden word' >&2; exit 1; fi
for f in "$here"/*.lean; do m="$(basename "$f" .lean)"
  [[ " ${mine[*]} " == *" $m "* ]] || { echo "not in the list of check.sh: $m" >&2; exit 1; }; done
rm -f "$out"/*.olean "$out"/Core/*.olean
for m in Core/Types Core/Funs Model Lemmas Theorems "${mine[@]}"; do compile "$m"; done

# Every theorem, also the small ones, may use only the three standard axioms of Lean.
{ for m in "${mine[@]}"; do echo "import $m"; done
  cat <<'LEAN'
open Lean Elab Command in
run_cmd liftCoreM do
  let env ← getEnv
  let mine := ((← IO.getEnv "MINE").getD "").splitOn " " |>.map String.toName
  let mut n := 0
  let mut used : NameSet := {}
  for i in [0:env.header.moduleNames.size] do
    if mine.contains env.header.moduleNames[i]! then
      for info in env.header.moduleData[i]!.constants do
        if info matches .thmInfo _ then
          n := n + 1
          for a in ← collectAxioms info.name do
            used := used.insert a
            unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do throwError "{info.name} uses {a}"
  logInfo m!"theorems: {n}, axioms: {used.toList}"
LEAN
  for t in "${main[@]}"; do echo "#print axioms Code.$t"; done
} >"$out/Audit.lean"
MINE="${mine[*]}" nice lean "$out/Audit.lean" | tee "$out/Audit.log"
grep -q 'theorems: [1-9]' "$out/Audit.log" && ! grep -q 'error' "$out/Audit.log" || exit 1
[ "$(grep -c "' depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$out/Audit.log")" = "${#main[@]}" ] || { echo 'a main theorem is missing' >&2; exit 1; }
echo 'code: ok'
