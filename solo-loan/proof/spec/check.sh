#!/bin/bash
# Checks the whole specification and prints the axioms of every theorem.
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
if grep -nE '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b' Model.lean Lemmas.lean Theorems.lean Examples.lean; then
  echo "forbidden word"; exit 1; fi
rm -f .lake/build/lib/lean/Audit.*                 # print the axioms every time
log=$(nice lake build </dev/null 2>&1) || { echo "$log"; exit 1; }
echo "$log" | tr '\n' ' ' | sed "s/info: /\n/g" | grep 'depend' | sed 's/^[^ ]* //; s/  */ /g'
used=$(echo "$log" | tr '\n' ' ' | grep -oE 'depends on axioms: \[[^]]*\]' | sed 's/.*\[//; s/\]//' | tr ', ' '\n\n' | sort -u | grep -v '^$' | tr '\n' ' ')
echo "axioms used: $used"
for n in $(grep -hoE '^theorem \w+' Theorems.lean Examples.lean | cut -d' ' -f2); do   # every theorem is listed
  grep -qE "^#print axioms (Examples\.)?$n\$" Audit.lean || { echo "not audited: $n"; exit 1; }; done
[ "$(grep -c '^#print' Audit.lean)" = "$(echo "$log" | grep -cE 'depends on axioms|does not depend')" ] || { echo "audit incomplete"; exit 1; }
for a in $used; do case $a in propext|Classical.choice|Quot.sound) ;; *) echo "unexpected axiom $a"; exit 1;; esac; done
echo "warnings: $(echo "$log" | grep -c '^warning' || true)"; echo "specification: ok"
