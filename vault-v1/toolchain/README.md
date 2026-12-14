# Reviewed external lean-svm extension

Base: `45d738cfaafb16bf3f74604a7d660484d5b3a554`.
The SDK remains outside this repository. The exact local extension is
`lean-svm-cursor.patch`; its hash and patched-source hashes are in `lean-svm.json`.

The extension proves allocation-cursor independence for Rent, PDA and CPI calls
with identical memory. A new exact-memory syscall rule is guarded by the existing
whole-program `checkNoScratch` requirement. It does not broaden the generic
arbitrary-private-memory syscall gate. Four kernel regressions preserve unsupported
call rejection, private-CPI rejection, required-private-scratch rejection and the
SDK's arbitrary-handler counterexample. No new axioms or relaxed Lean proof limits
are used. Certificate replay traversal fuel rises from 512 to 4096; every candidate
still passes independent validation.

The original Vault calling convention required private result/argument slots and
still rejects under the patched strict checker. The adopted program instead uses
one 448-byte explicit workspace, disjoint Rent/Squads/initialization regions, and
only infallible outlined helpers. This is needed for the exact-memory route.

Reproduce in an external scratch directory:

1. Clone the specified SDK and check out the base revision.
2. Apply this patch with `git apply` (including the new regression module).
3. Run `python3 scripts/configure-toolchain.py /absolute/path/to/lean-svm` from
   the primitive directory. It verifies all source hashes before setting the
   external dependency paths and running `lake update`.
4. Run `scripts/verify.sh source` from the primitive directory.
5. Run strict compilation and the exact-artifact runtime checks described in
   `VERIFICATION.md`.

The manifest check rejects unexpected tracked or untracked SDK source changes.
This extension is local and is not represented as an accepted upstream release.
A passing compiler certificate has semantic premises that must be discharged
separately. The actual extraction's allocation-frontier readiness is now proved
in `ArtifactFrontier.lean`. Full source correspondence, machine spill admissibility
and final protocol/artifact composition remain open.
