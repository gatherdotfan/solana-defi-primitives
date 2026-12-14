# Independent compiler-boundary review — 2026-12-14

## Result

No soundness defect was identified in the reviewed cursor extension or the shared-buffer layout. The strict compiler run was independently reproduced and produced byte-identical ELF and certificate files. This is **not yet an end-to-end theorem for the Vault program**: source correspondence, allocation-frontier readiness, machine spill admissibility, and final proof composition remain separate obligations.

This review did not edit the SDK or program and did not rerun the Rust/runtime suite. It inspected the actual patch, checked the four kernel regression theorems, and independently regenerated the strict artifacts.

## Checked evidence

- SDK base: `45d738cfaafb16bf3f74604a7d660484d5b3a554`.
- Patch SHA256: `2f6d1a6d5079492395ff5525c4a7672f2bcc55c5fd7a967f0632405dc39a5e85`.
- The external checkout's changed-file set and all four source hashes match `toolchain/lean-svm.json`. `scripts/check-toolchain.py` passes. `Runtime.lean` and `Input.lean` have no differences from the pinned base.
- Direct `lean -DwarningAsError=true LeanSVM/Compiler/VaultCursorRegression.lean` passes: four regression theorems, no unconstrained existentials, and only `propext`, `Classical.choice`, and `Quot.sound`. The printed axiom census also passes for `exactMemorySyscall_sound`, `checkCursorNodeABI_sound`, and `validateCursorProgramABI_sound_at`.
- A fresh `--certify --certify-strict` build produced **1,295 instructions, six helpers, a 568-byte machine frame, 44 spills, and zero heap allocation**. The 10,696-byte ELF and 375-byte certificate are byte-identical to the existing strict artifacts.
- ELF SHA256: `49fe8f6977bfbb1fae6d865c9ad295cfdfb3faa347a46d8d9550b634ba37c2a8`.
- Certificate SHA256: `f172d6ad833ebbdc2e6f1e97d389c95595ce039dd93cfa7a1429bea43c209b38`.
- Independent output directory: `/tmp/vault-independent-certificate.iVbFlH`.

## Patch and buffer assessment

The new Rent/PDA/CPI lemmas prove independence from the allocation cursor **at identical memory**. They cover failure branches and do not assume successful calls. The CPI argument is appropriate for the unchanged runtime model: its handler receives memory and an invocation, not the allocation cursor.

`LowerABIEndToEnd.exactMemorySyscall_sound` uses `LowerEffects.respects_empty`, whose premise gives equality of the two complete memories. Its use in `checkCursorNodeABI_sound` remains under the `SafeCode` check, and the whole-program `validateCursorProgramABICert` still requires `checkNoScratch`. The generic `LowerCursorDisplaced.checkSafeSyscallABI` remains limited to clock/log calls. The negative CPI privacy theorem remains checked. There is no newly asserted arbitrary-private-memory CPI contract.

Increasing replay traversal fuel from 512 to 4096 changes certificate construction capacity. Candidates still pass independent validation; this does not increase Lean proof limits or relax a soundness premise.

The public entrypoint allocates one 448-byte workspace. Its regions are disjoint and aligned: Rent `[0,24)`, Squads `[24,184)`, and initialization `[184,448)`. The called `At` bodies do not allocate another workspace. Initialization's reusable 168-byte CPI adapter ends exactly at the end of its 264-byte region. Rent/Squads proof adaptation now supplies explicit-buffer frames and unchanged stack/CPI-handler/rent metadata. Runtime pointer geometry and the remaining whole-program composition are still necessary.

## Obligations that strict CLI acceptance does not discharge

1. **Lean handler to extracted Mono semantics.** `EntrypointSemantics.SourceCorrespondence` (`LeanSVM/Compiler/EntrypointSemantics.lean:74`) requires every actual `runEntry` execution to have a matching `MonoHalts` witness and `OutputRep`. `LowerExtract.extractForLower_bound` binds the extracted declarations to the environment's LCNF syntax; it is not that semantic theorem. No concrete `SourceCorrespondence VaultV1.entrypoint ...` proof was found during this review. Prove it for the exact extracted program used by the certificate, rather than assuming it as the desired final correctness statement.

2. **Actual allocation-frontier reachability.** `LowerABIEndToEnd.Cursor.ReachableFrontierAt` (`LowerCursorCore.lean:52`) quantifies over every reachable Mono state. At relevant allocation sites it requires `mc.sp = x.initStackSp + UInt64.ofNat (4096 * depth)`. The single-workspace refactor reduces the obligation but does not itself prove the quantified premise. Tie the proof to the exact extracted program and certificate nodes.

3. **Machine spills remain private memory even when ABI scratch is absent.** `checkNoScratch` excludes source-to-IR private argument/result slots; the compiled machine program still has **44 spills**. `ProgramEndToEnd.MachineAdmissible` (`ProgramEndToEnd.lean:872`) requires frame/depth bounds, disjoint saved spill regions, ordinary access separation, and `SyscallAdmissible` at every reached syscall. `SyscallAdmissible` (`:815`) requires a `SpillFrame` contract under arbitrary differences in private spill bytes. Thus the new identical-memory CPI cursor lemma does not discharge machine-level CPI privacy. Prove site-specific framing using the actual pinned native System handler and descriptor/account geometry; arbitrary CPI handlers remain outside that guarantee.

4. **Compose the exact artifact theorem.** `CertifiedEndToEnd.validated_stackAlloc_refines_machine` accepts `MonoHalts`, cursor refinement conditions, optimization/machine validation, and `MachineAdmissible`; it does not independently create those hypotheses. The familiar `compileEntrypointCertified_refines` theorem also requires source correspondence and runtime representation/admissibility, and its non-cursor refinement conditions cannot simply be substituted for this artifact's cursor path. Compose the appropriate cursor theorem, source correspondence, protocol theorems, and exact image binding. The fresh byte match establishes reproducibility of the checked CLI output, not completion of those missing proofs.

The sidecar binds canonical artifact digests and policy flags. It is not a self-contained replacement for the source, extracted Mono program, replay evidence, semantic premises, or kernel proof chain. Keep the release gate closed until those obligations and the independent deployment/runtime assumptions are addressed.
