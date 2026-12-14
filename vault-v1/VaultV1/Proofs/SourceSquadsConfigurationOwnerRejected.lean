import VaultV1.Proofs.SourceSquadsConfigurationRejected
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceSquadsConfigurationRejected
private theorem rawLoadNoDecl64 : findDecl ArtifactFrontier.source `LeanSVM.rawLoadU64 = none := by decide +kernel
private theorem rawLoadSize64 : loadOps.lookup `LeanSVM.rawLoadU64 = some .b8 := by decide +kernel

theorem rejects_owner_first (s : SvmState) (sp multisig : Ptr) (env : MonoEnv)
    (h42 : env.vars 42 = some (.scalar multisig))
    (h284 : env.vars 284 = some (.scalar 40))
    (h353 : env.vars 353 = some .erased)
    (h289 : env.vars 289 = some (.scalar Err.illegalOwner))
    (w0 : s.readU64 (multisig + 40) ≠ 0x6823e247cec48106) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_894 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.illegalOwner,s.mem,s.toMeta⟩) := by
  refine .step (.letVal (by simp only [evalRhs,evalAtoms,evalAtom,h42,h284] <;> rfl)) ?_
  refine .step (.letVal (x := okVal (.scalar (LeanSVM.Compiler.Proofs.loadBytes s.mem (multisig + 40) .b8))) (mc' := ⟨s.mem,s.toMeta,sp⟩) (by simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h353,rawLoadNoDecl64,evalPrim,evalMemPrim,rtArgs,rawLoadSize64,SourceHelpers.word_mask] <;> rfl)) ?_
  refine .step (.casesTake (by rfl)) ?_
  repeat' first
    | exact .refl _
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | simp only [SourceHelpers.word_mask, ← svmState_readU64_eq_loadBytes, w0, boolW, beq_iff_eq, ↓reduceIte]
  refine .step (.letVal (by simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h289] <;> rfl)) ?_
  repeat' first
    | exact .refl _
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_

theorem rejects_owner_second (s : SvmState) (sp multisig : Ptr) (env : MonoEnv)
    (h355 : env.vars 355 = some (.scalar (multisig + 40)))
    (h11 : env.vars 11 = some (.scalar 8))
    (h358 : env.vars 358 = some .erased)
    (h289 : env.vars 289 = some (.scalar Err.illegalOwner))
    (w1 : s.readU64 (multisig + 48) ≠ 0x09af87c85e55b1b8) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_888 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.illegalOwner,s.mem,s.toMeta⟩) := by
  have w1' : s.readU64 (multisig + 40 + 8) ≠ 0x09af87c85e55b1b8 := by
    simpa [UInt64.add_assoc] using w1
  refine .step (.letVal (by simp only [evalRhs,evalAtoms,evalAtom,h355,h11] <;> rfl)) ?_
  refine .step (.letVal (x := okVal (.scalar (LeanSVM.Compiler.Proofs.loadBytes s.mem (multisig + 40 + 8) .b8))) (mc' := ⟨s.mem,s.toMeta,sp⟩) (by simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h358,rawLoadNoDecl64,evalPrim,evalMemPrim,rtArgs,rawLoadSize64,SourceHelpers.word_mask] <;> rfl)) ?_
  refine .step (.casesTake (by rfl)) ?_
  repeat' first
    | exact .refl _
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | simp only [SourceHelpers.word_mask, ← svmState_readU64_eq_loadBytes, w1', boolW, beq_iff_eq, ↓reduceIte]
  refine .step (.letVal (by simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h289] <;> rfl)) ?_
  repeat' first
    | exact .refl _
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_

theorem rejects_owner_third (s : SvmState) (sp multisig : Ptr) (env : MonoEnv)
    (h355 : env.vars 355 = some (.scalar (multisig + 40)))
    (h161 : env.vars 161 = some (.scalar 16))
    (h364 : env.vars 364 = some .erased)
    (h289 : env.vars 289 = some (.scalar Err.illegalOwner))
    (w2 : s.readU64 (multisig + 56) ≠ 0xf5a36cb6fb7efc2e) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_882 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.illegalOwner,s.mem,s.toMeta⟩) := by
  have w2' : s.readU64 (multisig + 40 + 16) ≠ 0xf5a36cb6fb7efc2e := by
    simpa [UInt64.add_assoc, UInt64.reduceAdd] using w2
  refine .step (.letVal (by simp only [evalRhs,evalAtoms,evalAtom,h355,h161] <;> rfl)) ?_
  refine .step (.letVal (x := okVal (.scalar (LeanSVM.Compiler.Proofs.loadBytes s.mem (multisig + 40 + 16) .b8))) (mc' := ⟨s.mem,s.toMeta,sp⟩) (by simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h364,rawLoadNoDecl64,evalPrim,evalMemPrim,rtArgs,rawLoadSize64,SourceHelpers.word_mask] <;> rfl)) ?_
  refine .step (.casesTake (by rfl)) ?_
  repeat' first
    | exact .refl _
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | simp only [SourceHelpers.word_mask, ← svmState_readU64_eq_loadBytes, w2', boolW, beq_iff_eq, ↓reduceIte]
  refine .step (.letVal (by simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h289] <;> rfl)) ?_
  repeat' first
    | exact .refl _
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_

theorem rejects_owner_fourth (s : SvmState) (sp multisig : Ptr) (env : MonoEnv)
    (h355 : env.vars 355 = some (.scalar (multisig + 40)))
    (h168 : env.vars 168 = some (.scalar 24))
    (h370 : env.vars 370 = some .erased)
    (h289 : env.vars 289 = some (.scalar Err.illegalOwner))
    (w3 : s.readU64 (multisig + 64) ≠ 0xa8b79cacd468bf2f) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_876 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.illegalOwner,s.mem,s.toMeta⟩) := by
  have w3' : s.readU64 (multisig + 40 + 24) ≠ 0xa8b79cacd468bf2f := by
    simpa [UInt64.add_assoc, UInt64.reduceAdd] using w3
  refine .step (.letVal (by simp only [evalRhs,evalAtoms,evalAtom,h355,h168] <;> rfl)) ?_
  refine .step (.letVal (x := okVal (.scalar (LeanSVM.Compiler.Proofs.loadBytes s.mem (multisig + 40 + 24) .b8))) (mc' := ⟨s.mem,s.toMeta,sp⟩) (by simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h370,rawLoadNoDecl64,evalPrim,evalMemPrim,rtArgs,rawLoadSize64,SourceHelpers.word_mask] <;> rfl)) ?_
  refine .step (.casesTake (by rfl)) ?_
  repeat' first
    | exact .refl _
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | simp only [SourceHelpers.word_mask, ← svmState_readU64_eq_loadBytes, w3', boolW, beq_iff_eq, ↓reduceIte]
  refine .step (.letVal (by simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h289] <;> rfl)) ?_
  repeat' first
    | exact .refl _
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
end VaultV1.Proofs.SourceSquadsConfigurationRejected
