import VaultV1.Proofs.SourceSquadsConfigurationZeroAll
import VaultV1.Proofs.SourceInstructionsBounds
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
open VaultV1.Proofs.SourceInstructionsBounds
namespace VaultV1.Proofs.SourceSquadsConfigurationThreshold
private theorem rawLoadNoDecl : findDecl ArtifactFrontier.source `LeanSVM.rawLoadU16 = none := by decide +kernel
private theorem rawLoadSize : loadOps.lookup `LeanSVM.rawLoadU16 = some .b2 := by decide +kernel

theorem accepts (s : SvmState) (sp data : Ptr) (env : MonoEnv) (kont : MonoKont)
    (h390 : env.vars 390 = some (.scalar data))
    (h339 : env.vars 339 = some (.scalar 72))
    (h414 : env.vars 414 = some .erased)
    (threshold : s.readU16 (data + 72) = 2) :
    ∃ next, MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_833 env kont ⟨s.mem,s.toMeta,sp⟩)
      (.running ArtifactFrontier.code_827 next kont ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 419 = some .erased ∧
      next.jps = env.jps ∧
      (∀ v, v < 416 → next.vars v = env.vars v) := by
  refine ⟨?next, ?trace, ?h419, ?jps, ?frame⟩
  case trace =>
    refine .step (.letVal (by simp only [evalRhs,evalAtoms,evalAtom,h390,h339] <;> rfl)) ?_
    refine .step (.letVal (x := okVal (.scalar (LeanSVM.Compiler.Proofs.loadBytes s.mem (data + 72) .b2))) (mc' := ⟨s.mem,s.toMeta,sp⟩) (by simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h414,rawLoadNoDecl,evalPrim,evalMemPrim,rtArgs,rawLoadSize,SourceHelpers.word_mask] <;> rfl)) ?_
    refine .step (.casesTake (by rfl)) ?_
    repeat' first
      | exact .refl _
      | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
      | simp only [SourceHelpers.word_mask, ← svmState_readU16_eq_loadBytes,half_mask,
          threshold,boolW,beq_iff_eq,↓reduceIte]
  case h419 => simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte]
  case jps => rfl
  case frame =>
    intro v small
    simp only [SourceReserve.lookup_bind]
    have neq (n : Nat) (bound : 416 ≤ n) : v ≠ n := by
      intro eq
      exact (Nat.not_lt_of_ge bound) (eq ▸ small)
    simp only [neq 416 (by decide),neq 417 (by decide),neq 418 (by decide),
      neq 419 (by decide),neq 420 (by decide),neq 421 (by decide),↓reduceIte]

theorem rejects (s : SvmState) (sp data : Ptr) (env : MonoEnv)
    (h390 : env.vars 390 = some (.scalar data))
    (h339 : env.vars 339 = some (.scalar 72))
    (h414 : env.vars 414 = some .erased)
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (threshold : s.readU16 (data + 72) ≠ 2) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_833 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  refine .step (.letVal (by simp only [evalRhs,evalAtoms,evalAtom,h390,h339] <;> rfl)) ?_
  refine .step (.letVal (x := okVal (.scalar (LeanSVM.Compiler.Proofs.loadBytes s.mem (data + 72) .b2))) (mc' := ⟨s.mem,s.toMeta,sp⟩) (by simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h414,rawLoadNoDecl,evalPrim,evalMemPrim,rtArgs,rawLoadSize,SourceHelpers.word_mask] <;> rfl)) ?_
  refine .step (.casesTake (by rfl)) ?_
  repeat' first
    | exact .refl _
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
  refine .step (.casesTake (by
    have neq : (s.readU16 (data + 72)).toUInt64 ≠ (2 : UInt16).toUInt64 := by
      intro eq
      exact threshold (UInt16.toUInt64_inj.mp eq)
    have neqb : ((s.readU16 (data + 72)).toUInt64 == (2 : UInt16).toUInt64) = false :=
      beq_eq_false_iff_ne.mpr neq
    simp only [casesTarget,SourceReserve.lookup_bind,
      ← svmState_readU16_eq_loadBytes,half_mask,neqb,boolW] <;> rfl)) ?_
  refine .step (.letVal (by
    simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h72] <;> rfl)) ?_
  repeat' first
    | exact .refl _
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
end VaultV1.Proofs.SourceSquadsConfigurationThreshold
