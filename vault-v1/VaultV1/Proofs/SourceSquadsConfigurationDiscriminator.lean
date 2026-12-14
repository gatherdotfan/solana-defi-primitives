import VaultV1.Proofs.SourceSquadsConfigurationHeaderLength
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceSquadsConfigurationDiscriminator
private theorem rawLoadNoDecl : findDecl ArtifactFrontier.source `LeanSVM.rawLoadU64 = none := by decide +kernel
private theorem rawLoadSize : loadOps.lookup `LeanSVM.rawLoadU64 = some .b8 := by decide +kernel

theorem accepts (s : SvmState) (sp multisig : Ptr) (env : MonoEnv) (kont : MonoKont)
    (h42 : env.vars 42 = some (.scalar multisig))
    (h182 : env.vars 182 = some (.scalar 88))
    (h387 : env.vars 387 = some .erased)
    (disc : s.readU64 (multisig + 88) = Squads.multisigDiscriminator) :
    ∃ next, MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_859 env kont ⟨s.mem,s.toMeta,sp⟩)
      (.running ArtifactFrontier.code_853 next kont ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 390 = some (.scalar (multisig + 88)) ∧
      next.vars 393 = some .erased ∧
      next.jps = env.jps ∧
      (∀ v, v < 390 → next.vars v = env.vars v) := by
  refine ⟨?next, ?trace, ?h390, ?h393, ?jps, ?frame⟩
  case trace =>
    refine .step (.letVal (by simp only [evalRhs,evalAtoms,evalAtom,h42,h182] <;> rfl)) ?_
    refine .step (.letVal (x := okVal (.scalar (LeanSVM.Compiler.Proofs.loadBytes s.mem (multisig + 88) .b8))) (mc' := ⟨s.mem,s.toMeta,sp⟩) (by simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h387,rawLoadNoDecl,evalPrim,evalMemPrim,rtArgs,rawLoadSize,SourceHelpers.word_mask] <;> rfl)) ?_
    refine .step (.casesTake (by rfl)) ?_
    repeat' first
      | exact .refl _
      | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
      | simp only [SourceHelpers.word_mask, ← svmState_readU64_eq_loadBytes, disc,
          Squads.multisigDiscriminator,boolW,beq_iff_eq,↓reduceIte]
  case h390 => simp only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte]
  case h393 => simp only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte]
  case jps => rfl
  case frame =>
    intro v small
    simp only [SourceReserve.lookup_bind]
    have neq (n : Nat) (bound : 390 ≤ n) : v ≠ n := by
      intro eq
      exact (Nat.not_lt_of_ge bound) (eq ▸ small)
    simp only [neq 390 (by decide),neq 391 (by decide),neq 392 (by decide),
      neq 393 (by decide),neq 394 (by decide),neq 395 (by decide),↓reduceIte]

theorem rejects (s : SvmState) (sp multisig : Ptr) (env : MonoEnv)
    (h42 : env.vars 42 = some (.scalar multisig))
    (h182 : env.vars 182 = some (.scalar 88))
    (h387 : env.vars 387 = some .erased)
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (disc : s.readU64 (multisig + 88) ≠ Squads.multisigDiscriminator) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_859 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  have disc' : s.readU64 (multisig + 88) ≠ (17028006032669504736 : UInt64) := by
    simpa [Squads.multisigDiscriminator] using disc
  refine .step (.letVal (by simp only [evalRhs,evalAtoms,evalAtom,h42,h182] <;> rfl)) ?_
  refine .step (.letVal (x := okVal (.scalar (LeanSVM.Compiler.Proofs.loadBytes s.mem (multisig + 88) .b8))) (mc' := ⟨s.mem,s.toMeta,sp⟩) (by simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h387,rawLoadNoDecl,evalPrim,evalMemPrim,rtArgs,rawLoadSize,SourceHelpers.word_mask] <;> rfl)) ?_
  refine .step (.casesTake (by rfl)) ?_
  repeat' first
    | exact .refl _
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | simp only [SourceHelpers.word_mask, ← svmState_readU64_eq_loadBytes, disc',
        boolW,beq_iff_eq,↓reduceIte]
  refine .step (.letVal (by
    simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h72] <;> rfl)) ?_
  repeat' first
    | exact .refl _
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
end VaultV1.Proofs.SourceSquadsConfigurationDiscriminator
