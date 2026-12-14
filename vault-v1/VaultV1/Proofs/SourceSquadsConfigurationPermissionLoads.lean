import VaultV1.Proofs.SourceSquadsConfigurationMemberKeysRest
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceSquadsConfigurationPermissionLoads
private theorem rawLoadNoDecl : findDecl ArtifactFrontier.source `LeanSVM.rawLoadU8 = none := by decide +kernel
private theorem rawLoadSize : loadOps.lookup `LeanSVM.rawLoadU8 = some .b1 := by decide +kernel

theorem loads (s : SvmState) (sp first second third : Ptr) (env : MonoEnv) (kont : MonoKont)
    (h322 : env.vars 322 = some (.scalar first))
    (h324 : env.vars 324 = some (.scalar second))
    (h326 : env.vars 326 = some (.scalar third))
    (h335 : env.vars 335 = some .erased) :
    ∃ next, MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_727 env kont ⟨s.mem,s.toMeta,sp⟩)
      (.running ArtifactFrontier.code_717 next kont ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 336 = some (.scalar 32) ∧
      next.vars 339 = some (.scalar (s.readU8 (first + 32)).toUInt64) ∧
      next.vars 343 = some (.scalar (s.readU8 (second + 32)).toUInt64) ∧
      next.vars 347 = some (.scalar (s.readU8 (third + 32)).toUInt64) ∧
      next.vars 348 = some .erased ∧
      (∀ v, v < 336 → next.vars v = env.vars v) := by
  refine ⟨?next, ?trace, ?h336, ?h339, ?h343, ?h347, ?h348, ?frame⟩
  case trace =>
    refine .step (.letVal (by rfl)) ?_
    refine .step (.letVal (by
      simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h322] <;> rfl)) ?_
    refine .step (.letVal (x := okVal (.scalar (LeanSVM.Compiler.Proofs.loadBytes s.mem (first + 32) .b1))) (mc' := ⟨s.mem,s.toMeta,sp⟩) (by simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h335,rawLoadNoDecl,evalPrim,evalMemPrim,rtArgs,rawLoadSize,SourceHelpers.word_mask] <;> rfl)) ?_
    refine .step (.casesTake (by rfl)) ?_
    refine .step (.letVal (by
      simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h324] <;> rfl)) ?_
    refine .step (.letVal (x := okVal (.scalar (LeanSVM.Compiler.Proofs.loadBytes s.mem (second + 32) .b1))) (mc' := ⟨s.mem,s.toMeta,sp⟩) (by simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,rawLoadNoDecl,evalPrim,evalMemPrim,rtArgs,rawLoadSize,SourceHelpers.word_mask] <;> rfl)) ?_
    refine .step (.casesTake (by rfl)) ?_
    refine .step (.letVal (by
      simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h326] <;> rfl)) ?_
    refine .step (.letVal (x := okVal (.scalar (LeanSVM.Compiler.Proofs.loadBytes s.mem (third + 32) .b1))) (mc' := ⟨s.mem,s.toMeta,sp⟩) (by simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,rawLoadNoDecl,evalPrim,evalMemPrim,rtArgs,rawLoadSize,SourceHelpers.word_mask] <;> rfl)) ?_
    refine .step (.casesTake (by rfl)) ?_
    exact .refl _
  case h336 => simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
  case h339 => simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte,
      ← svmState_readU8_eq_loadBytes]
  case h343 => simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte,
      ← svmState_readU8_eq_loadBytes]
  case h347 => simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte,
      ← svmState_readU8_eq_loadBytes]
  case h348 => simp only [SourceReserve.lookup_bind,↓reduceIte]
  case frame =>
    intro v small
    simp only [SourceReserve.lookup_bind]
    have neq (n : Nat) (bound : 336 ≤ n) : v ≠ n := by
      intro eq
      exact (Nat.not_lt_of_ge bound) (eq ▸ small)
    simp only [neq 336 (by decide),neq 337 (by decide),neq 338 (by decide),
      neq 339 (by decide),neq 340 (by decide),neq 341 (by decide),
      neq 342 (by decide),neq 343 (by decide),neq 344 (by decide),
      neq 345 (by decide),neq 346 (by decide),neq 347 (by decide),
      neq 348 (by decide),↓reduceIte]
end VaultV1.Proofs.SourceSquadsConfigurationPermissionLoads
