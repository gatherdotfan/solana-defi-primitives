import VaultV1.Proofs.SourceSquadsConfigurationTag
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceSquadsConfigurationTagChoice
private theorem decEqNoDecl : findDecl ArtifactFrontier.source `UInt8.decEq = none := by decide +kernel
private theorem decEqOp : scalarBinOps.lookup `UInt8.decEq =
  some (fun a b => boolW ((a &&& 255) == (b &&& 255))) := by rfl

theorem zero (s : SvmState) (sp workspace : Ptr) (env : MonoEnv) (kont : MonoKont)
    (h6 : env.vars 6 = some (.scalar workspace))
    (h168 : env.vars 168 = some (.scalar 24))
    (h425 : env.vars 425 = some (.scalar 0))
    (h28 : env.vars 28 = some (.scalar 0)) :
    ∃ next, MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_821 env kont ⟨s.mem,s.toMeta,sp⟩)
      (.running ArtifactFrontier.code_816 next kont ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 428 = some (.scalar (workspace + 24)) ∧
      next.vars 430 = some (.scalar 95) ∧
      next.jps = env.jps ∧
      (∀ v, v < 428 → next.vars v = env.vars v) := by
  refine ⟨?next, ?trace, ?h428, ?h430, ?jps, ?frame⟩
  case trace =>
    refine .step (.letVal (by simp only [evalRhs,evalAtoms,evalAtom,h6,h168] <;> rfl)) ?_
    refine .step (.letVal (by
      simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h425,h28,
        decEqNoDecl,evalPrim,decEqOp] <;> rfl)) ?_
    refine .step (.casesTake (by rfl)) ?_
    refine .step (.letVal (by rfl)) ?_
    exact .refl _
  case h428 => simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte,
      SourceHelpers.word_mask]
  case h430 => simp only [SourceReserve.lookup_bind,↓reduceIte] <;> rfl
  case jps => rfl
  case frame =>
    intro v small
    simp only [SourceReserve.lookup_bind]
    have neq (n : Nat) (bound : 428 ≤ n) : v ≠ n := by
      intro eq
      exact (Nat.not_lt_of_ge bound) (eq ▸ small)
    simp only [neq 428 (by decide),neq 429 (by decide),neq 430 (by decide),↓reduceIte]

theorem one (s : SvmState) (sp workspace : Ptr) (env : MonoEnv) (kont : MonoKont)
    (h6 : env.vars 6 = some (.scalar workspace))
    (h168 : env.vars 168 = some (.scalar 24))
    (h425 : env.vars 425 = some (.scalar 1))
    (h28 : env.vars 28 = some (.scalar 0)) :
    ∃ next, MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_821 env kont ⟨s.mem,s.toMeta,sp⟩)
      (.running ArtifactFrontier.code_816 next kont ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 428 = some (.scalar (workspace + 24)) ∧
      next.vars 430 = some (.scalar 127) ∧
      next.jps = env.jps ∧
      (∀ v, v < 428 → next.vars v = env.vars v) := by
  refine ⟨?next, ?trace, ?h428, ?h430, ?jps, ?frame⟩
  case trace =>
    refine .step (.letVal (by simp only [evalRhs,evalAtoms,evalAtom,h6,h168] <;> rfl)) ?_
    refine .step (.letVal (by
      simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h425,h28,
        decEqNoDecl,evalPrim,decEqOp] <;> rfl)) ?_
    refine .step (.casesTake (by rfl)) ?_
    refine .step (.letVal (by rfl)) ?_
    exact .refl _
  case h428 => simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte,
      SourceHelpers.word_mask]
  case h430 => simp only [SourceReserve.lookup_bind,↓reduceIte] <;> rfl
  case jps => rfl
  case frame =>
    intro v small
    simp only [SourceReserve.lookup_bind]
    have neq (n : Nat) (bound : 428 ≤ n) : v ≠ n := by
      intro eq
      exact (Nat.not_lt_of_ge bound) (eq ▸ small)
    simp only [neq 428 (by decide),neq 429 (by decide),neq 430 (by decide),↓reduceIte]
end VaultV1.Proofs.SourceSquadsConfigurationTagChoice
