import VaultV1.Proofs.SourceSquadsConfigurationOwnerFirst
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceSquadsConfigurationPrefix

private theorem rawLoadNoDecl : findDecl ArtifactFrontier.source `LeanSVM.rawLoadU8 = none := by
  decide +kernel
private theorem rawLoadSize : loadOps.lookup `LeanSVM.rawLoadU8 = some .b1 := by
  decide +kernel

/-- The actual public creation continuation reads its custody index and
multisig duplicate marker before the four fixed Squads owner words. -/
theorem accepts (s : SvmState) (sp ix multisig : Ptr) (env : MonoEnv)
    (kont : MonoKont)
    (h105 : env.vars 105 = some (.scalar ix))
    (h19 : env.vars 19 = some (.scalar 1))
    (h343 : env.vars 343 = some .erased)
    (h42 : env.vars 42 = some (.scalar multisig))
    (h73 : env.vars 73 = some (.scalar 255))
    (marker : s.mem multisig = ABI.nonDupMarker) :
    ∃ next, MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_901 env kont ⟨s.mem,s.toMeta,sp⟩)
      (.running ArtifactFrontier.code_894 next kont ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 349 = some (.scalar (LeanSVM.Compiler.Proofs.loadBytes s.mem (ix + 1) .b1)) ∧
      next.vars 353 = some .erased ∧
      next.jps = env.jps ∧
      (∀ v, v < 347 → next.vars v = env.vars v) := by
  refine ⟨?next, ?trace, ?h349, ?h353, ?jps, ?frame⟩
  case trace =>
    refine .step (.letVal (by
      simp only [evalRhs,evalAtoms,evalAtom,h105,h19] <;> rfl)) ?_
    refine .step (.letVal
      (x := okVal (.scalar (LeanSVM.Compiler.Proofs.loadBytes s.mem (ix + 1) .b1)))
      (mc' := ⟨s.mem,s.toMeta,sp⟩) (by
        simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h343,
          rawLoadNoDecl,evalPrim,evalMemPrim,rtArgs,rawLoadSize,
          SourceHelpers.word_mask] <;> rfl)) ?_
    refine .step (.casesTake (by rfl)) ?_
    refine .step (.letVal
      (x := okVal (.scalar (LeanSVM.Compiler.Proofs.loadBytes s.mem multisig .b1)))
      (mc' := ⟨s.mem,s.toMeta,sp⟩) (by
        simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h42,
          rawLoadNoDecl,evalPrim,evalMemPrim,rtArgs,rawLoadSize,
          SourceHelpers.word_mask] <;> rfl)) ?_
    refine .step (.casesTake (by rfl)) ?_
    refine .step (.letVal (x := .scalar 1) (mc' := ⟨s.mem,s.toMeta,sp⟩) (by
      simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h73,
        evalPrim,SourceHelpers.word_mask,← svmState_readU8_eq_loadBytes,
        SvmState.readU8,marker,ABI.nonDupMarker] <;> rfl)) ?_
    refine .step (.casesTake (by rfl)) ?_
    exact .refl _
  case h349 =>
    simp only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte]
  case h353 =>
    simp only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte]
  case jps => rfl
  case frame =>
    intro v small
    simp only [SourceReserve.lookup_bind]
    have neq (n : Nat) (bound : 347 ≤ n) : v ≠ n := by
      intro eq
      exact (Nat.not_lt_of_ge bound) (eq ▸ small)
    simp only [neq 347 (by decide), neq 348 (by decide), neq 349 (by decide),
      neq 350 (by decide), neq 351 (by decide), neq 352 (by decide),
      neq 353 (by decide), neq 354 (by decide), ↓reduceIte]

end VaultV1.Proofs.SourceSquadsConfigurationPrefix
