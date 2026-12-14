import VaultV1.Proofs.SourceSquadsConfigurationOwnerAll
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceSquadsConfigurationHeader
private theorem rawLoadNoDecl : findDecl ArtifactFrontier.source `LeanSVM.rawLoadU8 = none := by decide +kernel
private theorem rawLoadSize : loadOps.lookup `LeanSVM.rawLoadU8 = some .b1 := by decide +kernel
private theorem decEqNoDecl : findDecl ArtifactFrontier.source `UInt8.decEq = none := by decide +kernel
private theorem decEqOp : scalarBinOps.lookup `UInt8.decEq =
  some (fun a b => boolW ((a &&& 255) == (b &&& 255))) := by rfl

theorem accepts_executable (s : SvmState) (sp multisig : Ptr) (env : MonoEnv)
    (kont : MonoKont)
    (h42 : env.vars 42 = some (.scalar multisig))
    (h278 : env.vars 278 = some (.scalar 3))
    (h376 : env.vars 376 = some .erased)
    (h28 : env.vars 28 = some (.scalar 0))
    (executable : s.mem (multisig + 3) = 0) :
    ∃ next, MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_870 env kont ⟨s.mem,s.toMeta,sp⟩)
      (.running ArtifactFrontier.code_865 next kont ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 382 = some .erased ∧
      next.jps = env.jps ∧
      (∀ v, v < 379 → next.vars v = env.vars v) := by
  refine ⟨?next, ?trace, ?h382, ?jps, ?frame⟩
  case trace =>
    refine .step (.letVal (by simp only [evalRhs,evalAtoms,evalAtom,h42,h278] <;> rfl)) ?_
    refine .step (.letVal
      (x := okVal (.scalar (LeanSVM.Compiler.Proofs.loadBytes s.mem (multisig + 3) .b1)))
      (mc' := ⟨s.mem,s.toMeta,sp⟩) (by
        simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h376,
          rawLoadNoDecl,evalPrim,evalMemPrim,rtArgs,rawLoadSize,
          SourceHelpers.word_mask] <;> rfl)) ?_
    refine .step (.casesTake (by rfl)) ?_
    refine .step (.letVal (x := .scalar 1) (mc' := ⟨s.mem,s.toMeta,sp⟩) (by
      simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h28,
        decEqNoDecl,evalPrim,decEqOp,
        ← svmState_readU8_eq_loadBytes,SvmState.readU8,executable] <;> rfl)) ?_
    refine .step (.casesTake (by rfl)) ?_
    exact .refl _
  case h382 =>
    simp only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte]
  case jps => rfl
  case frame =>
    intro v small
    simp only [SourceReserve.lookup_bind]
    have neq (n : Nat) (bound : 379 ≤ n) : v ≠ n := by
      intro eq
      exact (Nat.not_lt_of_ge bound) (eq ▸ small)
    simp only [neq 379 (by decide), neq 380 (by decide), neq 381 (by decide),
      neq 382 (by decide), neq 383 (by decide), ↓reduceIte]

theorem rejects_executable (s : SvmState) (sp multisig : Ptr) (env : MonoEnv)
    (h42 : env.vars 42 = some (.scalar multisig))
    (h278 : env.vars 278 = some (.scalar 3))
    (h376 : env.vars 376 = some .erased)
    (h28 : env.vars 28 = some (.scalar 0))
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (executable : s.mem (multisig + 3) ≠ 0) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_870 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  refine .step (.letVal (by simp only [evalRhs,evalAtoms,evalAtom,h42,h278] <;> rfl)) ?_
  refine .step (.letVal
    (x := okVal (.scalar (LeanSVM.Compiler.Proofs.loadBytes s.mem (multisig + 3) .b1)))
    (mc' := ⟨s.mem,s.toMeta,sp⟩) (by
      simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h376,
        rawLoadNoDecl,evalPrim,evalMemPrim,rtArgs,rawLoadSize,
        SourceHelpers.word_mask] <;> rfl)) ?_
  refine .step (.casesTake (by rfl)) ?_
  refine .step (.letVal (x := .scalar 0) (mc' := ⟨s.mem,s.toMeta,sp⟩) (by
    simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h28,
      decEqNoDecl,evalPrim,decEqOp,
      ← svmState_readU8_eq_loadBytes,SvmState.readU8]
    have neq : (s.mem (multisig + 3)).toUInt64 ≠ 0 := by
      intro eq
      exact executable (UInt8.toUInt64_inj.mp eq)
    simp [SourceHelpers.byte_mask, neq, boolW])) ?_
  refine .step (.casesTake (by rfl)) ?_
  refine .step (.letVal (by
    simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h72] <;> rfl)) ?_
  repeat' first
    | exact .refl _
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
end VaultV1.Proofs.SourceSquadsConfigurationHeader
