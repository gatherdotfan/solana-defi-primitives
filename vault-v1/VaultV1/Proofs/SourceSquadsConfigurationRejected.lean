import VaultV1.Proofs.SourceSquadsConfigurationOwnerStep
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceSquadsConfigurationRejected

private theorem rawLoadNoDecl : findDecl ArtifactFrontier.source `LeanSVM.rawLoadU8 = none := by
  decide +kernel
private theorem rawLoadSize : loadOps.lookup `LeanSVM.rawLoadU8 = some .b1 := by
  decide +kernel
private theorem decEqNoDecl : findDecl ArtifactFrontier.source `UInt8.decEq = none := by
  decide +kernel
private theorem decEqOp : scalarBinOps.lookup `UInt8.decEq =
  some (fun a b => boolW ((a &&& 255) == (b &&& 255))) := by rfl

theorem rejects_marker (s : SvmState) (sp ix multisig : Ptr) (env : MonoEnv)
    (h105 : env.vars 105 = some (.scalar ix))
    (h19 : env.vars 19 = some (.scalar 1))
    (h343 : env.vars 343 = some .erased)
    (h42 : env.vars 42 = some (.scalar multisig))
    (h73 : env.vars 73 = some (.scalar 255))
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (marker : s.mem multisig ≠ ABI.nonDupMarker) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_901 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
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
  refine .step (.letVal (x := .scalar 0) (mc' := ⟨s.mem,s.toMeta,sp⟩) (by
    simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h73,
      decEqNoDecl,evalPrim,decEqOp,
      ← svmState_readU8_eq_loadBytes,SvmState.readU8]
    have neq : (s.mem multisig).toUInt64 ≠ 255 := by
      intro eq
      apply marker
      apply UInt8.toUInt64_inj.mp
      change (s.mem multisig).toUInt64 = (ABI.nonDupMarker).toUInt64
      have constant : (ABI.nonDupMarker).toUInt64 = (255 : UInt64) := by decide
      rw [constant]
      exact eq
    simp [SourceHelpers.byte_mask, neq, boolW])) ?_
  refine .step (.casesTake (by rfl)) ?_
  refine .step (.letVal (by
    simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h72] <;> rfl)) ?_
  repeat' first
    | exact .refl _
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_

end VaultV1.Proofs.SourceSquadsConfigurationRejected
