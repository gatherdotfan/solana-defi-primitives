import VaultV1.Proofs.SourceInstructionsMetasRejected
import VaultV1.Proofs.SourceInstructionsMetaModel
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceInstructionsMetaStep

theorem all_outcomes (s : SvmState) (sp account start keyA keyB keyC programId : Ptr)
    (env : MonoEnv)
    (h219 : env.vars 219 = some (.scalar (SourceInstructionsBounds.data account + (start + 264))))
    (h183 : env.vars 183 = some (.scalar (SourceInstructionsBounds.data account)))
    (h206 : env.vars 206 = some (.scalar start))
    (h211 : env.vars 211 = some .erased)
    (h106 : env.vars 106 = some (.scalar programId))
    (h132 : env.vars 132 = some (.scalar keyA))
    (h133 : env.vars 133 = some (.scalar keyB))
    (h137 : env.vars 137 = some (.scalar keyC))
    (h26 : env.vars 26 = some (.scalar 1))
    (h28 : env.vars 28 = some (.scalar 0))
    (h19 : env.vars 19 = some (.scalar 1))
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (h120 : env.vars 120 = some (.scalar Err.missingRequiredSignature))
    (h154 : env.vars 154 = some (.scalar Err.invalidArgument)) :
    (∃ next,
      SourceInstructionsData.signerChecks account start keyA keyB keyC programId s = .ok () s ∧
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_1066 env [] ⟨s.mem,s.toMeta,sp⟩)
        (.running ArtifactFrontier.code_1019 next [] ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 223 = some (.scalar (SourceInstructionsBounds.data account + start)) ∧
      next.vars 224 = some (.scalar 99) ∧
      next.vars 235 = some (.scalar 132) ∧
      next.vars 246 = some (.scalar 165) ∧
      next.vars 256 = some .erased ∧
      (∀ v, v < 220 → next.vars v = env.vars v) ∧
      (∀ j, next.findJp j = env.findJp j)) ∨
    ∃ error, error ≠ 0 ∧
      SourceInstructionsData.signerChecks account start keyA keyB keyC programId s = .err error s ∧
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_1066 env [] ⟨s.mem,s.toMeta,sp⟩)
        (.halted ⟨error,s.mem,s.toMeta⟩) := by
  by_cases bad : readPubkey s (SourceInstructionsBounds.data account + (start + 264)) ≠ readPubkey s programId
  · refine Or.inr ⟨Err.invalidArgument,by decide,?_,?_⟩
    · simp [SourceInstructionsMetaModel.source_run,bad]
    · exact SourceInstructionsMetasRejected.rejects_program s sp (SourceInstructionsBounds.data account) start keyA keyB keyC programId env h219 h183 h206 h211 h106 h132 h133 h137 h26 h28 h19 h72 h120 h154  bad
  have program : readPubkey s (SourceInstructionsBounds.data account + (start + 264)) = readPubkey s programId := Classical.not_not.mp bad
  by_cases bad : s.mem (SourceInstructionsBounds.data account + start + 99) &&& 1 = 0
  · refine Or.inr ⟨Err.missingRequiredSignature,by decide,?_,?_⟩
    · simp [SourceInstructionsMetaModel.source_run,program,bad]
    · exact SourceInstructionsMetasRejected.rejects_flagA s sp (SourceInstructionsBounds.data account) start keyA keyB keyC programId env h219 h183 h206 h211 h106 h132 h133 h137 h26 h28 h19 h72 h120 h154 program bad
  have flagA : s.mem (SourceInstructionsBounds.data account + start + 99) &&& 1 ≠ 0 := bad
  by_cases bad : readPubkey s (SourceInstructionsBounds.data account + start + 99 + 1) ≠ readPubkey s keyA
  · refine Or.inr ⟨Err.invalidAccountData,by decide,?_,?_⟩
    · simp [SourceInstructionsMetaModel.source_run,program,flagA,bad]
    · exact SourceInstructionsMetasRejected.rejects_equalA s sp (SourceInstructionsBounds.data account) start keyA keyB keyC programId env h219 h183 h206 h211 h106 h132 h133 h137 h26 h28 h19 h72 h120 h154 program flagA bad
  have equalA : readPubkey s (SourceInstructionsBounds.data account + start + 99 + 1) = readPubkey s keyA := Classical.not_not.mp bad
  by_cases bad : s.mem (SourceInstructionsBounds.data account + start + 132) &&& 1 = 0
  · refine Or.inr ⟨Err.missingRequiredSignature,by decide,?_,?_⟩
    · simp [SourceInstructionsMetaModel.source_run,program,flagA,equalA,bad]
    · exact SourceInstructionsMetasRejected.rejects_flagB s sp (SourceInstructionsBounds.data account) start keyA keyB keyC programId env h219 h183 h206 h211 h106 h132 h133 h137 h26 h28 h19 h72 h120 h154 program flagA equalA bad
  have flagB : s.mem (SourceInstructionsBounds.data account + start + 132) &&& 1 ≠ 0 := bad
  by_cases bad : readPubkey s (SourceInstructionsBounds.data account + start + 132 + 1) ≠ readPubkey s keyB
  · refine Or.inr ⟨Err.invalidAccountData,by decide,?_,?_⟩
    · simp [SourceInstructionsMetaModel.source_run,program,flagA,equalA,flagB,bad]
    · exact SourceInstructionsMetasRejected.rejects_equalB s sp (SourceInstructionsBounds.data account) start keyA keyB keyC programId env h219 h183 h206 h211 h106 h132 h133 h137 h26 h28 h19 h72 h120 h154 program flagA equalA flagB bad
  have equalB : readPubkey s (SourceInstructionsBounds.data account + start + 132 + 1) = readPubkey s keyB := Classical.not_not.mp bad
  by_cases bad : s.mem (SourceInstructionsBounds.data account + start + 165) &&& 1 = 0
  · refine Or.inr ⟨Err.missingRequiredSignature,by decide,?_,?_⟩
    · simp [SourceInstructionsMetaModel.source_run,program,flagA,equalA,flagB,equalB,bad]
    · exact SourceInstructionsMetasRejected.rejects_flagC s sp (SourceInstructionsBounds.data account) start keyA keyB keyC programId env h219 h183 h206 h211 h106 h132 h133 h137 h26 h28 h19 h72 h120 h154 program flagA equalA flagB equalB bad
  have flagC : s.mem (SourceInstructionsBounds.data account + start + 165) &&& 1 ≠ 0 := bad
  by_cases bad : readPubkey s (SourceInstructionsBounds.data account + start + 165 + 1) ≠ readPubkey s keyC
  · refine Or.inr ⟨Err.invalidAccountData,by decide,?_,?_⟩
    · simp [SourceInstructionsMetaModel.source_run,program,flagA,equalA,flagB,equalB,flagC,bad]
    · exact SourceInstructionsMetasRejected.rejects_equalC s sp (SourceInstructionsBounds.data account) start keyA keyB keyC programId env h219 h183 h206 h211 h106 h132 h133 h137 h26 h28 h19 h72 h120 h154 program flagA equalA flagB equalB flagC bad
  have equalC : readPubkey s (SourceInstructionsBounds.data account + start + 165 + 1) = readPubkey s keyC := Classical.not_not.mp bad
  obtain ⟨next,trace,h223,h224,h235,h246,h256,frame,joins⟩ :=
    SourceInstructionsMetas.accepts s sp (SourceInstructionsBounds.data account) start keyA keyB keyC programId env []
      h219 h183 h206 h211 h106 h132 h133 h137 h26 h28 h19 program flagA equalA flagB equalB flagC equalC
  refine Or.inl ⟨next,?_,trace,h223,h224,h235,h246,h256,frame,joins⟩
  simp [SourceInstructionsMetaModel.source_run,program,flagA,equalA,flagB,equalB,flagC,equalC]

end VaultV1.Proofs.SourceInstructionsMetaStep
