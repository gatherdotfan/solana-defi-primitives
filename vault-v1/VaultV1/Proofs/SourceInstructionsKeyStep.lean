import VaultV1.Proofs.SourceInstructionsKey
import VaultV1.Proofs.SourceInitializationComplete
import VaultV1.Proofs.CreatePrefixSuccess
import VaultV1.Proofs.SourceLayout
import VaultV1.Proofs.Dispatch
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceInstructionsKeyStep

theorem all_outcomes (s : SvmState) (sp account : Ptr) (env : MonoEnv)
    (h57 : env.vars 57 = some (.scalar account))
    (h143 : env.vars 143 = some .erased)
    (h73 : env.vars 73 = some (.scalar 255))
    (h11 : env.vars 11 = some (.scalar 8))
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData)) :
    (∃ next,
      requireInstructionsSysvar account s = .ok () s ∧
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_1144 env [] ⟨s.mem,s.toMeta,sp⟩)
        (.running ArtifactFrontier.code_1113 next [] ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 148 = some (.scalar (account + 8)) ∧
      next.vars 154 = some (.scalar Err.invalidArgument) ∧
      next.vars 161 = some (.scalar 16) ∧
      next.vars 168 = some (.scalar 24) ∧
      next.vars 172 = some .erased ∧
      (∀ v, v < 144 → next.vars v = env.vars v) ∧
      (∀ j, next.findJp j = env.findJp j)) ∨
    ∃ error, error ≠ 0 ∧ requireInstructionsSysvar account s = .err error s ∧
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_1144 env [] ⟨s.mem,s.toMeta,sp⟩)
        (.halted ⟨error,s.mem,s.toMeta⟩) := by
  by_cases invalid : s.mem account ≠ ABI.nonDupMarker
  · refine Or.inr ⟨Err.invalidAccountData,by decide,?_,?_⟩
    · simp only [SourceInstructionsModel.sysvar_run,invalid,↓reduceIte]
    · exact SourceInstructionsKey.rejects_marker s sp account env h57 h143 h73 h72 invalid
  have marker : s.mem account = ABI.nonDupMarker := Classical.not_not.mp invalid
  by_cases bad0 : s.readU64 (account + 8) ≠ 0x66d17b1817d5a706
  · refine Or.inr ⟨Err.invalidArgument,by decide,?_,?_⟩
    · simp only [SourceInstructionsModel.sysvar_run,marker,bad0,↓reduceIte]
    · exact SourceInstructionsKey.rejects_word0 s sp account env h57 h143 h73 h11 marker bad0
  have w0 : s.readU64 (account + 8) = 0x66d17b1817d5a706 := Classical.not_not.mp bad0
  by_cases bad1 : s.readU64 (account + 8 + 8) ≠ 0xc0c2fd5504d4da35
  · refine Or.inr ⟨Err.invalidArgument,by decide,?_,?_⟩
    · simp only [SourceInstructionsModel.sysvar_run,marker,w0,bad1,↓reduceIte]
    · exact SourceInstructionsKey.rejects_word1 s sp account env h57 h143 h73 h11 marker w0 bad1
  have w1 : s.readU64 (account + 8 + 8) = 0xc0c2fd5504d4da35 := Classical.not_not.mp bad1
  by_cases bad2 : s.readU64 (account + 8 + 16) ≠ 0xa57556218fc624c1
  · refine Or.inr ⟨Err.invalidArgument,by decide,?_,?_⟩
    · simp only [SourceInstructionsModel.sysvar_run,marker,w0,w1,bad2,↓reduceIte]
    · exact SourceInstructionsKey.rejects_word2 s sp account env h57 h143 h73 h11 marker w0 w1 bad2
  have w2 : s.readU64 (account + 8 + 16) = 0xa57556218fc624c1 := Classical.not_not.mp bad2
  by_cases bad3 : s.readU64 (account + 8 + 24) ≠ 0x000000085fcbbadb
  · refine Or.inr ⟨Err.invalidArgument,by decide,?_,?_⟩
    · simp only [SourceInstructionsModel.sysvar_run,marker,w0,w1,w2,bad3,↓reduceIte]
    · exact SourceInstructionsKey.rejects_word3 s sp account env h57 h143 h73 h11 marker w0 w1 w2 bad3
  have w3 : s.readU64 (account + 8 + 24) = 0x000000085fcbbadb := Classical.not_not.mp bad3
  obtain ⟨next,trace,key,err,off16,off24,unit,frame,joins⟩ :=
    SourceInstructionsKey.accepts s sp account env [] h57 h143 h73 h11 marker w0 w1 w2 w3
  refine Or.inl ⟨next,?_,trace,key,err,off16,off24,unit,frame,joins⟩
  simp only [SourceInstructionsModel.sysvar_run,marker,w0,w1,w2,w3,↓reduceIte]

end VaultV1.Proofs.SourceInstructionsKeyStep
