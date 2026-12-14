import VaultV1.Proofs.SourceInstructionsBoundsRejected
import VaultV1.Proofs.SourceInstructionsData
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs SourceInstructionsBounds
namespace VaultV1.Proofs.SourceInstructionsBoundsStep

theorem all_outcomes (s : SvmState) (sp account : Ptr) (env : MonoEnv)
    (h57 : env.vars 57 = some (.scalar account)) (h172 : env.vars 172 = some .erased)
    (h103 : env.vars 103 = some (.scalar 2)) (h19 : env.vars 19 = some (.scalar 1))
    (h11 : env.vars 11 = some (.scalar 8))
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData)) :
    (∃ next,
      SourceInstructionsData.checks account s = .ok (metasStart s account) s ∧
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_1113 env [] ⟨s.mem,s.toMeta,sp⟩)
        (.running ArtifactFrontier.code_1066 next [] ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 175 = some (.scalar 80) ∧
      next.vars 180 = some (.scalar 4) ∧
      next.vars 182 = some (.scalar 88) ∧
      next.vars 183 = some (.scalar (data account)) ∧
      next.vars 187 = some (.scalar (payload s account)) ∧
      next.vars 206 = some (.scalar (metasStart s account)) ∧
      next.vars 211 = some .erased ∧
      next.vars 215 = some (.scalar (metasEnd s account)) ∧
      next.vars 219 = some (.scalar (data account + metasEnd s account)) ∧
      (∀ v, v < 175 → next.vars v = env.vars v) ∧
      (∀ j, next.findJp j = env.findJp j)) ∨
    SourceInstructionsData.checks account s = .err Err.invalidAccountData s ∧
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_1113 env [] ⟨s.mem,s.toMeta,sp⟩)
        (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  by_cases bad : ¬ (4 ≤ length s account)
  · refine Or.inr ⟨?_,?_⟩
    · have invalid : ¬ SourceInstructionsData.Bounds s account := by
        intro accepted
        exact bad accepted.1
      simp only [SourceInstructionsData.checks_run,invalid,↓reduceIte]
    · exact SourceInstructionsBoundsRejected.rejects_minLength s sp account env h57 h172 h103 h19 h11 h72  bad
  have minLength : 4 ≤ length s account := Classical.not_not.mp bad
  by_cases bad : ¬ (current s account < count s account)
  · refine Or.inr ⟨?_,?_⟩
    · have invalid : ¬ SourceInstructionsData.Bounds s account := by
        intro accepted
        exact bad accepted.2.1
      simp only [SourceInstructionsData.checks_run,invalid,↓reduceIte]
    · exact SourceInstructionsBoundsRejected.rejects_currentBound s sp account env h57 h172 h103 h19 h11 h72 minLength bad
  have currentBound : current s account < count s account := Classical.not_not.mp bad
  by_cases bad : ¬ (tableEnd s account ≤ payload s account)
  · refine Or.inr ⟨?_,?_⟩
    · have invalid : ¬ SourceInstructionsData.Bounds s account := by
        intro accepted
        exact bad accepted.2.2.1
      simp only [SourceInstructionsData.checks_run,invalid,↓reduceIte]
    · exact SourceInstructionsBoundsRejected.rejects_tableBound s sp account env h57 h172 h103 h19 h11 h72 minLength currentBound bad
  have tableBound : tableEnd s account ≤ payload s account := Classical.not_not.mp bad
  by_cases bad : ¬ (tableEnd s account ≤ offset s account)
  · refine Or.inr ⟨?_,?_⟩
    · have invalid : ¬ SourceInstructionsData.Bounds s account := by
        intro accepted
        exact bad accepted.2.2.2.1
      simp only [SourceInstructionsData.checks_run,invalid,↓reduceIte]
    · exact SourceInstructionsBoundsRejected.rejects_offsetLo s sp account env h57 h172 h103 h19 h11 h72 minLength currentBound tableBound bad
  have offsetLo : tableEnd s account ≤ offset s account := Classical.not_not.mp bad
  by_cases bad : ¬ (metasStart s account ≤ payload s account)
  · refine Or.inr ⟨?_,?_⟩
    · have invalid : ¬ SourceInstructionsData.Bounds s account := by
        intro accepted
        exact bad accepted.2.2.2.2.1
      simp only [SourceInstructionsData.checks_run,invalid,↓reduceIte]
    · exact SourceInstructionsBoundsRejected.rejects_offsetHi s sp account env h57 h172 h103 h19 h11 h72 minLength currentBound tableBound offsetLo bad
  have offsetHi : metasStart s account ≤ payload s account := Classical.not_not.mp bad
  by_cases bad : ¬ ((s.readU16 (data account + offset s account)).toUInt64 = 8)
  · refine Or.inr ⟨?_,?_⟩
    · have invalid : ¬ SourceInstructionsData.Bounds s account := by
        intro accepted
        exact bad accepted.2.2.2.2.2.1
      simp only [SourceInstructionsData.checks_run,invalid,↓reduceIte]
    · exact SourceInstructionsBoundsRejected.rejects_accountCount s sp account env h57 h172 h103 h19 h11 h72 minLength currentBound tableBound offsetLo offsetHi bad
  have accountCount : (s.readU16 (data account + offset s account)).toUInt64 = 8 := Classical.not_not.mp bad
  by_cases bad : ¬ (metasEnd s account + 34 ≤ payload s account)
  · refine Or.inr ⟨?_,?_⟩
    · have invalid : ¬ SourceInstructionsData.Bounds s account := by
        intro accepted
        exact bad accepted.2.2.2.2.2.2
      simp only [SourceInstructionsData.checks_run,invalid,↓reduceIte]
    · exact SourceInstructionsBoundsRejected.rejects_metasBound s sp account env h57 h172 h103 h19 h11 h72 minLength currentBound tableBound offsetLo offsetHi accountCount bad
  have metasBound : metasEnd s account + 34 ≤ payload s account := Classical.not_not.mp bad
  obtain ⟨next,trace,h175,h180,h182,h183,h187,h206,h211,h215,h219,frame,joins⟩ :=
    SourceInstructionsBounds.accepts s sp account env [] h57 h172 h103 h19 h11
      minLength currentBound tableBound offsetLo offsetHi accountCount metasBound
  refine Or.inl ⟨next,?_,trace,h175,h180,h182,h183,h187,h206,h211,h215,h219,frame,joins⟩
  have valid : SourceInstructionsData.Bounds s account :=
    ⟨minLength,currentBound,tableBound,offsetLo,offsetHi,accountCount,metasBound⟩
  simp only [SourceInstructionsData.checks_run,valid,↓reduceIte]

end VaultV1.Proofs.SourceInstructionsBoundsStep
