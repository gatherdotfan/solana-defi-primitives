import VaultV1.Proofs.SourceInstructionsKeyStep
import VaultV1.Proofs.SourceInstructionsBoundsStep
import VaultV1.Proofs.SourceInstructionsMetaStep
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs SourceInstructionsBounds
namespace VaultV1.Proofs.SourceInstructionsComplete

/-- Actual live values after the complete Instructions-sysvar parser. -/
structure Post (s : SvmState) (account : Ptr) (env : MonoEnv) : Prop where
  h148 : env.vars 148 = some (.scalar (account + 8))
  h154 : env.vars 154 = some (.scalar (Err.invalidArgument))
  h161 : env.vars 161 = some (.scalar (16))
  h168 : env.vars 168 = some (.scalar (24))
  h175 : env.vars 175 = some (.scalar (80))
  h180 : env.vars 180 = some (.scalar (4))
  h182 : env.vars 182 = some (.scalar (88))
  h183 : env.vars 183 = some (.scalar (data account))
  h187 : env.vars 187 = some (.scalar (payload s account))
  h206 : env.vars 206 = some (.scalar (metasStart s account))
  h215 : env.vars 215 = some (.scalar (metasEnd s account))
  h219 : env.vars 219 = some (.scalar (data account + metasEnd s account))
  h223 : env.vars 223 = some (.scalar (data account + metasStart s account))
  h224 : env.vars 224 = some (.scalar (99))
  h235 : env.vars 235 = some (.scalar (132))
  h246 : env.vars 246 = some (.scalar (165))
  h256 : env.vars 256 = some .erased

/-- Complete actual source/extraction correspondence for the read-only sysvar
stage. No valid-address, bounds, signature, key-match, or success premises. -/
theorem all_outcomes (s : SvmState) (sp account keyA keyB keyC programId : Ptr) (env : MonoEnv)
    (h57 : env.vars 57 = some (.scalar account))
    (h143 : env.vars 143 = some .erased)
    (h73 : env.vars 73 = some (.scalar 255))
    (h11 : env.vars 11 = some (.scalar 8))
    (h103 : env.vars 103 = some (.scalar 2))
    (h19 : env.vars 19 = some (.scalar 1))
    (h26 : env.vars 26 = some (.scalar 1))
    (h28 : env.vars 28 = some (.scalar 0))
    (h106 : env.vars 106 = some (.scalar programId))
    (h132 : env.vars 132 = some (.scalar keyA))
    (h133 : env.vars 133 = some (.scalar keyB))
    (h137 : env.vars 137 = some (.scalar keyC))
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (h120 : env.vars 120 = some (.scalar Err.missingRequiredSignature)) :
    (∃ next, requireThreeTransactionSigners account keyA keyB keyC programId s = .ok () s ∧
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_1144 env [] ⟨s.mem,s.toMeta,sp⟩)
        (.running ArtifactFrontier.code_1019 next [] ⟨s.mem,s.toMeta,sp⟩) ∧
      Post s account next ∧
      (∀ v, v < 144 → next.vars v = env.vars v) ∧
      (∀ j, next.findJp j = env.findJp j)) ∨
    ∃ error, error ≠ 0 ∧ requireThreeTransactionSigners account keyA keyB keyC programId s = .err error s ∧
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_1144 env [] ⟨s.mem,s.toMeta,sp⟩)
        (.halted ⟨error,s.mem,s.toMeta⟩) := by
  rcases SourceInstructionsKeyStep.all_outcomes s sp account env h57 h143 h73 h11 h72 with
    ⟨ke,krun,ktrace,k148,k154,k161,k168,k172,kframe,kjoins⟩ | ⟨error,nonzero,krun,ktrace⟩
  · have old (v : Nat) (small : v < 144) := kframe v small
    rcases SourceInstructionsBoundsStep.all_outcomes s sp account ke
      ((old 57 (by decide)).trans h57) k172 ((old 103 (by decide)).trans h103)
      ((old 19 (by decide)).trans h19) ((old 11 (by decide)).trans h11)
      ((old 72 (by decide)).trans h72) with
      ⟨be,brun,btrace,b175,b180,b182,b183,b187,b206,b211,b215,b219,bframe,bjoins⟩ | ⟨brun,btrace⟩
    · have oldB (v : Nat) (small : v < 144) : be.vars v = env.vars v :=
        (bframe v (Nat.lt_of_lt_of_le small (by decide))).trans (kframe v small)
      rcases SourceInstructionsMetaStep.all_outcomes s sp account (metasStart s account) keyA keyB keyC programId be
        b219 b183 b206 b211 ((oldB 106 (by decide)).trans h106)
        ((oldB 132 (by decide)).trans h132) ((oldB 133 (by decide)).trans h133)
        ((oldB 137 (by decide)).trans h137) ((oldB 26 (by decide)).trans h26)
        ((oldB 28 (by decide)).trans h28) ((oldB 19 (by decide)).trans h19)
        ((oldB 72 (by decide)).trans h72) ((oldB 120 (by decide)).trans h120)
        ((bframe 154 (by decide)).trans k154) with
        ⟨next,mrun,mtrace,m223,m224,m235,m246,m256,mframe,mjoins⟩ | ⟨error,nonzero,mrun,mtrace⟩
      · refine Or.inl ⟨next,?_,SourceHelpers.steps_trans ktrace (SourceHelpers.steps_trans btrace mtrace),?_,?_,?_⟩
        · simp only [SourceInstructionsModel.transaction_decomposition,SourceInstructionsData.decomposition,
            Bind.bind,SolanaM.bind,krun,brun]
          exact mrun
        · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,m223,m224,m235,m246,m256⟩
          · exact (mframe 148 (by decide)).trans ((bframe 148 (by decide)).trans k148)
          · exact (mframe 154 (by decide)).trans ((bframe 154 (by decide)).trans k154)
          · exact (mframe 161 (by decide)).trans ((bframe 161 (by decide)).trans k161)
          · exact (mframe 168 (by decide)).trans ((bframe 168 (by decide)).trans k168)
          · exact (mframe 175 (by decide)).trans b175
          · exact (mframe 180 (by decide)).trans b180
          · exact (mframe 182 (by decide)).trans b182
          · exact (mframe 183 (by decide)).trans b183
          · exact (mframe 187 (by decide)).trans b187
          · exact (mframe 206 (by decide)).trans b206
          · exact (mframe 215 (by decide)).trans b215
          · exact (mframe 219 (by decide)).trans b219
        · intro v small
          exact (mframe v (Nat.lt_of_lt_of_le small (by decide))).trans (oldB v small)
        · intro j
          exact (mjoins j).trans ((bjoins j).trans (kjoins j))
      · refine Or.inr ⟨error,nonzero,?_,SourceHelpers.steps_trans ktrace (SourceHelpers.steps_trans btrace mtrace)⟩
        simp only [SourceInstructionsModel.transaction_decomposition,SourceInstructionsData.decomposition,
          Bind.bind,SolanaM.bind,krun,brun]
        exact mrun
    · refine Or.inr ⟨Err.invalidAccountData,by decide,?_,SourceHelpers.steps_trans ktrace btrace⟩
      simp only [SourceInstructionsModel.transaction_decomposition,SourceInstructionsData.decomposition,
        Bind.bind,SolanaM.bind,krun,brun]
  · refine Or.inr ⟨error,nonzero,?_,ktrace⟩
    simp only [SourceInstructionsModel.transaction_decomposition,Bind.bind,SolanaM.bind,krun]

end VaultV1.Proofs.SourceInstructionsComplete
