import VaultV1.Proofs.SourceSquadsConfigurationDistinctRest
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceSquadsConfigurationMembersDistinct

theorem all_outcomes (s : SvmState) (sp keyA keyB keyC : Ptr) (env : MonoEnv)
    (h132 : env.vars 132 = some (.scalar keyA))
    (h133 : env.vars 133 = some (.scalar keyB))
    (h137 : env.vars 137 = some (.scalar keyC))
    (h310 : env.vars 310 = some .erased)
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData)) :
    (∃ next, MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_762 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.running ArtifactFrontier.code_744 next [] ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 321 = some .erased ∧
      (∀ v, v < 313 → next.vars v = env.vars v) ∧
      readPubkey s keyA ≠ readPubkey s keyB ∧
      readPubkey s keyA ≠ readPubkey s keyC ∧
      readPubkey s keyB ≠ readPubkey s keyC) ∨
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_762 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) ∧
      (readPubkey s keyA = readPubkey s keyB ∨
       readPubkey s keyA = readPubkey s keyC ∨
       readPubkey s keyB = readPubkey s keyC) := by
  by_cases ab : readPubkey s keyA = readPubkey s keyB
  · exact Or.inr ⟨SourceSquadsConfigurationDistinct.rejects_ab s sp keyA keyB env
      h132 h133 h310 h72 ab,Or.inl ab⟩
  · obtain ⟨e1,t1,h315,f1⟩ :=
      SourceSquadsConfigurationDistinct.accepts_ab s sp keyA keyB env []
        h132 h133 h310 ab
    by_cases ac : readPubkey s keyA = readPubkey s keyC
    · exact Or.inr ⟨SourceHelpers.steps_trans t1
        (SourceSquadsConfigurationDistinctRest.rejects_ac s sp keyA keyC e1
          (f1 132 (by decide) ▸ h132) (f1 137 (by decide) ▸ h137)
          h315 (f1 72 (by decide) ▸ h72) ac),Or.inr (Or.inl ac)⟩
    · obtain ⟨e2,t2,h318,f2⟩ :=
        SourceSquadsConfigurationDistinctRest.accepts_ac s sp keyA keyC e1 []
          (f1 132 (by decide) ▸ h132) (f1 137 (by decide) ▸ h137)
          h315 ac
      by_cases bc : readPubkey s keyB = readPubkey s keyC
      · exact Or.inr ⟨SourceHelpers.steps_trans t1 (SourceHelpers.steps_trans t2
          (SourceSquadsConfigurationDistinctRest.rejects_bc s sp keyB keyC e2
            (f2 133 (by decide) ▸ f1 133 (by decide) ▸ h133)
            (f2 137 (by decide) ▸ f1 137 (by decide) ▸ h137)
            h318 (f2 72 (by decide) ▸ f1 72 (by decide) ▸ h72) bc)),Or.inr (Or.inr bc)⟩
      · obtain ⟨e3,t3,h321,f3⟩ :=
          SourceSquadsConfigurationDistinctRest.accepts_bc s sp keyB keyC e2 []
            (f2 133 (by decide) ▸ f1 133 (by decide) ▸ h133)
            (f2 137 (by decide) ▸ f1 137 (by decide) ▸ h137)
            h318 bc
        refine Or.inl ⟨e3,SourceHelpers.steps_trans t1
          (SourceHelpers.steps_trans t2 t3),h321,?_,ab,ac,bc⟩
        intro v small
        exact (f3 v (Nat.lt_trans small (by decide))).trans
          ((f2 v (Nat.lt_trans small (by decide))).trans (f1 v small))
end VaultV1.Proofs.SourceSquadsConfigurationMembersDistinct
