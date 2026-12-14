import VaultV1.Proofs.SourceSquadsConfigurationMemberKeysRest
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceSquadsConfigurationMemberKeysComplete

theorem all_outcomes (s : SvmState) (sp data keyA keyB keyC : Ptr)
    (offset : UInt64) (env : MonoEnv)
    (h292 : env.vars 292 = some (.scalar data))
    (h303 : env.vars 303 = some (.scalar offset))
    (h132 : env.vars 132 = some (.scalar keyA))
    (h133 : env.vars 133 = some (.scalar keyB))
    (h137 : env.vars 137 = some (.scalar keyC))
    (h321 : env.vars 321 = some .erased)
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData)) :
    (∃ next, MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_744 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.running ArtifactFrontier.code_727 next [] ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 322 = some (.scalar (data + offset)) ∧
      next.vars 324 = some (.scalar (data + offset + 33)) ∧
      next.vars 326 = some (.scalar (data + offset + 66)) ∧
      next.vars 335 = some .erased ∧
      (∀ v, v < 322 → next.vars v = env.vars v) ∧
      readPubkey s (data + offset) = readPubkey s keyA ∧
      readPubkey s (data + offset + 33) = readPubkey s keyB ∧
      readPubkey s (data + offset + 66) = readPubkey s keyC) ∨
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_744 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) ∧
      (readPubkey s (data + offset) ≠ readPubkey s keyA ∨
       readPubkey s (data + offset + 33) ≠ readPubkey s keyB ∨
       readPubkey s (data + offset + 66) ≠ readPubkey s keyC) := by
  by_cases a : readPubkey s (data + offset) = readPubkey s keyA
  · obtain ⟨e1,t1,h322,h324,h326,h329,f1⟩ :=
      SourceSquadsConfigurationMemberKeys.accepts_a s sp data keyA offset env []
        h292 h303 h132 h321 a
    by_cases b : readPubkey s (data + offset + 33) = readPubkey s keyB
    · obtain ⟨e2,t2,h332,f2⟩ :=
        SourceSquadsConfigurationMemberKeysRest.accepts_b s sp (data + offset + 33)
          keyB e1 [] h324 (f1 133 (by decide) ▸ h133) h329 b
      by_cases c : readPubkey s (data + offset + 66) = readPubkey s keyC
      · obtain ⟨e3,t3,h335,f3⟩ :=
          SourceSquadsConfigurationMemberKeysRest.accepts_c s sp (data + offset + 66)
            keyC e2 [] (f2 326 (by decide) ▸ h326)
            (f2 137 (by decide) ▸ f1 137 (by decide) ▸ h137) h332 c
        refine Or.inl ⟨e3,SourceHelpers.steps_trans t1
          (SourceHelpers.steps_trans t2 t3),?_,?_,?_,h335,?_,a,b,c⟩
        · exact f3 322 (by decide) ▸ f2 322 (by decide) ▸ h322
        · exact f3 324 (by decide) ▸ f2 324 (by decide) ▸ h324
        · exact f3 326 (by decide) ▸ f2 326 (by decide) ▸ h326
        · intro v small
          exact (f3 v (Nat.lt_trans small (by decide))).trans
            ((f2 v (Nat.lt_trans small (by decide))).trans (f1 v small))
      · exact Or.inr ⟨SourceHelpers.steps_trans t1 (SourceHelpers.steps_trans t2
          (SourceSquadsConfigurationMemberKeysRest.rejects_c s sp
            (data + offset + 66) keyC e2 (f2 326 (by decide) ▸ h326)
            (f2 137 (by decide) ▸ f1 137 (by decide) ▸ h137) h332
            (f2 72 (by decide) ▸ f1 72 (by decide) ▸ h72) c)),Or.inr (Or.inr c)⟩
    · exact Or.inr ⟨SourceHelpers.steps_trans t1
        (SourceSquadsConfigurationMemberKeysRest.rejects_b s sp
          (data + offset + 33) keyB e1 h324 (f1 133 (by decide) ▸ h133)
          h329 (f1 72 (by decide) ▸ h72) b),Or.inr (Or.inl b)⟩
  · exact Or.inr ⟨SourceSquadsConfigurationMemberKeys.rejects_a s sp data keyA
      offset env h292 h303 h132 h321 h72 a,Or.inl a⟩
end VaultV1.Proofs.SourceSquadsConfigurationMemberKeysComplete
