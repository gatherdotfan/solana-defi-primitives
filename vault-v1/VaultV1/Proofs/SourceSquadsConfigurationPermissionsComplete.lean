import VaultV1.Proofs.SourceSquadsConfigurationPermissionsRejected
import VaultV1.Proofs.SourceSquadsModel
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceSquadsConfigurationPermissionsComplete

theorem all_outcomes (s : SvmState) (sp first : Ptr) (env : MonoEnv)
    (h322 : env.vars 322 = some (.scalar first))
    (h324 : env.vars 324 = some (.scalar (first + 33)))
    (h326 : env.vars 326 = some (.scalar (first + 66)))
    (h335 : env.vars 335 = some .erased)
    (h28 : env.vars 28 = some (.scalar 0))
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData)) :
    match SourceSquadsModel.permissions first s with
    | .ok () _ => ∃ next, MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_727 env [] ⟨s.mem,s.toMeta,sp⟩)
        (.running ArtifactFrontier.code_684 next [] ⟨s.mem,s.toMeta,sp⟩) ∧
        next.vars 336 = some (.scalar 32) ∧
        next.vars 348 = some .erased ∧
        (∀ v, v < 336 → next.vars v = env.vars v)
    | .err code _ => code = Err.invalidAccountData ∧
        MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
          (.running ArtifactFrontier.code_727 env [] ⟨s.mem,s.toMeta,sp⟩)
          (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  rw [SourceSquadsModel.permissions_run]
  dsimp only
  by_cases h1 : ¬ s.readU8 (first + 32) < 8
  · simp [h1]
    exact SourceSquadsConfigurationPermissionsRejected.rejects_a_large s sp first (first + 33) (first + 66) env h322 h324 h326 h335 h72 h1
  · have smallA : s.readU8 (first + 32) < 8 := Classical.byContradiction h1
    by_cases h2 : s.readU8 (first + 32) &&& 2 = 0
    · simp [h1,h2]
      exact SourceSquadsConfigurationPermissionsRejected.rejects_a_no_vote
        s sp first (first + 33) (first + 66) env h322 h324 h326 h335
        h28 h72 smallA h2
    · by_cases h3 : ¬ s.readU8 (first + 33 + 32) < 8
      · simp [h1,h2,h3]
        exact SourceSquadsConfigurationPermissionsRejected.rejects_b_large
          s sp first (first + 33) (first + 66) env h322 h324 h326 h335
          h28 h72 smallA h2 h3
      · have smallB : s.readU8 (first + 33 + 32) < 8 := Classical.byContradiction h3
        by_cases h4 : s.readU8 (first + 33 + 32) &&& 2 = 0
        · simp [h1,h2,h3,h4]
          exact SourceSquadsConfigurationPermissionsRejected.rejects_b_no_vote
            s sp first (first + 33) (first + 66) env h322 h324 h326 h335
            h28 h72 smallA h2 smallB h4
        · by_cases h5 : ¬ s.readU8 (first + 66 + 32) < 8
          · simp [h1,h2,h3,h4,h5]
            exact SourceSquadsConfigurationPermissionsRejected.rejects_c_large
              s sp first (first + 33) (first + 66) env h322 h324 h326 h335
              h28 h72 smallA h2 smallB h4 h5
          · have smallC : s.readU8 (first + 66 + 32) < 8 := Classical.byContradiction h5
            by_cases h6 : s.readU8 (first + 66 + 32) &&& 2 = 0
            · simp [h1,h2,h3,h4,h5,h6]
              exact SourceSquadsConfigurationPermissionsRejected.rejects_c_no_vote
                s sp first (first + 33) (first + 66) env h322 h324 h326 h335
                h28 h72 smallA h2 smallB h4 smallC h6
            · by_cases h7 : s.readU8 (first + 32) ||| s.readU8 (first + 33 + 32) ≠ 7
              · simp [h1,h2,h3,h4,h5,h6,h7]
                exact SourceSquadsConfigurationPermissionsRejected.rejects_pairs
                  s sp first (first + 33) (first + 66) env h322 h324 h326 h335
                  h28 h72 smallA h2 smallB h4 smallC h6 (Or.inl h7)
              · have goodAB : s.readU8 (first + 32) ||| s.readU8 (first + 33 + 32) = 7 :=
                  Classical.byContradiction h7
                by_cases h8 : s.readU8 (first + 32) ||| s.readU8 (first + 66 + 32) ≠ 7
                · simp [h1,h2,h3,h4,h5,h6,h7,h8]
                  exact SourceSquadsConfigurationPermissionsRejected.rejects_pairs
                    s sp first (first + 33) (first + 66) env h322 h324 h326 h335
                    h28 h72 smallA h2 smallB h4 smallC h6
                    (Or.inr (Or.inl ⟨goodAB,h8⟩))
                · have goodAC : s.readU8 (first + 32) ||| s.readU8 (first + 66 + 32) = 7 :=
                    Classical.byContradiction h8
                  by_cases h9 : s.readU8 (first + 33 + 32) ||| s.readU8 (first + 66 + 32) ≠ 7
                  · simp [h1,h2,h3,h4,h5,h6,h7,h8,h9]
                    exact SourceSquadsConfigurationPermissionsRejected.rejects_pairs
                      s sp first (first + 33) (first + 66) env h322 h324 h326 h335
                      h28 h72 smallA h2 smallB h4 smallC h6
                      (Or.inr (Or.inr ⟨goodAB,goodAC,h9⟩))
                  · have goodBC : s.readU8 (first + 33 + 32) ||| s.readU8 (first + 66 + 32) = 7 :=
                      Classical.byContradiction h9
                    simp [h1,h2,h3,h4,h5,h6,h7,h8,h9]
                    obtain ⟨next,trace,h336,h348,frame⟩ := SourceSquadsConfigurationPermissionsAll.accepts
                      s sp first (first + 33) (first + 66) env [] h322 h324 h326 h335
                      h28 smallA h2 smallB h4 smallC h6 goodAB goodAC goodBC
                    exact ⟨next,trace,h336,h348,frame⟩
end VaultV1.Proofs.SourceSquadsConfigurationPermissionsComplete
