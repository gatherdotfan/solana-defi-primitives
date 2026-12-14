import VaultV1.Proofs.SourceSquadsConfigurationCount
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceSquadsConfigurationMembersPrefix

theorem all_outcomes (s : SvmState) (sp data : Ptr) (bump length : UInt64)
    (env : MonoEnv)
    (h301 : env.vars 301 = some (.scalar bump))
    (h224 : env.vars 224 = some (.scalar 99))
    (h297 : env.vars 297 = some (.scalar length))
    (h292 : env.vars 292 = some (.scalar data))
    (h19 : env.vars 19 = some (.scalar 1))
    (h295 : env.vars 295 = some .erased)
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData)) :
    (∃ next, MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_774 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.running ArtifactFrontier.code_762 next [] ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 302 = some (.scalar 5) ∧
      next.vars 303 = some (.scalar (bump + 5)) ∧
      next.vars 304 = some (.scalar (bump + 5 + 99)) ∧
      next.vars 307 = some (.scalar (data + (bump + 1))) ∧
      next.vars 310 = some .erased ∧
      (∀ v, v < 302 → next.vars v = env.vars v) ∧
      length >= bump + 5 + 99 ∧
      s.readU32 (data + (bump + 1)) = 3) ∨
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_774 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) ∧
      (¬ length >= bump + 5 + 99 ∨
        s.readU32 (data + (bump + 1)) ≠ 3) := by
  by_cases enough : length >= bump + 5 + 99
  · obtain ⟨e1,t1,h302,h303,h304,f1⟩ :=
      SourceSquadsConfigurationMemberLength.accepts s sp env [] bump length
        h301 h224 h297 enough
    by_cases count : s.readU32 (data + (bump + 1)) = 3
    · obtain ⟨e2,t2,h307,h310,f2⟩ :=
        SourceSquadsConfigurationCount.accepts s sp data bump e1 []
          (f1 292 (by decide) ▸ h292) (f1 301 (by decide) ▸ h301)
          (f1 19 (by decide) ▸ h19) (f1 295 (by decide) ▸ h295) count
      refine Or.inl ⟨e2,SourceHelpers.steps_trans t1 t2,?_,?_,?_,h307,h310,?_,enough,count⟩
      · exact f2 302 (by decide) ▸ h302
      · exact f2 303 (by decide) ▸ h303
      · exact f2 304 (by decide) ▸ h304
      · intro v small
        exact (f2 v (Nat.lt_trans small (by decide))).trans (f1 v small)
    · exact Or.inr ⟨SourceHelpers.steps_trans t1
        (SourceSquadsConfigurationCount.rejects s sp data bump e1
          (f1 292 (by decide) ▸ h292) (f1 301 (by decide) ▸ h301)
          (f1 19 (by decide) ▸ h19) (f1 295 (by decide) ▸ h295)
          (f1 72 (by decide) ▸ h72) count),Or.inr count⟩
  · exact Or.inr ⟨SourceSquadsConfigurationMemberLength.rejects s sp env
      bump length h301 h224 h297 h72 h295 enough,Or.inl enough⟩
end VaultV1.Proofs.SourceSquadsConfigurationMembersPrefix
