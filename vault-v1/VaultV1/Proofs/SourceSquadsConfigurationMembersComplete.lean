import VaultV1.Proofs.SourceSquadsConfigurationMembersPrefix
import VaultV1.Proofs.SourceSquadsConfigurationMembersDistinct
import VaultV1.Proofs.SourceSquadsConfigurationMemberKeysComplete
import VaultV1.Proofs.SourceSquadsConfigurationPermissionsComplete
import VaultV1.Proofs.SourceSquadsConfigurationMembersModel
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceSquadsConfigurationMembersComplete

theorem all_outcomes (s : SvmState) (sp data keyA keyB keyC : Ptr)
    (bump length : UInt64) (env : MonoEnv)
    (h301 : env.vars 301 = some (.scalar bump))
    (h224 : env.vars 224 = some (.scalar 99))
    (h297 : env.vars 297 = some (.scalar length))
    (h292 : env.vars 292 = some (.scalar data))
    (h19 : env.vars 19 = some (.scalar 1))
    (h295 : env.vars 295 = some .erased)
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (h132 : env.vars 132 = some (.scalar keyA))
    (h133 : env.vars 133 = some (.scalar keyB))
    (h137 : env.vars 137 = some (.scalar keyC))
    (h28 : env.vars 28 = some (.scalar 0)) :
    (∃ next, MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_774 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.running ArtifactFrontier.code_684 next [] ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 302 = some (.scalar 5) ∧
      next.vars 336 = some (.scalar 32) ∧
      next.vars 348 = some .erased ∧
      (∀ v, v < 302 → next.vars v = env.vars v) ∧
      SourceSquadsModel.members data length bump keyA keyB keyC s = .ok () s ∧
      SourceSquadsModel.permissions (data + (bump + 5)) s = .ok () s) ∨
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_774 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) ∧
      (SourceSquadsModel.members data length bump keyA keyB keyC s =
        .err Err.invalidAccountData s ∨
       (SourceSquadsModel.members data length bump keyA keyB keyC s = .ok () s ∧
        SourceSquadsModel.permissions (data + (bump + 5)) s =
          .err Err.invalidAccountData s)) := by
  rcases SourceSquadsConfigurationMembersPrefix.all_outcomes s sp data bump length env
    h301 h224 h297 h292 h19 h295 h72 with
    ⟨e1,t1,h302,h303,_,_,h310,f1,enough,count⟩ | ⟨bad,prefixBad⟩
  · rcases SourceSquadsConfigurationMembersDistinct.all_outcomes s sp keyA keyB keyC e1
      (f1 132 (by decide) ▸ h132) (f1 133 (by decide) ▸ h133)
      (f1 137 (by decide) ▸ h137) h310 (f1 72 (by decide) ▸ h72) with
      ⟨e2,t2,h321,f2,ab,ac,bc⟩ | ⟨bad,distinctBad⟩
    · rcases SourceSquadsConfigurationMemberKeysComplete.all_outcomes s sp data
        keyA keyB keyC (bump + 5) e2
        (f2 292 (by decide) ▸ f1 292 (by decide) ▸ h292)
        (f2 303 (by decide) ▸ h303)
        (f2 132 (by decide) ▸ f1 132 (by decide) ▸ h132)
        (f2 133 (by decide) ▸ f1 133 (by decide) ▸ h133)
        (f2 137 (by decide) ▸ f1 137 (by decide) ▸ h137)
        h321 (f2 72 (by decide) ▸ f1 72 (by decide) ▸ h72) with
        ⟨e3,t3,h322,h324,h326,h335,f3,a,b,c⟩ | ⟨bad,keysBad⟩
      · have perm := SourceSquadsConfigurationPermissionsComplete.all_outcomes s sp
          (data + (bump + 5)) e3 h322 h324 h326 h335
          (f3 28 (by decide) ▸ f2 28 (by decide) ▸ f1 28 (by decide) ▸ h28)
          (f3 72 (by decide) ▸ f2 72 (by decide) ▸ f1 72 (by decide) ▸ h72)
        cases hp : SourceSquadsModel.permissions (data + (bump + 5)) s with
        | ok value state =>
          obtain ⟨e4,t4,h336,h348,f4⟩ := by simpa [hp] using perm
          have same := SourceSquadsModel.permissions_unchanged s (data + (bump + 5))
          simp only [SourceSquadsModel.Unchanged,hp] at same
          cases value
          subst state
          have membersOk := SourceSquadsConfigurationMembersModel.model_good s data length bump
            keyA keyB keyC enough count ab ac bc a b c
          refine Or.inl ⟨e4,SourceHelpers.steps_trans t1
            (SourceHelpers.steps_trans t2 (SourceHelpers.steps_trans t3 t4)),
            f4 302 (by decide) ▸ f3 302 (by decide) ▸ f2 302 (by decide) ▸ h302,
            h336,h348,?_,membersOk,rfl⟩
          · intro v small
            exact (f4 v (Nat.lt_trans small (by decide))).trans
              ((f3 v (Nat.lt_trans small (by decide))).trans
              ((f2 v (Nat.lt_trans small (by decide))).trans (f1 v small)))
        | err code state =>
          obtain ⟨codeEq,bad⟩ := by simpa [hp] using perm
          have same := SourceSquadsModel.permissions_unchanged s (data + (bump + 5))
          simp only [SourceSquadsModel.Unchanged,hp] at same
          subst state
          subst code
          exact Or.inr ⟨SourceHelpers.steps_trans t1
            (SourceHelpers.steps_trans t2 (SourceHelpers.steps_trans t3 bad)),
            Or.inr ⟨SourceSquadsConfigurationMembersModel.model_good s data length bump
              keyA keyB keyC enough count ab ac bc a b c,rfl⟩⟩
      · exact Or.inr ⟨SourceHelpers.steps_trans t1
          (SourceHelpers.steps_trans t2 bad),Or.inl
          (SourceSquadsConfigurationMembersModel.model_bad_keys s data length bump
            keyA keyB keyC enough count ab ac bc keysBad)⟩
    · exact Or.inr ⟨SourceHelpers.steps_trans t1 bad,Or.inl
        (SourceSquadsConfigurationMembersModel.model_bad_distinct s data length bump
          keyA keyB keyC enough count distinctBad)⟩
  · exact Or.inr ⟨bad,Or.inl
      (SourceSquadsConfigurationMembersModel.model_bad_prefix s data length bump
        keyA keyB keyC prefixBad)⟩
end VaultV1.Proofs.SourceSquadsConfigurationMembersComplete
