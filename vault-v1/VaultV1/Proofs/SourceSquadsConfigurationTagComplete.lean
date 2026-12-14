import VaultV1.Proofs.SourceSquadsConfigurationTagChoice
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceSquadsConfigurationTagComplete

theorem all_outcomes (s : SvmState) (sp data workspace : Ptr) (env : MonoEnv)
    (h390 : env.vars 390 = some (.scalar data))
    (h419 : env.vars 419 = some .erased)
    (h26 : env.vars 26 = some (.scalar 1))
    (h6 : env.vars 6 = some (.scalar workspace))
    (h168 : env.vars 168 = some (.scalar 24))
    (h28 : env.vars 28 = some (.scalar 0))
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData)) :
    (∃ next, MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_827 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.running ArtifactFrontier.code_816 next [] ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 428 = some (.scalar (workspace + 24)) ∧
      next.vars 426 = some .erased ∧
      next.vars 430 = some (.scalar
        (if s.readU8 (data + 94) = 0 then 95 else 127)) ∧
      next.jps = env.jps ∧
      (∀ v, v < 422 → next.vars v = env.vars v) ∧
      s.readU8 (data + 94) <= 1) ∨
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_827 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) ∧
      ¬ s.readU8 (data + 94) <= 1 := by
  by_cases valid : s.readU8 (data + 94) <= 1
  · obtain ⟨e1,t1,h425,h426,j1,f1⟩ :=
      SourceSquadsConfigurationTag.accepts s sp data env [] h390 h419 h26 valid
    have choices : s.readU8 (data + 94) = 0 ∨ s.readU8 (data + 94) = 1 := by
      have h : (s.readU8 (data + 94)).toNat ≤ 1 := by
        simpa using UInt8.le_iff_toNat_le.mp valid
      have hn : (s.readU8 (data + 94)).toNat = 0 ∨
          (s.readU8 (data + 94)).toNat = 1 := by omega
      rcases hn with zero | one
      · exact Or.inl (UInt8.toNat_inj.mp (by simpa using zero))
      · exact Or.inr (UInt8.toNat_inj.mp (by simpa using one))
    rcases choices with zero | one
    · have h425' : e1.vars 425 = some (.scalar 0) := by simpa [zero] using h425
      obtain ⟨e2,t2,h428,h430,j2,f2⟩ :=
        SourceSquadsConfigurationTagChoice.zero s sp workspace e1 []
          (f1 6 (by decide) ▸ h6) (f1 168 (by decide) ▸ h168)
          h425' (f1 28 (by decide) ▸ h28)
      refine Or.inl ⟨e2,SourceHelpers.steps_trans t1 t2,h428,?_,?_,j2.trans j1,?_,valid⟩
      · exact f2 426 (by decide) ▸ h426
      · simpa [zero] using h430
      · intro v small
        exact (f2 v (Nat.lt_trans small (by decide))).trans (f1 v small)
    · have h425' : e1.vars 425 = some (.scalar 1) := by simpa [one] using h425
      obtain ⟨e2,t2,h428,h430,j2,f2⟩ :=
        SourceSquadsConfigurationTagChoice.one s sp workspace e1 []
          (f1 6 (by decide) ▸ h6) (f1 168 (by decide) ▸ h168)
          h425' (f1 28 (by decide) ▸ h28)
      refine Or.inl ⟨e2,SourceHelpers.steps_trans t1 t2,h428,?_,?_,j2.trans j1,?_,valid⟩
      · exact f2 426 (by decide) ▸ h426
      · simpa [one] using h430
      · intro v small
        exact (f2 v (Nat.lt_trans small (by decide))).trans (f1 v small)
  · exact Or.inr ⟨SourceSquadsConfigurationTag.rejects s sp data env
      h390 h419 h26 h72 valid,valid⟩
end VaultV1.Proofs.SourceSquadsConfigurationTagComplete
