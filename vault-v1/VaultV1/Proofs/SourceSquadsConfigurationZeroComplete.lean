import VaultV1.Proofs.SourceSquadsConfigurationZeroAll
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceSquadsConfigurationZeroComplete

theorem all_outcomes (s : SvmState) (sp data : Ptr) (env : MonoEnv)
    (h390 : env.vars 390 = some (.scalar data))
    (h284 : env.vars 284 = some (.scalar 40))
    (h11 : env.vars 11 = some (.scalar 8))
    (h161 : env.vars 161 = some (.scalar 16))
    (h168 : env.vars 168 = some (.scalar 24))
    (h393 : env.vars 393 = some .erased)
    (h273 : env.vars 273 = some (.scalar 0))
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData)) :
    (∃ next, MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_853 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.running ArtifactFrontier.code_833 next [] ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 390 = some (.scalar data) ∧
      next.vars 396 = some (.scalar (data + 40)) ∧
      next.vars 414 = some .erased ∧
      next.jps = env.jps ∧
      (∀ v, v < 396 → next.vars v = env.vars v) ∧
      Squads.ZeroKey s (data + 40)) ∨
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_853 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) ∧
      ¬ Squads.ZeroKey s (data + 40) := by
  by_cases z0 : s.readU64 (data + 40) = 0
  · obtain ⟨e1,t1,p396,p399,_,f1⟩ :=
      SourceSquadsConfigurationZero.accepts_first s sp data env [] h390 h284 h393 h273 z0
    by_cases z1 : s.readU64 (data + 40 + 8) = 0
    · obtain ⟨e2,t2,_,p404,_,f2⟩ :=
        SourceSquadsConfigurationZeroRest.accepts_second s sp (data + 40) e1 []
          p396 (f1 11 (by decide) ▸ h11) p399
          (f1 273 (by decide) ▸ h273) z1
      have p396' := f2 396 (by decide) ▸ p396
      by_cases z2 : s.readU64 (data + 40 + 16) = 0
      · obtain ⟨e3,t3,_,p409,_,f3⟩ :=
          SourceSquadsConfigurationZeroRest.accepts_third s sp (data + 40) e2 []
            p396' (f2 161 (by decide) ▸ f1 161 (by decide) ▸ h161) p404
            (f2 273 (by decide) ▸ f1 273 (by decide) ▸ h273) z2
        have p396'' := f3 396 (by decide) ▸ p396'
        by_cases z3 : s.readU64 (data + 40 + 24) = 0
        · obtain ⟨e4,t4,a,b,c,d,frame⟩ := SourceSquadsConfigurationZeroAll.accepts s sp data env []
            h390 h284 h11 h161 h168 h393 h273 z0 z1 z2 z3
          exact Or.inl ⟨e4,t4,a,b,c,d,frame,by simpa only [Squads.ZeroKey,UInt64.add_zero] using
            (show s.readU64 (data + 40) = 0 ∧ s.readU64 (data + 40 + 8) = 0 ∧
              s.readU64 (data + 40 + 16) = 0 ∧ s.readU64 (data + 40 + 24) = 0 from
              ⟨z0,z1,z2,z3⟩)⟩
        · refine Or.inr ⟨SourceHelpers.steps_trans t1
            (SourceHelpers.steps_trans t2 (SourceHelpers.steps_trans t3
              (SourceSquadsConfigurationZeroRest.rejects_fourth s sp (data + 40) e3
                p396'' (f3 168 (by decide) ▸ f2 168 (by decide) ▸
                  f1 168 (by decide) ▸ h168) p409
                (f3 273 (by decide) ▸ f2 273 (by decide) ▸
                  f1 273 (by decide) ▸ h273)
                (f3 72 (by decide) ▸ f2 72 (by decide) ▸
                  f1 72 (by decide) ▸ h72) z3))),?_⟩
          simp [Squads.ZeroKey,z3]
      · refine Or.inr ⟨SourceHelpers.steps_trans t1 (SourceHelpers.steps_trans t2
          (SourceSquadsConfigurationZeroRest.rejects_third s sp (data + 40) e2
            p396' (f2 161 (by decide) ▸ f1 161 (by decide) ▸ h161) p404
            (f2 273 (by decide) ▸ f1 273 (by decide) ▸ h273)
            (f2 72 (by decide) ▸ f1 72 (by decide) ▸ h72) z2)),?_⟩
        simp [Squads.ZeroKey,z2]
    · refine Or.inr ⟨SourceHelpers.steps_trans t1
        (SourceSquadsConfigurationZeroRest.rejects_second s sp (data + 40) e1
          p396 (f1 11 (by decide) ▸ h11) p399
          (f1 273 (by decide) ▸ h273) (f1 72 (by decide) ▸ h72) z1),?_⟩
      simp [Squads.ZeroKey,z1]
  · refine Or.inr ⟨SourceSquadsConfigurationZero.rejects_first s sp data env
      h390 h284 h393 h273 h72 z0,?_⟩
    simp [Squads.ZeroKey,z0]
end VaultV1.Proofs.SourceSquadsConfigurationZeroComplete
