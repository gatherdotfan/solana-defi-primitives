import VaultV1.Proofs.SourceSquadsConfigurationZeroRest
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceSquadsConfigurationZeroAll

theorem accepts (s : SvmState) (sp data : Ptr) (env : MonoEnv) (kont : MonoKont)
    (h390 : env.vars 390 = some (.scalar data))
    (h284 : env.vars 284 = some (.scalar 40))
    (h11 : env.vars 11 = some (.scalar 8))
    (h161 : env.vars 161 = some (.scalar 16))
    (h168 : env.vars 168 = some (.scalar 24))
    (h393 : env.vars 393 = some .erased)
    (h273 : env.vars 273 = some (.scalar 0))
    (z0 : s.readU64 (data + 40) = 0)
    (z1 : s.readU64 (data + 40 + 8) = 0)
    (z2 : s.readU64 (data + 40 + 16) = 0)
    (z3 : s.readU64 (data + 40 + 24) = 0) :
    ∃ next, MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_853 env kont ⟨s.mem,s.toMeta,sp⟩)
      (.running ArtifactFrontier.code_833 next kont ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 390 = some (.scalar data) ∧
      next.vars 396 = some (.scalar (data + 40)) ∧
      next.vars 414 = some .erased ∧
      next.jps = env.jps ∧
      (∀ v, v < 396 → next.vars v = env.vars v) := by
  obtain ⟨e1,t1,p396,p399,j1,f1⟩ :=
    SourceSquadsConfigurationZero.accepts_first s sp data env kont h390 h284 h393 h273 z0
  obtain ⟨e2,t2,_,p404,j2,f2⟩ :=
    SourceSquadsConfigurationZeroRest.accepts_second s sp (data + 40) e1 kont
      p396 ((f1 11 (by decide)).trans h11) p399
      ((f1 273 (by decide)).trans h273) z1
  have p396' := (f2 396 (by decide)).trans p396
  obtain ⟨e3,t3,_,p409,j3,f3⟩ :=
    SourceSquadsConfigurationZeroRest.accepts_third s sp (data + 40) e2 kont
      p396' ((f2 161 (by decide)).trans ((f1 161 (by decide)).trans h161)) p404
      ((f2 273 (by decide)).trans ((f1 273 (by decide)).trans h273)) z2
  have p396'' := (f3 396 (by decide)).trans p396'
  obtain ⟨e4,t4,_,p414,j4,f4⟩ :=
    SourceSquadsConfigurationZeroRest.accepts_fourth s sp (data + 40) e3 kont
      p396'' ((f3 168 (by decide)).trans ((f2 168 (by decide)).trans
        ((f1 168 (by decide)).trans h168))) p409
      ((f3 273 (by decide)).trans ((f2 273 (by decide)).trans
        ((f1 273 (by decide)).trans h273))) z3
  refine ⟨e4, SourceHelpers.steps_trans t1
    (SourceHelpers.steps_trans t2 (SourceHelpers.steps_trans t3 t4)),
    (f4 390 (by decide)).trans ((f3 390 (by decide)).trans
      ((f2 390 (by decide)).trans ((f1 390 (by decide)).trans h390))),
    (f4 396 (by decide)).trans p396'',p414,
    j4.trans (j3.trans (j2.trans j1)),?_⟩
  intro v small
  exact (f4 v (Nat.lt_trans small (by decide))).trans
    ((f3 v (Nat.lt_trans small (by decide))).trans
      ((f2 v (Nat.lt_trans small (by decide))).trans (f1 v small)))
end VaultV1.Proofs.SourceSquadsConfigurationZeroAll
