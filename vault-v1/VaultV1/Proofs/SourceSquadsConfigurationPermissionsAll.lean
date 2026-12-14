import VaultV1.Proofs.SourceSquadsConfigurationPermissionRejected
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceSquadsConfigurationPermissionsAll

theorem accepts (s : SvmState) (sp first second third : Ptr)
    (env : MonoEnv) (kont : MonoKont)
    (h322 : env.vars 322 = some (.scalar first))
    (h324 : env.vars 324 = some (.scalar second))
    (h326 : env.vars 326 = some (.scalar third))
    (h335 : env.vars 335 = some .erased)
    (h28 : env.vars 28 = some (.scalar 0))
    (ha : (s.readU8 (first + 32)) < 8)
    (hav : (s.readU8 (first + 32)) &&& 2 ≠ 0)
    (hb : (s.readU8 (second + 32)) < 8)
    (hbv : (s.readU8 (second + 32)) &&& 2 ≠ 0)
    (hc : (s.readU8 (third + 32)) < 8)
    (hcv : (s.readU8 (third + 32)) &&& 2 ≠ 0)
    (hab : (s.readU8 (first + 32)) ||| (s.readU8 (second + 32)) = 7)
    (hac : (s.readU8 (first + 32)) ||| (s.readU8 (third + 32)) = 7)
    (hbc : (s.readU8 (second + 32)) ||| (s.readU8 (third + 32)) = 7) :
    ∃ next, MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_727 env kont ⟨s.mem,s.toMeta,sp⟩)
      (.running ArtifactFrontier.code_684 next kont ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 336 = some (.scalar 32) ∧
      next.vars 348 = some .erased ∧
      (∀ v, v < 336 → next.vars v = env.vars v) := by
  obtain ⟨e1,t1,h336,h339,h343,h347,h348,f1⟩ :=
    SourceSquadsConfigurationPermissionLoads.loads s sp first second third env kont h322 h324 h326 h335
  obtain ⟨e2,t2,h349,h351,f2⟩ :=
    SourceSquadsConfigurationPermissionGuards.accepts_a s sp e1 kont
      (s.readU8 (first + 32)) h339 (f1 28 (by decide) ▸ h28) ha hav
  obtain ⟨e3,t3,f3⟩ :=
    SourceSquadsConfigurationPermissionGuards.accepts_b s sp e2 kont
      (s.readU8 (second + 32)) (f2 343 (by decide) ▸ h343) h349 h351
      (f2 28 (by decide) ▸ f1 28 (by decide) ▸ h28) hb hbv
  obtain ⟨e4,t4,f4⟩ :=
    SourceSquadsConfigurationPermissionGuards.accepts_c s sp e3 kont
      (s.readU8 (third + 32)) (f3 347 (by decide) ▸ f2 347 (by decide) ▸ h347)
      (f3 349 (by decide) ▸ h349) (f3 351 (by decide) ▸ h351)
      (f3 28 (by decide) ▸ f2 28 (by decide) ▸ f1 28 (by decide) ▸ h28) hc hcv
  obtain ⟨e5,t5,f5⟩ :=
    SourceSquadsConfigurationPermissionGuards.accepts_pairs s sp e4 kont
      (s.readU8 (first + 32)) (s.readU8 (second + 32)) (s.readU8 (third + 32))
      (f4 339 (by decide) ▸ f3 339 (by decide) ▸ f2 339 (by decide) ▸ h339)
      (f4 343 (by decide) ▸ f3 343 (by decide) ▸ f2 343 (by decide) ▸ h343)
      (f4 347 (by decide) ▸ f3 347 (by decide) ▸ f2 347 (by decide) ▸ h347)
      hab hac hbc
  refine ⟨e5,SourceHelpers.steps_trans t1 (SourceHelpers.steps_trans t2
    (SourceHelpers.steps_trans t3 (SourceHelpers.steps_trans t4 t5))),?_,?_,?_⟩
  · exact f5 336 (by decide) ▸ f4 336 (by decide) ▸ f3 336 (by decide) ▸
      f2 336 (by decide) ▸ h336
  · exact f5 348 (by decide) ▸ f4 348 (by decide) ▸ f3 348 (by decide) ▸
      f2 348 (by decide) ▸ h348
  · intro v hv
    have h360 : v < 360 := Nat.lt_trans hv (by decide)
    have h357 : v < 357 := Nat.lt_trans hv (by decide)
    have h354 : v < 354 := Nat.lt_trans hv (by decide)
    have h349 : v < 349 := Nat.lt_trans hv (by decide)
    calc
      e5.vars v = e4.vars v := f5 v h360
      _ = e3.vars v := f4 v h357
      _ = e2.vars v := f3 v h354
      _ = e1.vars v := f2 v h349
      _ = env.vars v := f1 v hv
end VaultV1.Proofs.SourceSquadsConfigurationPermissionsAll
