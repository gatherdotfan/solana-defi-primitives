import VaultV1.Proofs.SourceSquadsConfigurationPermissionsAll
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceSquadsConfigurationPermissionsRejected

theorem rejects_a_large (s : SvmState) (sp first second third : Ptr)
    (env : MonoEnv)
    (h322 : env.vars 322 = some (.scalar first))
    (h324 : env.vars 324 = some (.scalar second))
    (h326 : env.vars 326 = some (.scalar third))
    (h335 : env.vars 335 = some .erased)
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (bad : ¬ (s.readU8 (first + 32)) < 8) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_727 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  obtain ⟨e1,t1,_,h339,_,_,h348,f1⟩ :=
    SourceSquadsConfigurationPermissionLoads.loads s sp first second third env [] h322 h324 h326 h335
  exact SourceHelpers.steps_trans t1
    (SourceSquadsConfigurationPermissionRejected.rejects_a_large s sp e1
      (s.readU8 (first + 32)) h339 h348 (f1 72 (by decide) ▸ h72) bad)

theorem rejects_a_no_vote (s : SvmState) (sp first second third : Ptr)
    (env : MonoEnv)
    (h322 : env.vars 322 = some (.scalar first))
    (h324 : env.vars 324 = some (.scalar second))
    (h326 : env.vars 326 = some (.scalar third))
    (h335 : env.vars 335 = some .erased)
    (h28 : env.vars 28 = some (.scalar 0))
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (small : (s.readU8 (first + 32)) < 8)
    (bad : (s.readU8 (first + 32)) &&& 2 = 0) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_727 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  obtain ⟨e1,t1,_,h339,_,_,h348,f1⟩ :=
    SourceSquadsConfigurationPermissionLoads.loads s sp first second third env [] h322 h324 h326 h335
  exact SourceHelpers.steps_trans t1
    (SourceSquadsConfigurationPermissionRejected.rejects_a_no_vote s sp e1
      (s.readU8 (first + 32)) h339 h348 (f1 28 (by decide) ▸ h28)
      (f1 72 (by decide) ▸ h72) small bad)
theorem rejects_b_large (s : SvmState) (sp first second third : Ptr)
    (env : MonoEnv)
    (h322 : env.vars 322 = some (.scalar first))
    (h324 : env.vars 324 = some (.scalar second))
    (h326 : env.vars 326 = some (.scalar third))
    (h335 : env.vars 335 = some .erased)
    (h28 : env.vars 28 = some (.scalar 0))
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (smallA : (s.readU8 (first + 32)) < 8)
    (voteA : (s.readU8 (first + 32)) &&& 2 ≠ 0)
    (bad : ¬ (s.readU8 (second + 32)) < 8) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_727 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  obtain ⟨e1,t1,_,h339,h343,_,h348,f1⟩ :=
    SourceSquadsConfigurationPermissionLoads.loads s sp first second third env [] h322 h324 h326 h335
  obtain ⟨e2,t2,h349,_,f2⟩ :=
    SourceSquadsConfigurationPermissionGuards.accepts_a s sp e1 []
      (s.readU8 (first + 32)) h339 (f1 28 (by decide) ▸ h28) smallA voteA
  exact SourceHelpers.steps_trans t1 (SourceHelpers.steps_trans t2
    (SourceSquadsConfigurationPermissionRejected.rejects_b_large s sp e2
      (s.readU8 (second + 32)) (f2 343 (by decide) ▸ h343) h349
      (f2 348 (by decide) ▸ h348)
      (f2 72 (by decide) ▸ f1 72 (by decide) ▸ h72) bad))

theorem rejects_b_no_vote (s : SvmState) (sp first second third : Ptr)
    (env : MonoEnv)
    (h322 : env.vars 322 = some (.scalar first))
    (h324 : env.vars 324 = some (.scalar second))
    (h326 : env.vars 326 = some (.scalar third))
    (h335 : env.vars 335 = some .erased)
    (h28 : env.vars 28 = some (.scalar 0))
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (smallA : (s.readU8 (first + 32)) < 8)
    (voteA : (s.readU8 (first + 32)) &&& 2 ≠ 0)
    (smallB : (s.readU8 (second + 32)) < 8)
    (bad : (s.readU8 (second + 32)) &&& 2 = 0) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_727 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  obtain ⟨e1,t1,_,h339,h343,_,h348,f1⟩ :=
    SourceSquadsConfigurationPermissionLoads.loads s sp first second third env [] h322 h324 h326 h335
  obtain ⟨e2,t2,h349,h351,f2⟩ :=
    SourceSquadsConfigurationPermissionGuards.accepts_a s sp e1 []
      (s.readU8 (first + 32)) h339 (f1 28 (by decide) ▸ h28) smallA voteA
  exact SourceHelpers.steps_trans t1 (SourceHelpers.steps_trans t2
    (SourceSquadsConfigurationPermissionRejected.rejects_b_no_vote s sp e2
      (s.readU8 (second + 32)) (f2 343 (by decide) ▸ h343) h349 h351
      (f2 348 (by decide) ▸ h348)
      (f2 28 (by decide) ▸ f1 28 (by decide) ▸ h28)
      (f2 72 (by decide) ▸ f1 72 (by decide) ▸ h72) smallB bad))
theorem rejects_c_large (s : SvmState) (sp first second third : Ptr)
    (env : MonoEnv)
    (h322 : env.vars 322 = some (.scalar first))
    (h324 : env.vars 324 = some (.scalar second))
    (h326 : env.vars 326 = some (.scalar third))
    (h335 : env.vars 335 = some .erased)
    (h28 : env.vars 28 = some (.scalar 0))
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (smallA : (s.readU8 (first + 32)) < 8)
    (voteA : (s.readU8 (first + 32)) &&& 2 ≠ 0)
    (smallB : (s.readU8 (second + 32)) < 8)
    (voteB : (s.readU8 (second + 32)) &&& 2 ≠ 0)
    (bad : ¬ (s.readU8 (third + 32)) < 8) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_727 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  obtain ⟨e1,t1,_,h339,h343,h347,h348,f1⟩ :=
    SourceSquadsConfigurationPermissionLoads.loads s sp first second third env [] h322 h324 h326 h335
  obtain ⟨e2,t2,h349,h351,f2⟩ :=
    SourceSquadsConfigurationPermissionGuards.accepts_a s sp e1 []
      (s.readU8 (first + 32)) h339 (f1 28 (by decide) ▸ h28) smallA voteA
  obtain ⟨e3,t3,f3⟩ :=
    SourceSquadsConfigurationPermissionGuards.accepts_b s sp e2 []
      (s.readU8 (second + 32)) (f2 343 (by decide) ▸ h343) h349 h351
      (f2 28 (by decide) ▸ f1 28 (by decide) ▸ h28) smallB voteB
  exact SourceHelpers.steps_trans t1 (SourceHelpers.steps_trans t2
    (SourceHelpers.steps_trans t3
      (SourceSquadsConfigurationPermissionRejected.rejects_c_large s sp e3
        (s.readU8 (third + 32))
        (f3 347 (by decide) ▸ f2 347 (by decide) ▸ h347)
        (f3 349 (by decide) ▸ h349)
        (f3 348 (by decide) ▸ f2 348 (by decide) ▸ h348)
        (f3 72 (by decide) ▸ f2 72 (by decide) ▸ f1 72 (by decide) ▸ h72) bad)))

theorem rejects_c_no_vote (s : SvmState) (sp first second third : Ptr)
    (env : MonoEnv)
    (h322 : env.vars 322 = some (.scalar first))
    (h324 : env.vars 324 = some (.scalar second))
    (h326 : env.vars 326 = some (.scalar third))
    (h335 : env.vars 335 = some .erased)
    (h28 : env.vars 28 = some (.scalar 0))
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (smallA : (s.readU8 (first + 32)) < 8)
    (voteA : (s.readU8 (first + 32)) &&& 2 ≠ 0)
    (smallB : (s.readU8 (second + 32)) < 8)
    (voteB : (s.readU8 (second + 32)) &&& 2 ≠ 0)
    (smallC : (s.readU8 (third + 32)) < 8)
    (bad : (s.readU8 (third + 32)) &&& 2 = 0) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_727 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  obtain ⟨e1,t1,_,h339,h343,h347,h348,f1⟩ :=
    SourceSquadsConfigurationPermissionLoads.loads s sp first second third env [] h322 h324 h326 h335
  obtain ⟨e2,t2,h349,h351,f2⟩ :=
    SourceSquadsConfigurationPermissionGuards.accepts_a s sp e1 []
      (s.readU8 (first + 32)) h339 (f1 28 (by decide) ▸ h28) smallA voteA
  obtain ⟨e3,t3,f3⟩ :=
    SourceSquadsConfigurationPermissionGuards.accepts_b s sp e2 []
      (s.readU8 (second + 32)) (f2 343 (by decide) ▸ h343) h349 h351
      (f2 28 (by decide) ▸ f1 28 (by decide) ▸ h28) smallB voteB
  exact SourceHelpers.steps_trans t1 (SourceHelpers.steps_trans t2
    (SourceHelpers.steps_trans t3
      (SourceSquadsConfigurationPermissionRejected.rejects_c_no_vote s sp e3
        (s.readU8 (third + 32))
        (f3 347 (by decide) ▸ f2 347 (by decide) ▸ h347)
        (f3 349 (by decide) ▸ h349)
        (f3 351 (by decide) ▸ h351)
        (f3 348 (by decide) ▸ f2 348 (by decide) ▸ h348)
        (f3 28 (by decide) ▸ f2 28 (by decide) ▸ f1 28 (by decide) ▸ h28)
        (f3 72 (by decide) ▸ f2 72 (by decide) ▸ f1 72 (by decide) ▸ h72)
        smallC bad)))
theorem reaches_pairs (s : SvmState) (sp first second third : Ptr)
    (env : MonoEnv)
    (h322 : env.vars 322 = some (.scalar first))
    (h324 : env.vars 324 = some (.scalar second))
    (h326 : env.vars 326 = some (.scalar third))
    (h335 : env.vars 335 = some .erased)
    (h28 : env.vars 28 = some (.scalar 0))
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (smallA : (s.readU8 (first + 32)) < 8)
    (voteA : (s.readU8 (first + 32)) &&& 2 ≠ 0)
    (smallB : (s.readU8 (second + 32)) < 8)
    (voteB : (s.readU8 (second + 32)) &&& 2 ≠ 0)
    (smallC : (s.readU8 (third + 32)) < 8)
    (voteC : (s.readU8 (third + 32)) &&& 2 ≠ 0) :
    ∃ next, MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_727 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.running ArtifactFrontier.code_694 next [] ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 339 = some (.scalar (s.readU8 (first + 32)).toUInt64) ∧
      next.vars 343 = some (.scalar (s.readU8 (second + 32)).toUInt64) ∧
      next.vars 347 = some (.scalar (s.readU8 (third + 32)).toUInt64) ∧
      next.vars 348 = some .erased ∧
      next.vars 72 = some (.scalar Err.invalidAccountData) := by
  obtain ⟨e1,t1,_,h339,h343,h347,h348,f1⟩ :=
    SourceSquadsConfigurationPermissionLoads.loads s sp first second third env [] h322 h324 h326 h335
  obtain ⟨e2,t2,h349,h351,f2⟩ :=
    SourceSquadsConfigurationPermissionGuards.accepts_a s sp e1 []
      (s.readU8 (first + 32)) h339 (f1 28 (by decide) ▸ h28) smallA voteA
  obtain ⟨e3,t3,f3⟩ :=
    SourceSquadsConfigurationPermissionGuards.accepts_b s sp e2 []
      (s.readU8 (second + 32)) (f2 343 (by decide) ▸ h343) h349 h351
      (f2 28 (by decide) ▸ f1 28 (by decide) ▸ h28) smallB voteB
  obtain ⟨e4,t4,f4⟩ :=
    SourceSquadsConfigurationPermissionGuards.accepts_c s sp e3 []
      (s.readU8 (third + 32))
      (f3 347 (by decide) ▸ f2 347 (by decide) ▸ h347)
      (f3 349 (by decide) ▸ h349) (f3 351 (by decide) ▸ h351)
      (f3 28 (by decide) ▸ f2 28 (by decide) ▸ f1 28 (by decide) ▸ h28)
      smallC voteC
  refine ⟨e4,SourceHelpers.steps_trans t1 (SourceHelpers.steps_trans t2
    (SourceHelpers.steps_trans t3 t4)),?_,?_,?_,?_,?_⟩
  · exact f4 339 (by decide) ▸ f3 339 (by decide) ▸ f2 339 (by decide) ▸ h339
  · exact f4 343 (by decide) ▸ f3 343 (by decide) ▸ f2 343 (by decide) ▸ h343
  · exact f4 347 (by decide) ▸ f3 347 (by decide) ▸ f2 347 (by decide) ▸ h347
  · exact f4 348 (by decide) ▸ f3 348 (by decide) ▸ f2 348 (by decide) ▸ h348
  · exact f4 72 (by decide) ▸ f3 72 (by decide) ▸ f2 72 (by decide) ▸
      f1 72 (by decide) ▸ h72

theorem rejects_pairs (s : SvmState) (sp first second third : Ptr)
    (env : MonoEnv)
    (h322 : env.vars 322 = some (.scalar first))
    (h324 : env.vars 324 = some (.scalar second))
    (h326 : env.vars 326 = some (.scalar third))
    (h335 : env.vars 335 = some .erased)
    (h28 : env.vars 28 = some (.scalar 0))
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (smallA : (s.readU8 (first + 32)) < 8)
    (voteA : (s.readU8 (first + 32)) &&& 2 ≠ 0)
    (smallB : (s.readU8 (second + 32)) < 8)
    (voteB : (s.readU8 (second + 32)) &&& 2 ≠ 0)
    (smallC : (s.readU8 (third + 32)) < 8)
    (voteC : (s.readU8 (third + 32)) &&& 2 ≠ 0)
    (bad : (s.readU8 (first + 32)) ||| (s.readU8 (second + 32)) ≠ 7 ∨
      ((s.readU8 (first + 32)) ||| (s.readU8 (second + 32)) = 7 ∧
        (s.readU8 (first + 32)) ||| (s.readU8 (third + 32)) ≠ 7) ∨
      ((s.readU8 (first + 32)) ||| (s.readU8 (second + 32)) = 7 ∧
        (s.readU8 (first + 32)) ||| (s.readU8 (third + 32)) = 7 ∧
        (s.readU8 (second + 32)) ||| (s.readU8 (third + 32)) ≠ 7)) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_727 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  obtain ⟨e4,t4,h339,h343,h347,h348,h72'⟩ :=
    reaches_pairs s sp first second third env h322 h324 h326 h335 h28 h72
      smallA voteA smallB voteB smallC voteC
  rcases bad with hab | ⟨hab,hac⟩ | ⟨hab,hac,hbc⟩
  · exact SourceHelpers.steps_trans t4
      (SourceSquadsConfigurationPermissionRejected.rejects_ab s sp e4
        (s.readU8 (first + 32)) (s.readU8 (second + 32))
        h339 h343 h348 h72' hab)
  · obtain ⟨e5,t5,h361,f5⟩ :=
      SourceSquadsConfigurationPermissionGuards.accepts_ab s sp e4 []
        (s.readU8 (first + 32)) (s.readU8 (second + 32)) h339 h343 hab
    exact SourceHelpers.steps_trans t4 (SourceHelpers.steps_trans t5
      (SourceSquadsConfigurationPermissionRejected.rejects_ac s sp e5
        (s.readU8 (first + 32)) (s.readU8 (third + 32))
        (f5 339 (by decide) ▸ h339) (f5 347 (by decide) ▸ h347)
        h361 (f5 348 (by decide) ▸ h348) (f5 72 (by decide) ▸ h72') hac))
  · obtain ⟨e5,t5,h361,f5⟩ :=
      SourceSquadsConfigurationPermissionGuards.accepts_ab s sp e4 []
        (s.readU8 (first + 32)) (s.readU8 (second + 32)) h339 h343 hab
    obtain ⟨e6,t6,f6⟩ :=
      SourceSquadsConfigurationPermissionGuards.accepts_ac s sp e5 []
        (s.readU8 (first + 32)) (s.readU8 (third + 32))
        (f5 339 (by decide) ▸ h339) (f5 347 (by decide) ▸ h347) h361 hac
    exact SourceHelpers.steps_trans t4 (SourceHelpers.steps_trans t5
      (SourceHelpers.steps_trans t6
        (SourceSquadsConfigurationPermissionRejected.rejects_bc s sp e6
          (s.readU8 (second + 32)) (s.readU8 (third + 32))
          (f6 343 (by decide) ▸ f5 343 (by decide) ▸ h343)
          (f6 347 (by decide) ▸ f5 347 (by decide) ▸ h347)
          (f6 361 (by decide) ▸ h361)
          (f6 348 (by decide) ▸ f5 348 (by decide) ▸ h348)
          (f6 72 (by decide) ▸ f5 72 (by decide) ▸ h72') hbc)))
end VaultV1.Proofs.SourceSquadsConfigurationPermissionsRejected
