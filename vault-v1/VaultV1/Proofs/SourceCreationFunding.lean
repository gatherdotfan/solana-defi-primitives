import VaultV1.Proofs.SourceCreationReserve
import VaultV1.Proofs.SourceCreationReserveRejected
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs SourceReserve
namespace VaultV1.Proofs.SourceCreationFunding

/-- The actual balance checks after obtaining the raw current reserve. -/
def check (vault : AccountView) (raw : UInt64) : SolanaM Unit := do
  let funding ← AccountView.lamports vault
  SolanaM.require (funding >= retainedReserve raw && funding > 0) Err.insufficientFunds

theorem source_run (s : SvmState) (vault : Ptr) (raw : UInt64) :
    check vault raw s =
      if retainedReserve raw ≤ s.readU64 (vault + 72) ∧ 0 < s.readU64 (vault + 72) then .ok () s
      else .err Err.insufficientFunds s := by
  simp only [check,AccountView.lamports,ABI.accLamportsOffset,rawLoadU64,Bind.bind,SolanaM.bind,
    SolanaM.require,Bool.and_eq_true,decide_eq_true_eq]
  split <;> rfl

/-- This actual lexical error join needs no captured data values. -/
theorem funds_error (s : SvmState) (sp : Ptr) (env captured : MonoEnv)
    (unit : env.vars 343 = some .erased)
    (join : env.findJp 2 = some ⟨[3],ArtifactFrontier.code_2,captured.vars,captured.jps⟩) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_789 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.insufficientFunds,s.mem,s.toMeta⟩) := by
  refine .step (.jmp (by
    simp only [jmpTarget,join,evalAtoms,evalAtom,unit]
    rfl)) ?_
  source_steps

theorem accepts (s : SvmState) (sp vault raw : Ptr) (env : MonoEnv) (kont : MonoKont)
    (h12 : env.vars 12 = some (.scalar vault))
    (h336 : env.vars 336 = some .erased)
    (h338 : env.vars 338 = some (.scalar raw))
    (h273 : env.vars 273 = some (.scalar 0))
    (enough : retainedReserve raw ≤ s.readU64 (vault + 72))
    (positive : 0 < s.readU64 (vault + 72)) :
    ∃ next,
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_910 env kont ⟨s.mem,s.toMeta,sp⟩)
        (.running ArtifactFrontier.code_901 next kont ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 339 = some (.scalar 72) ∧
      next.vars 340 = some (.scalar (vault + 72)) ∧
      next.vars 342 = some (.scalar (s.readU64 (vault + 72))) ∧
      next.vars 343 = some .erased ∧
      next.vars 344 = some (.scalar (retainedReserve raw)) ∧
      (∀ v, v < 339 → next.vars v = env.vars v) ∧ next.jps = env.jps := by
  refine ⟨?next,?rest⟩
  case rest =>
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · repeat' first
        | exact .refl _
        | refine .step (.letVal (by
            simp only [evalRhs,evalAtoms,evalAtom,lookup_bind,↓reduceIte,h12,h336,h338,h273] <;> rfl)) ?_
        | (refine .step (.letCall (by
              simp only [evalRhs,evalAtoms,evalAtom,lookup_bind,h338] <;> rfl)) ?_
           refine SourceHelpers.steps_trans (SourceHelpers.retainedReserve_returns raw _ _ _ _ _) ?_)
        | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
        | simp only [SourceHelpers.word_mask,← svmState_readU64_eq_loadBytes,enough,positive,boolW]
    · simp only [lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · simp only [lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · simp only [lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · simp only [lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · simp only [lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · intro v small
      simp only [lookup_bind]
      have neq (n : Nat) (bound : 339 ≤ n) : v ≠ n := by
        intro eq
        exact (Nat.not_lt_of_ge bound) (eq ▸ small)
      simp only [neq 339 (by decide),neq 340 (by decide),neq 341 (by decide),neq 342 (by decide),
        neq 343 (by decide),neq 344 (by decide),neq 345 (by decide),neq 346 (by decide),↓reduceIte]
    · rfl

theorem rejects_reserve (s : SvmState) (sp vault raw : Ptr) (env captured : MonoEnv)
    (h12 : env.vars 12 = some (.scalar vault))
    (h336 : env.vars 336 = some .erased)
    (h338 : env.vars 338 = some (.scalar raw))
    (_h273 : env.vars 273 = some (.scalar 0))
    (join : env.findJp 2 = some ⟨[3],ArtifactFrontier.code_2,captured.vars,captured.jps⟩)
    (bad : ¬ retainedReserve raw ≤ s.readU64 (vault + 72)) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_910 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.insufficientFunds,s.mem,s.toMeta⟩) := by
  repeat' first
    | exact .refl _
    | exact funds_error s sp _ captured (by rfl) (by simpa only [findJp_bind] using join)
    | refine .step (.letVal (by
        simp only [evalRhs,evalAtoms,evalAtom,lookup_bind,↓reduceIte,h12,h336,h338] <;> rfl)) ?_
    | (refine .step (.letCall (by
          simp only [evalRhs,evalAtoms,evalAtom,lookup_bind,h338] <;> rfl)) ?_
       refine SourceHelpers.steps_trans (SourceHelpers.retainedReserve_returns raw _ _ _ _ _) ?_)
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | simp only [SourceHelpers.word_mask,← svmState_readU64_eq_loadBytes,bad,boolW]

theorem rejects_positive (s : SvmState) (sp vault raw : Ptr) (env captured : MonoEnv)
    (h12 : env.vars 12 = some (.scalar vault))
    (h336 : env.vars 336 = some .erased)
    (h338 : env.vars 338 = some (.scalar raw))
    (h273 : env.vars 273 = some (.scalar 0))
    (join : env.findJp 2 = some ⟨[3],ArtifactFrontier.code_2,captured.vars,captured.jps⟩)
    (enough : retainedReserve raw ≤ s.readU64 (vault + 72))
    (bad : ¬ 0 < s.readU64 (vault + 72)) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_910 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.insufficientFunds,s.mem,s.toMeta⟩) := by
  repeat' first
    | exact .refl _
    | exact funds_error s sp _ captured (by rfl) (by simpa only [findJp_bind] using join)
    | refine .step (.letVal (by
        simp only [evalRhs,evalAtoms,evalAtom,lookup_bind,↓reduceIte,h12,h336,h338,h273] <;> rfl)) ?_
    | (refine .step (.letCall (by
          simp only [evalRhs,evalAtoms,evalAtom,lookup_bind,h338] <;> rfl)) ?_
       refine SourceHelpers.steps_trans (SourceHelpers.retainedReserve_returns raw _ _ _ _ _) ?_)
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | simp only [SourceHelpers.word_mask,← svmState_readU64_eq_loadBytes,enough,bad,boolW]

/-- Complete actual funding stage; both rejection conditions are derived here. -/
theorem all_outcomes (s : SvmState) (sp vault raw : Ptr) (env captured : MonoEnv)
    (h12 : env.vars 12 = some (.scalar vault))
    (h336 : env.vars 336 = some .erased)
    (h338 : env.vars 338 = some (.scalar raw))
    (h273 : env.vars 273 = some (.scalar 0))
    (join : env.findJp 2 = some ⟨[3],ArtifactFrontier.code_2,captured.vars,captured.jps⟩) :
    (∃ next, check vault raw s = .ok () s ∧
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_910 env [] ⟨s.mem,s.toMeta,sp⟩)
        (.running ArtifactFrontier.code_901 next [] ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 339 = some (.scalar 72) ∧
      next.vars 340 = some (.scalar (vault + 72)) ∧
      next.vars 342 = some (.scalar (s.readU64 (vault + 72))) ∧
      next.vars 343 = some .erased ∧
      next.vars 344 = some (.scalar (retainedReserve raw)) ∧
      (∀ v, v < 339 → next.vars v = env.vars v) ∧ next.jps = env.jps) ∨
    check vault raw s = .err Err.insufficientFunds s ∧
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_910 env [] ⟨s.mem,s.toMeta,sp⟩)
        (.halted ⟨Err.insufficientFunds,s.mem,s.toMeta⟩) := by
  by_cases enough : retainedReserve raw ≤ s.readU64 (vault + 72)
  · by_cases positive : 0 < s.readU64 (vault + 72)
    · obtain ⟨next,trace,h339,h340,h342,h343,h344,frame,jps⟩ :=
        accepts s sp vault raw env [] h12 h336 h338 h273 enough positive
      refine Or.inl ⟨next,?_,trace,h339,h340,h342,h343,h344,frame,jps⟩
      simp only [source_run,enough,positive,true_and,↓reduceIte]
    · exact Or.inr ⟨by simp only [source_run,positive,and_false,↓reduceIte],
        rejects_positive s sp vault raw env captured h12 h336 h338 h273 join enough positive⟩
  · exact Or.inr ⟨by simp only [source_run,enough,false_and,↓reduceIte],
      rejects_reserve s sp vault raw env captured h12 h336 h338 h273 join enough⟩

/-- The authoritative continuation after funding acceptance. -/
def afterFunding (buffer : Ptr) (vault recipient multisig keyA keyB keyC system : AccountView)
    (ix programId : Ptr) : SolanaM Unit := do
  Squads.validateCurrentSquadsAt (buffer + squadsWorkspaceOff) multisig recipient (AccountView.keyPtr keyA)
    (AccountView.keyPtr keyB) (AccountView.keyPtr keyC) (← loadU8 ix 1)
  initializeVaultAt (buffer + initWorkspaceOff) vault recipient keyA keyB keyC system programId

theorem decomposition (buffer : Ptr) (vault recipient multisig keyA keyB keyC system : AccountView)
    (ix programId : Ptr) :
    SourceCreationAccountModel.afterAccounts buffer vault recipient multisig keyA keyB keyC system ix programId =
      (do
        let raw ← reserveFromSysvar buffer
        check vault raw
        afterFunding buffer vault recipient multisig keyA keyB keyC system ix programId) := by
  simp only [SourceCreationAccountModel.afterAccounts,vaultReserveAt,check,afterFunding,bind_assoc,pure_bind]

end VaultV1.Proofs.SourceCreationFunding
