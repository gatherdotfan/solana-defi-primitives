import VaultV1.Proofs.SourceCreationFunding
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceCreationRentStep

/-- Actual creation Rent-and-funding action. -/
def action (buffer vault : Ptr) : SolanaM Unit := do
  let raw ← reserveFromSysvar buffer
  SourceCreationFunding.check vault raw

/-- Complete native Rent and funding correspondence under derived workspace
geometry. No supported-policy, balance, successful-run, or halting premises. -/
theorem all_outcomes (s : SvmState) (p sp vault : Ptr) (env captured : MonoEnv)
    (pointer : env.vars 6 = some (.scalar p)) (eight : env.vars 11 = some (.scalar 8))
    (zero : env.vars 273 = some (.scalar 0))
    (vaultPtr : env.vars 12 = some (.scalar vault))
    (join : env.findJp 2 = some ⟨[3],ArtifactFrontier.code_2,captured.vars,captured.jps⟩)
    (nonzero : p ≠ 0) (low : p.toNat < ACC_MEM_LO.toNat) (aligned : p.toNat % 8 = 0) :
    (∃ t next raw, action p vault s = .ok () t ∧
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_959 env [] ⟨s.mem,s.toMeta,sp⟩)
        (.running ArtifactFrontier.code_901 next [] ⟨t.mem,t.toMeta,sp⟩) ∧
      next.vars 338 = some (.scalar raw) ∧ next.vars 336 = some .erased ∧
      next.vars 339 = some (.scalar 72) ∧
      next.vars 340 = some (.scalar (vault + 72)) ∧
      next.vars 342 = some (.scalar (t.readU64 (vault + 72))) ∧
      next.vars 343 = some .erased ∧
      next.vars 344 = some (.scalar (retainedReserve raw)) ∧
      (∀ v, v < 326 → next.vars v = env.vars v) ∧ next.jps = env.jps) ∨
    ∃ error t, error ≠ 0 ∧ action p vault s = .err error t ∧
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_959 env [] ⟨s.mem,s.toMeta,sp⟩)
        (.halted ⟨error,t.mem,t.toMeta⟩) := by
  by_cases supported : SupportedRent s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits
  · obtain ⟨raw,t,re,rrun,rtrace,r338,r336,_r331,_r335,_r333,rframe,rjps⟩ :=
      SourceCreationReserve.returns s p sp env [] pointer eight zero nonzero low aligned supported
    have rjoin : re.findJp 2 = some ⟨[3],ArtifactFrontier.code_2,captured.vars,captured.jps⟩ := by
      simpa only [MonoEnv.findJp,rjps] using join
    rcases SourceCreationFunding.all_outcomes t sp vault raw re captured
      ((rframe 12 (by decide)).trans vaultPtr) r336 r338 ((rframe 273 (by decide)).trans zero) rjoin with
      ⟨next,frun,ftrace,f339,f340,f342,f343,f344,fframe,fjps⟩ | ⟨frun,ftrace⟩
    · refine Or.inl ⟨t,next,raw,?_,SourceHelpers.steps_trans rtrace ftrace,
        (fframe 338 (by decide)).trans r338,(fframe 336 (by decide)).trans r336,
        f339,f340,f342,f343,f344,?_,fjps.trans rjps⟩
      · simp only [action,Bind.bind,SolanaM.bind,rrun,frun]
      · intro v small
        exact (fframe v (Nat.lt_of_lt_of_le small (by decide))).trans (rframe v small)
    · refine Or.inr ⟨Err.insufficientFunds,t,by decide,?_,SourceHelpers.steps_trans rtrace ftrace⟩
      simp only [action,Bind.bind,SolanaM.bind,rrun,frun]
  · obtain ⟨t,run,trace⟩ := SourceCreationReserveRejected.rejected s p sp env pointer eight zero
      nonzero low aligned supported
    refine Or.inr ⟨Err.unsupportedSysvar,t,by decide,?_,trace⟩
    simp only [action,Bind.bind,SolanaM.bind,run]

theorem decomposition (buffer : Ptr) (vault recipient multisig keyA keyB keyC system : AccountView)
    (ix programId : Ptr) :
    SourceCreationAccountModel.afterAccounts buffer vault recipient multisig keyA keyB keyC system ix programId =
      (do
        action buffer vault
        SourceCreationFunding.afterFunding buffer vault recipient multisig keyA keyB keyC system ix programId) := by
  rw [SourceCreationFunding.decomposition]
  simp only [action,bind_assoc]

end VaultV1.Proofs.SourceCreationRentStep
