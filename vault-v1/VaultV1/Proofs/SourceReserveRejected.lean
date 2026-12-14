import VaultV1.Proofs.SourceReserve
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceReserveRejected
open SourceReserve

/-- Unsupported authentic Rent policies return the same explicit program error
in the real adapter and actual extracted block, after only the Rent buffer write. -/
theorem rejected (s : SvmState) (p sp : UInt64) (env : MonoEnv)
    (pointer : env.vars 6 = some (.scalar p)) (eight : env.vars 11 = some (.scalar 8))
    (nonzero : p ≠ 0) (low : p.toNat < ACC_MEM_LO.toNat) (aligned : p.toNat % 8 = 0)
    (unsupported : ¬ SupportedRent s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits) :
    ∃ t, reserveFromSysvar p s = .err Err.unsupportedSysvar t ∧
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_130 env [] ⟨s.mem,s.toMeta,sp⟩)
        (.halted ⟨Err.unsupportedSysvar,t.mem,t.toMeta⟩) := by
  obtain ⟨t, get, _, rate, threshold, _, _, _⟩ :=
    (sysGetRent_spec p s).2 nonzero low aligned
  have run : reserveFromSysvar p s = .err Err.unsupportedSysvar t := by
    by_cases one : s.rent.exemptionThresholdBits = rentThresholdOne
    · have bound : ¬ s.rent.lamportsPerByteYear ≤ rentRateBoundOne := fun h => unsupported (Or.inl ⟨one,h⟩)
      simp [reserveFromSysvar, getRent, Bind.bind, SolanaM.bind, get, SolanaM.require, SolanaM.pure,
        SolanaM.fail, loadU64, rawLoadU64, rate, threshold, reserveFromParams, one, bound]
    · by_cases two : s.rent.exemptionThresholdBits = rentThresholdTwo
      · have bound : ¬ s.rent.lamportsPerByteYear ≤ rentRateBoundTwo := fun h => unsupported (Or.inr ⟨two,h⟩)
        simp [reserveFromSysvar, getRent, Bind.bind, SolanaM.bind, get, SolanaM.require, SolanaM.pure,
          SolanaM.fail, loadU64, rawLoadU64, rate, threshold, reserveFromParams, two, bound, rentThresholdOne, rentThresholdTwo]
      · simp [reserveFromSysvar, getRent, Bind.bind, SolanaM.bind, get, SolanaM.require, SolanaM.pure,
          SolanaM.fail, loadU64, rawLoadU64, rate, threshold, reserveFromParams, one, two]
  refine ⟨t, run, ?_⟩
  refine .step (.letVal (SourceRent.syscall_ok _ _ env 6 p s t sp 0 pointer get)) ?_
  source_steps
  refine .step (.letVal (load64_rhs _ _ 6 162 p (by simp [MonoEnv.bind, pointer]) (by rfl))) ?_
  source_steps
  refine .step (.letVal (u64_add _ _ 6 11 p 8
    (by simp [MonoEnv.bind, pointer]) (by simp [MonoEnv.bind, eight]))) ?_
  source_steps
  simp only [SourceHelpers.word_mask, ← svmState_readU64_eq_loadBytes, rate, threshold]
  source_steps

  by_cases one : s.rent.exemptionThresholdBits = rentThresholdOne
  · have bound : ¬ s.rent.lamportsPerByteYear ≤ rentRateBoundOne := fun h => unsupported (Or.inl ⟨one,h⟩)
    simp only [one]
    source_steps
    simp only [SourceHelpers.word_mask, bound, decide_false, boolW]
    source_steps
  · by_cases two : s.rent.exemptionThresholdBits = rentThresholdTwo
    · have bound : ¬ s.rent.lamportsPerByteYear ≤ rentRateBoundTwo := fun h => unsupported (Or.inr ⟨two,h⟩)
      simp only [two]
      source_steps
      simp only [SourceHelpers.word_mask, bound, decide_false, boolW]
      source_steps
    · simp only [beq_eq_false_iff_ne.mpr one, boolW]
      source_steps
      simp only [SourceHelpers.word_mask, beq_eq_false_iff_ne.mpr two, boolW]
      source_steps
/-- Compose the checked error path with a caller's output comparison. -/
theorem compose (s : SvmState) (p sp : UInt64) (env : MonoEnv) (out : MonoState)
    (pointer : env.vars 6 = some (.scalar p)) (eight : env.vars 11 = some (.scalar 8))
    (nonzero : p ≠ 0) (low : p.toNat < ACC_MEM_LO.toNat) (aligned : p.toNat % 8 = 0)
    (unsupported : ¬ SupportedRent s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits)
    (next : ∀ t, reserveFromSysvar p s = .err Err.unsupportedSysvar t →
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.halted ⟨Err.unsupportedSysvar,t.mem,t.toMeta⟩) out) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_130 env [] ⟨s.mem,s.toMeta,sp⟩) out := by
  obtain ⟨t, run, trace⟩ := rejected s p sp env pointer eight nonzero low aligned unsupported
  exact SourceHelpers.steps_trans trace (next t run)

end VaultV1.Proofs.SourceReserveRejected
