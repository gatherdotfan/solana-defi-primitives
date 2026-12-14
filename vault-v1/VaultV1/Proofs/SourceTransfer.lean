import VaultV1.Proofs.SourceReserve
import VaultV1.Proofs.Transfer
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs

namespace VaultV1.Proofs.SourceTransfer

/-- Actual extracted transfer continuation matches the real helper for every
memory and raw rent result, including insufficient balance, reserve rejection,
and recipient overflow. The theorem preserves exact memory and host metadata;
it requires neither a successful handler run nor valid/disjoint account pointers. -/
theorem all_outcomes (s : SvmState) (sp ix vault recipient raw : UInt64) (env : MonoEnv)
    (ixValue : env.vars 72 = some (.scalar ix)) (oneValue : env.vars 19 = some (.scalar 1))
    (vaultValue : env.vars 41 = some (.scalar vault))
    (recipientValue : env.vars 44 = some (.scalar recipient))
    (rawValue : env.vars 74 = some (.scalar raw)) (stateValue : env.vars 75 = some .erased) :
    let result := SolanaM.runEntry
      (transferWithReserve vault recipient (s.readU64 (ix + 1)) (retainedReserve raw)) s
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_59 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨result.1, result.2.mem, result.2.toMeta⟩) := by
  refine .step (.letVal (SourceReserve.u64_add env _ 72 19 ix 1 ixValue oneValue)) ?_
  source_steps
  refine .step (.letVal (SourceReserve.load64_rhs _ _ 76 75 ((ix + 1) &&& 18446744073709551615)
    (by rfl) (by simp [MonoEnv.bind, stateValue]))) ?_
  source_steps
  refine .step (.letVal (SourceReserve.u64_add _ _ 41 80 vault 72
    (by simp [MonoEnv.bind, vaultValue]) (by rfl))) ?_
  source_steps
  simp only [SourceHelpers.word_mask, ← svmState_readU64_eq_loadBytes]
  by_cases enough : s.readU64 (ix + 1) ≤ s.readU64 (vault + 72)
  · simp only [enough, decide_true, boolW, ↓reduceIte]
    source_steps
    refine .step (.letCall (by simp only [evalRhs, evalAtoms, evalAtom,
      SourceReserve.lookup_bind, rawValue]; rfl)) ?_
    refine SourceHelpers.steps_trans (SourceHelpers.retainedReserve_returns raw _ _ _ _ _) ?_
    source_steps
    simp only [SourceHelpers.word_mask]
    by_cases storage : retainedReserve raw ≤ s.readU64 (vault + 72) - s.readU64 (ix + 1)
    · have positive : (0 : UInt64) < s.readU64 (vault + 72) - s.readU64 (ix + 1) := by
        have retained := retainedReserve_toNat raw
        have ordered := UInt64.le_iff_toNat_le.mp storage
        apply UInt64.lt_iff_toNat_lt.mpr
        change 0 < (s.readU64 (vault + 72) - s.readU64 (ix + 1)).toNat
        omega
      simp only [storage, decide_true, boolW, ↓reduceIte]
      source_steps
      simp only [SourceHelpers.word_mask, positive, decide_true, boolW, ↓reduceIte]
      source_steps
      refine .step (.letVal (SourceReserve.u64_add _ _ 44 80 recipient 72
        (by simp [MonoEnv.bind, recipientValue]) (by simp [MonoEnv.bind]; rfl))) ?_
      source_steps
      simp only [SourceHelpers.word_mask, ← svmState_readU64_eq_loadBytes]
      by_cases capacity : s.readU64 (recipient + 72) ≤ s.readU64 (recipient + 72) + s.readU64 (ix + 1)
      · simp only [capacity, decide_true, boolW, ↓reduceIte]
        source_steps
        simp only [Transfer.run_eq, Transfer.balance, Transfer.lamportPtr, ABI.accLamportsOffset,
          enough, storage, positive, capacity, ↓reduceIte, SolanaM.runEntry,
          SourceMemory.writeU64_state]
        exact .refl _
      · simp only [Transfer.run_eq, Transfer.balance, Transfer.lamportPtr, ABI.accLamportsOffset,
          enough, storage, positive, capacity, decide_false, boolW, ↓reduceIte, SolanaM.runEntry]
        source_steps
    · simp only [Transfer.run_eq, Transfer.balance, Transfer.lamportPtr, ABI.accLamportsOffset,
        enough, storage, decide_false, boolW, ↓reduceIte, SolanaM.runEntry]
      source_steps
  · simp only [Transfer.run_eq, Transfer.balance, Transfer.lamportPtr, ABI.accLamportsOffset,
      enough, decide_false, boolW, ↓reduceIte, SolanaM.runEntry]
    source_steps

end VaultV1.Proofs.SourceTransfer
