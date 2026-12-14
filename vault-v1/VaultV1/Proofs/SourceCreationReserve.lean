import VaultV1.Proofs.SourceCreationAccountStep
import VaultV1.Proofs.SourceReserve
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs SourceReserve
namespace VaultV1.Proofs.SourceCreationReserve

/-- Actual creation Rent extraction constructs its lexical continuation from
native syscall execution and supported-policy arithmetic. -/
theorem returns (s : SvmState) (p sp : UInt64) (env : MonoEnv) (kont : MonoKont)
    (pointer : env.vars 6 = some (.scalar p)) (eight : env.vars 11 = some (.scalar 8))
    (zero : env.vars 273 = some (.scalar 0))
    (nonzero : p ≠ 0) (low : p.toNat < ACC_MEM_LO.toNat) (aligned : p.toNat % 8 = 0)
    (supported : SupportedRent s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits) :
    ∃ reserve t next, reserveFromSysvar p s = .ok reserve t ∧
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_959 env kont ⟨s.mem,s.toMeta,sp⟩)
        (.running ArtifactFrontier.code_910 next kont ⟨t.mem,t.toMeta,sp⟩) ∧
      next.vars 338 = some (.scalar reserve) ∧
      next.vars 336 = some .erased ∧
      next.vars 331 = some (.scalar s.rent.lamportsPerByteYear) ∧
      next.vars 335 = some (.scalar s.rent.exemptionThresholdBits) ∧
      next.vars 333 = some (.scalar (p + 8)) ∧
      (∀ v, v < 326 → next.vars v = env.vars v) ∧ next.jps = env.jps := by
  obtain ⟨t, get, _, rate, threshold, _, _, _⟩ :=
    (sysGetRent_spec p s).2 nonzero low aligned
  obtain ⟨reserve, u, run, value⟩ := reserveFromSysvar_succeeds p s nonzero low aligned supported
  have tEq : t = u := by
    have direct : sysGetRent p s = .ok 0 (s.writeBytes p s.rent.toBytes) := by
      simp [sysGetRent, nonzero, Nat.not_le.mpr low, aligned]
    rw [direct] at get
    cases get
    exact (reserveFromSysvar_state nonzero low aligned run).symm
  subst t
  rcases supported with ⟨thresholdEq,bound⟩ | ⟨thresholdEq,bound⟩
  · have fit : 272 * s.rent.lamportsPerByteYear.toNat < 2 ^ 64 := by
      have := UInt64.le_iff_toNat_le.mp bound
      change s.rent.lamportsPerByteYear.toNat ≤ 1759197129867 at this
      omega
    have quotient : (272 * s.rent.lamportsPerByteYear) / 272 = s.rent.lamportsPerByteYear := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_div, UInt64.toNat_mul]
      change (272 * s.rent.lamportsPerByteYear.toNat % 2 ^ 64) / 272 = _
      rw [Nat.mod_eq_of_lt fit]
      omega
    have reserveEq : reserve = 272 * s.rent.lamportsPerByteYear := by
      apply UInt64.toNat_inj.mp
      rw [value, UInt64.toNat_mul]
      change minimumReserve s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits =
        272 * s.rent.lamportsPerByteYear.toNat % 2 ^ 64
      simp only [minimumReserve, thresholdEq]
      rw [Nat.mod_eq_of_lt fit]
      rfl
    refine ⟨reserve,u,?nextOne,?restOne⟩
    case restOne =>
      refine ⟨run,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · refine .step (.letVal (SourceRent.syscall_ok _ _ env 6 p s u sp 0 pointer get)) ?_
        source_steps
        refine .step (.letVal (by
          simp only [evalRhs,evalAtoms,evalAtom,lookup_bind,↓reduceIte,zero]
          rfl)) ?_
        source_steps
        refine .step (.letVal (load64_rhs _ _ 6 328 p (by simp [MonoEnv.bind, pointer]) (by rfl))) ?_
        source_steps
        refine .step (.letVal (u64_add _ _ 6 11 p 8
          (by simp [MonoEnv.bind, pointer]) (by simp [MonoEnv.bind, eight]))) ?_
        source_steps
        simp only [SourceHelpers.word_mask, ← svmState_readU64_eq_loadBytes, rate, threshold]
        source_steps
        simp only [thresholdEq]
        source_steps
        simp only [SourceHelpers.word_mask, bound, decide_true, boolW, ↓reduceIte]
        source_steps
        simp only [SourceHelpers.word_mask, quotient, beq_self_eq_true, boolW, ↓reduceIte, ]
        source_steps
      · simp only [lookup_bind,↓reduceIte,reserveEq] <;> rfl
      · simp only [lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
      · simp only [lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
      · simp only [lookup_bind,Nat.reduceEqDiff,↓reduceIte,thresholdEq] <;> rfl
      · simp only [lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
      · intro v small
        simp only [lookup_bind]
        have neq (n : Nat) (bound : 326 ≤ n) : v ≠ n := by
          intro eq
          exact (Nat.not_lt_of_ge bound) (eq ▸ small)
        simp only [neq 326 (by decide), neq 327 (by decide), neq 328 (by decide), neq 329 (by decide), neq 330 (by decide), neq 331 (by decide), neq 332 (by decide), neq 333 (by decide), neq 334 (by decide), neq 335 (by decide), neq 336 (by decide), neq 338 (by decide), ↓reduceIte]
      · rfl
  · have fit : 544 * s.rent.lamportsPerByteYear.toNat < 2 ^ 64 := by
      have := UInt64.le_iff_toNat_le.mp bound
      change s.rent.lamportsPerByteYear.toNat ≤ 879598564933 at this
      omega
    have quotient : (544 * s.rent.lamportsPerByteYear) / 544 = s.rent.lamportsPerByteYear := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_div, UInt64.toNat_mul]
      change (544 * s.rent.lamportsPerByteYear.toNat % 2 ^ 64) / 544 = _
      rw [Nat.mod_eq_of_lt fit]
      omega
    have reserveEq : reserve = 544 * s.rent.lamportsPerByteYear := by
      apply UInt64.toNat_inj.mp
      rw [value, UInt64.toNat_mul]
      change minimumReserve s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits =
        544 * s.rent.lamportsPerByteYear.toNat % 2 ^ 64
      simp only [minimumReserve, thresholdEq]
      rw [Nat.mod_eq_of_lt fit]
      rfl
    refine ⟨reserve,u,?nextTwo,?restTwo⟩
    case restTwo =>
      refine ⟨run,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · refine .step (.letVal (SourceRent.syscall_ok _ _ env 6 p s u sp 0 pointer get)) ?_
        source_steps
        refine .step (.letVal (by
          simp only [evalRhs,evalAtoms,evalAtom,lookup_bind,↓reduceIte,zero]
          rfl)) ?_
        source_steps
        refine .step (.letVal (load64_rhs _ _ 6 328 p (by simp [MonoEnv.bind, pointer]) (by rfl))) ?_
        source_steps
        refine .step (.letVal (u64_add _ _ 6 11 p 8
          (by simp [MonoEnv.bind, pointer]) (by simp [MonoEnv.bind, eight]))) ?_
        source_steps
        simp only [SourceHelpers.word_mask, ← svmState_readU64_eq_loadBytes, rate, threshold]
        source_steps
        simp only [thresholdEq]
        source_steps
        simp only [SourceHelpers.word_mask, bound, decide_true, boolW, ↓reduceIte]
        source_steps
        simp only [SourceHelpers.word_mask, quotient, beq_self_eq_true, boolW, ↓reduceIte, ]
        source_steps
      · simp only [lookup_bind,↓reduceIte,reserveEq] <;> rfl
      · simp only [lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
      · simp only [lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
      · simp only [lookup_bind,Nat.reduceEqDiff,↓reduceIte,thresholdEq] <;> rfl
      · simp only [lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
      · intro v small
        simp only [lookup_bind]
        have neq (n : Nat) (bound : 326 ≤ n) : v ≠ n := by
          intro eq
          exact (Nat.not_lt_of_ge bound) (eq ▸ small)
        simp only [neq 326 (by decide), neq 327 (by decide), neq 328 (by decide), neq 329 (by decide), neq 330 (by decide), neq 331 (by decide), neq 332 (by decide), neq 333 (by decide), neq 334 (by decide), neq 335 (by decide), neq 336 (by decide), neq 338 (by decide), ↓reduceIte]
      · rfl

end VaultV1.Proofs.SourceCreationReserve
