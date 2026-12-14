import VaultV1.Proofs.SourceRent
open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs LeanSVM.Verify
open VaultV1 VaultV1.Proofs

namespace VaultV1.Proofs.SourceReserve

theorem lookup_bind (env : MonoEnv) (v w : MonoVar) (value : MonoVal) :
    (env.bind v value).vars w = if w = v then some value else env.vars w := rfl

theorem lookup_jp (env : MonoEnv) (j w : MonoVar) (params : List MonoVar) (code : MonoCode) :
    (env.bindJp j params code).vars w = env.vars w := rfl

theorem findJp_bind (env : MonoEnv) (v j : MonoVar) (value : MonoVal) :
    (env.bind v value).findJp j = env.findJp j := rfl

theorem load64_rhs (env : MonoEnv) (mc : MonoMach) (v st : MonoVar) (p : UInt64)
    (pointer : env.vars v = some (.scalar p)) (erased : env.vars st = some .erased) :
    evalRhs ArtifactFrontier.source ArtifactFrontier.rodata env mc
      (.app ``rawLoadU64 [.var v, .var st]) =
      .val (okVal (.scalar (loadBytes mc.mem p .b8))) mc := by
  simp only [evalRhs, evalAtoms, evalAtom, pointer, erased]
  rfl

theorem u64_add (env : MonoEnv) (mc : MonoMach) (v w : MonoVar) (a b : UInt64)
    (ha : env.vars v = some (.scalar a)) (hb : env.vars w = some (.scalar b)) :
    evalRhs ArtifactFrontier.source ArtifactFrontier.rodata env mc
      (.app ``UInt64.add [.var v, .var w]) =
      .val (.scalar ((a + b) &&& 18446744073709551615)) mc := by
  simp only [evalRhs, evalAtoms, evalAtom, ha, hb]
  rfl

macro "source_steps" : tactic => `(tactic|
  repeat' first
    | exact .refl _
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_)

/-- The actual extracted withdrawal Rent block reaches its lexical continuation
with the raw current reserve. Buffer geometry and supported policy construct the
real syscall and arithmetic execution; the continuation receives no assumed
halting or output result. The retained-one-lamport adapter runs in that continuation. -/
theorem returns (s : SvmState) (p sp : UInt64) (env caller : MonoEnv) (body : MonoCode)
    (kont : MonoKont)
    (pointer : env.vars 6 = some (.scalar p)) (eight : env.vars 11 = some (.scalar 8))
    (join : env.findJp 73 = some ⟨[74,75], body, caller.vars, caller.jps⟩)
    (nonzero : p ≠ 0) (low : p.toNat < ACC_MEM_LO.toNat) (aligned : p.toNat % 8 = 0)
    (supported : SupportedRent s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits) :
    ∃ reserve t,
      reserveFromSysvar p s = .ok reserve t ∧
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_130 env kont ⟨s.mem,s.toMeta,sp⟩)
        (.running body ((caller.bind 74 (.scalar reserve)).bind 75 .erased) kont
          ⟨t.mem,t.toMeta,sp⟩) := by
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
  refine ⟨reserve, u, run, ?_⟩
  refine .step (.letVal (SourceRent.syscall_ok _ _ env 6 p s u sp 0 pointer get)) ?_
  source_steps
  refine .step (.letVal (load64_rhs _ _ 6 162 p (by simp [MonoEnv.bind, pointer]) (by rfl))) ?_
  source_steps
  refine .step (.letVal (u64_add _ _ 6 11 p 8
    (by simp [MonoEnv.bind, pointer]) (by simp [MonoEnv.bind, eight]))) ?_
  source_steps
  simp only [SourceHelpers.word_mask, ← svmState_readU64_eq_loadBytes, rate, threshold]
  source_steps

  rcases supported with ⟨thresholdEq, bound⟩ | ⟨thresholdEq, bound⟩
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
    simp only [thresholdEq]
    source_steps
    simp only [SourceHelpers.word_mask, bound, decide_true, boolW, ↓reduceIte]
    source_steps
    simp only [SourceHelpers.word_mask, quotient, beq_self_eq_true, boolW, ↓reduceIte, reserveEq]
    source_steps
    refine .step (.jmp ?_) (.refl _)
    simp only [jmpTarget, findJp_bind, join]
    rfl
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
    simp only [thresholdEq]
    source_steps
    simp only [SourceHelpers.word_mask, bound, decide_true, boolW, ↓reduceIte]
    source_steps
    simp only [SourceHelpers.word_mask, quotient, beq_self_eq_true, boolW, ↓reduceIte, reserveEq]
    source_steps
    refine .step (.jmp ?_) (.refl _)
    simp only [jmpTarget, findJp_bind, join]
    rfl

/-- Composition interface keeps the actual lexical environment while allowing
its caller to prove the remaining continuation independently. -/
theorem compose (s : SvmState) (p sp : UInt64) (env caller : MonoEnv) (body : MonoCode)
    (kont : MonoKont) (out : MonoState)
    (pointer : env.vars 6 = some (.scalar p)) (eight : env.vars 11 = some (.scalar 8))
    (join : env.findJp 73 = some ⟨[74,75], body, caller.vars, caller.jps⟩)
    (nonzero : p ≠ 0) (low : p.toNat < ACC_MEM_LO.toNat) (aligned : p.toNat % 8 = 0)
    (supported : SupportedRent s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits)
    (next : ∀ reserve t, reserveFromSysvar p s = .ok reserve t →
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running body ((caller.bind 74 (.scalar reserve)).bind 75 .erased) kont
          ⟨t.mem,t.toMeta,sp⟩) out) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_130 env kont ⟨s.mem,s.toMeta,sp⟩) out := by
  obtain ⟨reserve, t, run, trace⟩ := returns s p sp env caller body kont pointer eight join
    nonzero low aligned supported
  exact SourceHelpers.steps_trans trace (next reserve t run)

end VaultV1.Proofs.SourceReserve
