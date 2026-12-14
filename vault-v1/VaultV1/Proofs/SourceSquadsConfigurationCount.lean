import VaultV1.Proofs.SourceSquadsConfigurationMemberLength
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceSquadsConfigurationCount
private theorem rawLoadNoDecl : findDecl ArtifactFrontier.source `LeanSVM.rawLoadU32 = none := by decide +kernel
private theorem rawLoadSize : loadOps.lookup `LeanSVM.rawLoadU32 = some .b4 := by decide +kernel
private theorem dword_mask (n : UInt32) : n.toUInt64 &&& 4294967295 = n.toUInt64 := by
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_and, UInt32.toNat_toUInt64]
  change n.toNat &&& (2 ^ 32 - 1) = n.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt n.toNat_lt]

theorem accepts (s : SvmState) (sp data : Ptr) (bump : UInt64) (env : MonoEnv) (kont : MonoKont)
    (h292 : env.vars 292 = some (.scalar data))
    (h301 : env.vars 301 = some (.scalar bump))
    (h19 : env.vars 19 = some (.scalar 1))
    (h295 : env.vars 295 = some .erased)
    (count : s.readU32 (data + (bump + 1)) = 3) :
    ∃ next, MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_769 env kont ⟨s.mem,s.toMeta,sp⟩)
      (.running ArtifactFrontier.code_762 next kont ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 307 = some (.scalar (data + (bump + 1))) ∧
      next.vars 310 = some .erased ∧
      (∀ v, v < 306 → next.vars v = env.vars v) := by
  refine ⟨?next, ?trace, ?h307, ?h310, ?frame⟩
  case trace =>
    refine .step (.letVal (by simp only [evalRhs,evalAtoms,evalAtom,h301,h19] <;> rfl)) ?_
    refine .step (.letVal (by
      simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h292] <;> rfl)) ?_
    refine .step (.letVal (x := okVal (.scalar (LeanSVM.Compiler.Proofs.loadBytes s.mem (data + (bump + 1)) .b4))) (mc' := ⟨s.mem,s.toMeta,sp⟩) (by simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h295,rawLoadNoDecl,evalPrim,evalMemPrim,rtArgs,rawLoadSize,SourceHelpers.word_mask] <;> rfl)) ?_
    refine .step (.casesTake (by rfl)) ?_
    repeat' first
      | exact .refl _
      | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
      | simp only [SourceHelpers.word_mask, ← svmState_readU32_eq_loadBytes,dword_mask,
          count,boolW,beq_iff_eq,↓reduceIte]
  case h307 => simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte]
  case h310 => simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte]
  case frame =>
    intro v small
    simp only [SourceReserve.lookup_bind]
    have neq (n : Nat) (bound : 306 ≤ n) : v ≠ n := by
      intro eq
      exact (Nat.not_lt_of_ge bound) (eq ▸ small)
    simp only [neq 306 (by decide),neq 307 (by decide),neq 308 (by decide),
      neq 309 (by decide),neq 310 (by decide),neq 311 (by decide),neq 312 (by decide),↓reduceIte]

theorem rejects (s : SvmState) (sp data : Ptr) (bump : UInt64) (env : MonoEnv)
    (h292 : env.vars 292 = some (.scalar data))
    (h301 : env.vars 301 = some (.scalar bump))
    (h19 : env.vars 19 = some (.scalar 1))
    (h295 : env.vars 295 = some .erased)
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (count : s.readU32 (data + (bump + 1)) ≠ 3) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_769 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  refine .step (.letVal (by simp only [evalRhs,evalAtoms,evalAtom,h301,h19] <;> rfl)) ?_
  refine .step (.letVal (by
    simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h292] <;> rfl)) ?_
  refine .step (.letVal (x := okVal (.scalar (LeanSVM.Compiler.Proofs.loadBytes s.mem (data + (bump + 1)) .b4))) (mc' := ⟨s.mem,s.toMeta,sp⟩) (by simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h295,rawLoadNoDecl,evalPrim,evalMemPrim,rtArgs,rawLoadSize,SourceHelpers.word_mask] <;> rfl)) ?_
  refine .step (.casesTake (by rfl)) ?_
  repeat' first
    | exact .refl _
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
  refine .step (.casesTake (by
    have neq : (s.readU32 (data + (bump + 1))).toUInt64 ≠ (3 : UInt32).toUInt64 := by
      intro eq
      exact count (UInt32.toUInt64_inj.mp eq)
    have neqb : ((s.readU32 (data + (bump + 1))).toUInt64 == (3 : UInt32).toUInt64) = false :=
      beq_eq_false_iff_ne.mpr neq
    simp only [casesTarget,SourceReserve.lookup_bind,
      ← svmState_readU32_eq_loadBytes,dword_mask,neqb,boolW] <;> rfl)) ?_
  refine .step (.letVal (by
    simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,h72] <;> rfl)) ?_
  repeat' first
    | exact .refl _
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
end VaultV1.Proofs.SourceSquadsConfigurationCount
