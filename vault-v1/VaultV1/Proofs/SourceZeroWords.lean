import VaultV1.Proofs.SourceMemory

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs

namespace VaultV1.Proofs.SourceZeroWords
open SourceHelpers SourceMemory

/-- The real loop's sequential memory effect, retaining modular pointer arithmetic. -/
def zeroMemory : Nat → (UInt64 → UInt8) → Ptr → UInt64 → (UInt64 → UInt8)
  | 0, mem, _, _ => mem
  | n + 1, mem, base, off => zeroMemory n (storeBytes mem (base + off) .b8 0) base (off + 8)

/-- The actual extracted recursive helper returns to any caller continuation.
No bound, disjointness, helper-halting or desired output premise is assumed. -/
theorem zeroWords_returns (n : Nat) (count : UInt64) (countNat : count.toNat = n)
    (base off : Ptr) (mc : MonoMach) (dst : MonoVar)
    (body : MonoCode) (caller : MonoEnv) (kont : MonoKont) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running (helperBody ``CPI.zeroWords)
        ((((MonoEnv.empty.bind 0 (.scalar base)).bind 1 (.scalar off)).bind 2 (.scalar count)).bind 3 .erased)
        (.call dst body caller :: kont) mc)
      (.running body (caller.bind dst (okVal (.ctor 0 []))) kont
        { mc with mem := zeroMemory n mc.mem base off }) := by
  induction n generalizing count off mc dst body caller kont with
  | zero =>
    have zero : count = 0 := UInt64.toNat_inj.mp countNat
    subst count
    refine .step (.letVal rfl) ?_
    refine .step (.letVal rfl) ?_
    refine .step (.casesTake rfl) ?_
    refine .step (.letVal rfl) ?_
    refine .step (.letVal rfl) ?_
    exact .step (.retFrame rfl) (.refl _)
  | succ n ih =>
    have nonzero : count ≠ 0 := by intro eq; subst count; cases countNat
    have subNat : (count - 1).toNat = n := by
      have one : (1 : UInt64).toNat = 1 := rfl
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [one]; omega)), one]
      omega
    refine .step (.letVal rfl) ?_
    refine .step (.letVal rfl) ?_
    change MonoStepStar _ _ (.running (.cases 5 _ _) _ _ _) _
    simp only [word_mask, beq_eq_false_iff_ne.mpr nonzero, boolW, Bool.false_eq_true, ↓reduceIte]
    refine .step (.casesTake rfl) ?_
    refine .step (.letVal rfl) ?_
    refine .step (.letVal rfl) ?_
    refine .step (.casesTake rfl) ?_
    refine .step (.letVal rfl) ?_
    refine .step (.letVal rfl) ?_
    refine .step (.letVal rfl) ?_
    refine .step (.letVal rfl) ?_
    refine .step (.letCall rfl) ?_
    simp only [word_mask]
    refine steps_trans (ih (count - 1) subNat (off + 8) _ 14 _ _ _) ?_
    exact .step (.retFrame rfl) (.refl _)

/-- The computed memory is exactly the source handler's result, including
pointer wraparound and any overlap between successive stores. -/
theorem zeroWords_source (n : Nat) (count : UInt64) (countNat : count.toNat = n)
    (base off : Ptr) (s : SvmState) :
    CPI.zeroWords base off count s = .ok () { s with mem := zeroMemory n s.mem base off } := by
  induction n generalizing count off s with
  | zero =>
    have zero : count = 0 := UInt64.toNat_inj.mp countNat
    subst count
    simp [CPI.zeroWords, zeroMemory, Pure.pure, SolanaM.pure]
  | succ n ih =>
    have nonzero : count ≠ 0 := by intro eq; subst count; cases countNat
    have subNat : (count - 1).toNat = n := by
      have one : (1 : UInt64).toNat = 1 := rfl
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [one]; omega)), one]
      omega
    rw [CPI.zeroWords.eq_def]
    simp only [beq_eq_false_iff_ne.mpr nonzero, Bool.false_eq_true, ↓reduceDIte,
      Bind.bind, SolanaM.bind, storeU64, rawStoreU64, writeU64_state, zeroMemory]
    exact ih (count - 1) subNat _ _

end VaultV1.Proofs.SourceZeroWords
