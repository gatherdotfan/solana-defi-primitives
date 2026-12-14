import VaultV1.Proofs.ArtifactFrontier

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs

namespace VaultV1.Proofs.SourceHelpers

noncomputable def helperBody (name : Lean.Name) : MonoCode :=
  match findDecl ArtifactFrontier.source name with
  | some decl => decl.body
  | none => .unreach

theorem word_mask (word : UInt64) : word &&& 18446744073709551615 = word := by
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_and]
  change word.toNat &&& (2 ^ 64 - 1) = word.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt word.toNat_lt]

/-- Actual extracted scalar helper, under an arbitrary caller continuation. -/
theorem retainedReserve_returns (raw : UInt64) (mc : MonoMach) (dst : MonoVar)
    (body : MonoCode) (caller : MonoEnv) (kont : MonoKont) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running (helperBody ``VaultV1.retainedReserve)
        (MonoEnv.empty.bind 0 (.scalar raw)) (.call dst body caller :: kont) mc)
      (.running body (caller.bind dst (.scalar (retainedReserve raw))) kont mc) := by
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  by_cases zero : raw = 0
  · subst raw
    refine .step (.casesTake rfl) ?_
    refine .step (.letVal rfl) ?_
    exact .step (.retFrame rfl) (.refl _)
  · change MonoStepStar _ _ (.running (.cases 2 _ _) _ _ _) _
    simp only [word_mask, beq_eq_false_iff_ne.mpr zero, boolW, Bool.false_eq_true, ↓reduceIte]
    refine .step (.casesTake rfl) ?_
    have value : retainedReserve raw = raw := by simp [retainedReserve, zero]
    rw [value]
    exact .step (.retFrame rfl) (.refl _)

theorem byte_mask (b : UInt8) : b.toUInt64 &&& 255 = b.toUInt64 := by
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_and, UInt8.toNat_toUInt64]
  change b.toNat &&& (2 ^ 8 - 1) = b.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt b.toNat_lt]

def nextCursorValue (mem : UInt64 → UInt8) (acc : Ptr) : Ptr :=
  if mem acc = 255 then acc + ((loadBytes mem (acc + 80) .b8 + 10343) &&& 0xfffffffffffffff8)
  else acc + 8

/-- The actual outlined cursor helper reads memory and returns to any caller. -/
theorem nextCursor_returns (acc : Ptr) (mc : MonoMach) (dst : MonoVar)
    (body : MonoCode) (caller : MonoEnv) (kont : MonoKont) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running (helperBody ``AccountView.nextCursor)
        ((MonoEnv.empty.bind 0 (.scalar acc)).bind 1 .erased) (.call dst body caller :: kont) mc)
      (.running body (caller.bind dst (okVal (.scalar (nextCursorValue mc.mem acc)))) kont mc) := by
  refine .step (.letVal rfl) ?_
  refine .step (.casesTake rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  change MonoStepStar _ _ (.running (.cases 6 _ _) _ _ _) _
  simp only [loadBytes, byte_mask]
  by_cases full : mc.mem acc = 255
  · simp only [full, beq_self_eq_true, boolW, ↓reduceIte]
    refine .step (.casesTake rfl) ?_
    refine .step (.letVal rfl) ?_
    refine .step (.letVal rfl) ?_
    refine .step (.letVal rfl) ?_
    refine .step (.casesTake rfl) ?_
    refine .step (.letVal rfl) ?_
    refine .step (.letVal rfl) ?_
    refine .step (.letVal rfl) ?_
    refine .step (.letVal rfl) ?_
    refine .step (.letVal rfl) ?_
    refine .step (.letVal rfl) ?_
    simp only [nextCursorValue, full, ↓reduceIte]
    refine .step (.retFrame rfl) ?_
    simp only [word_mask, okVal]
    exact .refl _
  · have word : (mc.mem acc).toUInt64 ≠ (255 : UInt8).toUInt64 := by
      intro eq
      have eqNat := congrArg UInt64.toNat eq
      simp only [UInt8.toNat_toUInt64] at eqNat
      exact full (UInt8.toNat_inj.mp eqNat)
    simp only [beq_eq_false_iff_ne.mpr word, boolW, Bool.false_eq_true, ↓reduceIte]
    refine .step (.casesTake rfl) ?_
    refine .step (.letVal rfl) ?_
    refine .step (.letVal rfl) ?_
    refine .step (.letVal rfl) ?_
    simp only [nextCursorValue, full, ↓reduceIte]
    refine .step (.retFrame rfl) ?_
    simp only [word_mask, okVal]
    exact .refl _

/-- The helper result is the real Lean handler's result, with unchanged state. -/
theorem nextCursor_source (acc : Ptr) (s : SvmState) :
    AccountView.nextCursor acc s = .ok (nextCursorValue s.mem acc) s := by
  by_cases full : s.mem acc = 255
  all_goals simp [AccountView.nextCursor, rawLoadU8, rawLoadU64, SolanaM.bind, SolanaM.pure,
    Bind.bind, Pure.pure, SvmState.readU8, nextCursorValue, ABI.nonDupMarker,
    ABI.accDataLenOffset, ABI.accStrideRoundAdd, ABI.align8Mask,
    svmState_readU64_eq_loadBytes, full]

theorem steps_trans {m ro a b c} (first : MonoStepStar m ro a b)
    (rest : MonoStepStar m ro b c) : MonoStepStar m ro a c := by
  induction first with
  | refl => exact rest
  | step step tail ih => exact .step step (ih rest)

def skipValue (mem : UInt64 → UInt8) : Nat → Ptr → Ptr
  | 0, cursor => cursor
  | n + 1, cursor => skipValue mem n (nextCursorValue mem cursor)

/-- Actual extracted recursive account traversal, without assuming valid serialization. -/
theorem skipAccounts_returns (n : Nat) (count : UInt64) (countNat : count.toNat = n)
    (cursor : Ptr) (mc : MonoMach) (dst : MonoVar)
    (body : MonoCode) (caller : MonoEnv) (kont : MonoKont) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running (helperBody ``Input.skipAccounts)
        (((MonoEnv.empty.bind 0 (.scalar cursor)).bind 1 (.scalar count)).bind 2 .erased)
        (.call dst body caller :: kont) mc)
      (.running body (caller.bind dst (okVal (.scalar (skipValue mc.mem n cursor)))) kont mc) := by
  induction n generalizing count cursor dst body caller kont with
  | zero =>
    have zero : count = 0 := UInt64.toNat_inj.mp countNat
    subst count
    refine .step (.letVal rfl) ?_
    refine .step (.letVal rfl) ?_
    refine .step (.casesTake rfl) ?_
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
    change MonoStepStar _ _ (.running (.cases 4 _ _) _ _ _) _
    simp only [word_mask, beq_eq_false_iff_ne.mpr nonzero, boolW, Bool.false_eq_true, ↓reduceIte]
    refine .step (.casesTake rfl) ?_
    refine .step (.letCall rfl) ?_
    refine steps_trans (nextCursor_returns cursor mc 5 _ _ _) ?_
    refine .step (.casesTake rfl) ?_
    refine .step (.letVal rfl) ?_
    refine .step (.letVal rfl) ?_
    refine .step (.letCall rfl) ?_
    simp only [word_mask]
    refine steps_trans (ih (count - 1) subNat _ 10 _ _ _) ?_
    exact .step (.retFrame rfl) (.refl _)

/-- The recursive traversal's computed result is the actual Lean source result. -/
theorem skipAccounts_source (n : Nat) (count : UInt64) (countNat : count.toNat = n)
    (cursor : Ptr) (s : SvmState) :
    Input.skipAccounts cursor count s = .ok (skipValue s.mem n cursor) s := by
  induction n generalizing count cursor with
  | zero =>
    have zero : count = 0 := UInt64.toNat_inj.mp countNat
    subst count
    simp [Input.skipAccounts, skipValue, Pure.pure, SolanaM.pure]
  | succ n ih =>
    have nonzero : count ≠ 0 := by intro eq; subst count; cases countNat
    have subNat : (count - 1).toNat = n := by
      have one : (1 : UInt64).toNat = 1 := rfl
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [one]; omega)), one]
      omega
    rw [Input.skipAccounts]
    simp only [nonzero, ↓reduceDIte, Bind.bind, SolanaM.bind, nextCursor_source, skipValue]
    exact ih (count - 1) subNat _

end VaultV1.Proofs.SourceHelpers
