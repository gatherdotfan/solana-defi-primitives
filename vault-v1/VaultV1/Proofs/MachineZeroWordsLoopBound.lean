import VaultV1.Proofs.MachineZeroWordsConstants

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
namespace VaultV1.Proofs.MachineZeroWordsLoopBound

/-- The 18-iteration zeroing loop's arithmetic state. This predicate does not
assume an arbitrary memory-safety property about the helper. -/
def State (offset count : UInt64) : Prop :=
  ∃ i : Nat, i ≤ 18 ∧ offset = UInt64.ofNat (8 * i) ∧
    count = UInt64.ofNat (18 - i)

theorem initial : State 0 18 := by
  refine ⟨0, by omega, ?_, ?_⟩ <;> decide

/-- A nonzero loop count identifies exactly one of the 18 legal store words. -/
theorem active {offset count : UInt64} (state : State offset count)
    (nonzero : count ≠ 0) :
    ∃ i : Nat, i < 18 ∧ offset = UInt64.ofNat (8 * i) := by
  obtain ⟨i,le,off,remain⟩ := state
  have lt : i < 18 := by
    by_cases eq : i = 18
    · subst i
      exact False.elim (nonzero (by simpa using remain))
    · omega
  exact ⟨i,lt,off⟩

/-- One store advances the offset by eight bytes and decreases the finite
count. It cannot wrap or leave the 18-word sequence. -/
theorem next {offset count : UInt64} (state : State offset count)
    (nonzero : count ≠ 0) : State (offset + 8) (count - 1) := by
  obtain ⟨i,le,off,remain⟩ := state
  have lt : i < 18 := by
    by_cases eq : i = 18
    · subst i
      exact False.elim (nonzero (by simpa using remain))
    · omega
  refine ⟨i+1, by omega, ?_, ?_⟩
  · rw [off]
    have eq : 8 * (i + 1) = 8 * i + 8 := by omega
    rw [eq, UInt64.ofNat_add]
    rfl
  · rw [remain]
    have baseNat : (UInt64.ofNat (18 - i)).toNat = 18 - i := by
      rw [UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by omega)
    have targetNat : (UInt64.ofNat (18 - (i + 1))).toNat = 18 - (i + 1) := by
      rw [UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by omega)
    have oneNat : (1 : UInt64).toNat = 1 := rfl
    have oneLe : (1 : UInt64) ≤ UInt64.ofNat (18 - i) :=
      UInt64.le_iff_toNat_le.mpr (by rw [baseNat, oneNat]; omega)
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le _ _ oneLe, baseNat, targetNat, oneNat]
    omega

/-- Every active iteration's actual intended word is spill-separated for an
authentic serialized account layout. -/
theorem active_word {x : LowerObservation.Input} {specs ixLen}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    {offset count : UInt64} (state : State offset count) (nonzero : count ≠ 0) :
    MachineHelperBounds.Region x.initStackSp
      (accPtr x.ptr specs 0 + UInt64.ofNat 88 + offset) 8 := by
  obtain ⟨i,inside,off⟩ := active state nonzero
  rw [off]
  have eq : accPtr x.ptr specs 0 + UInt64.ofNat 88 + UInt64.ofNat (8 * i) =
      accPtr x.ptr specs 0 + UInt64.ofNat (88 + 8 * i) := by
    rw [UInt64.add_assoc, UInt64.ofNat_add]
  rw [eq]
  exact MachineZeroWordsShape.first_account_word layout headroom inside

end VaultV1.Proofs.MachineZeroWordsLoopBound
