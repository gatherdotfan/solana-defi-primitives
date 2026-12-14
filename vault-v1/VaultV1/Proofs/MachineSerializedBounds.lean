import VaultV1.Proofs.MachineCursorHelper

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineSerializedBounds

/-- Canonical slot addresses, including the end cursor, remain above the account
region without unsigned wrap. This statement also covers duplicate slots. -/
theorem cursor {s input specs ixLen} (layout : ValidSerializedInput s input specs ixLen)
    {i : Nat} (inside : i ≤ specs.length) :
    ACC_MEM_LO.toNat ≤ (accPtr input specs i).toNat ∧
      (accPtr input specs i).toNat + 40 + ixLen.toNat < 2 ^ 64 := by
  have exactPtr := layout.accPtr_toNat inside
  have offset := accOffsetNat_le_total inside
  have nowrap := layout.noWrap
  have above := layout.aboveAccLo
  omega

/-- The nonduplicate marker used by the actual IR branch authenticates a full
slot. A duplicate slot is never assigned the larger full-slot footprint. -/
theorem full_of_marker {s input specs ixLen} (layout : ValidSerializedInput s input specs ixLen)
    {i : Nat} (inside : i < specs.length)
    (marker : s.mem (accPtr input specs i) = 255) : (specs[i]'inside).isDup = false := by
  have slot := layout.slotsValid i inside
  cases dup : (specs[i]'inside).isDup with
  | false => rfl
  | true =>
    simp only [ValidAccSlot, dup, ↓reduceIte] at slot
    have read : s.readU8 (accPtr input specs i) = 255 := marker
    exact False.elim (slot.2 (slot.1.symm.trans read))

/-- Header and reserved data bytes in a full serialized slot are above the
account boundary. The bound is derived from the serialized stride. -/
theorem full_slot_bytes {s input specs ixLen} (layout : ValidSerializedInput s input specs ixLen)
    {i : Nat} (inside : i < specs.length) (full : (specs[i]'inside).isDup = false)
    {n : Nat} (byte : n < 10336 + (specs[i]'inside).dataLen.toNat) :
    ACC_MEM_LO.toNat ≤ (accPtr input specs i + UInt64.ofNat n).toNat := by
  have slot := layout.slotsValid i inside
  simp only [ValidAccSlot, full, Bool.false_eq_true, ↓reduceIte] at slot
  have strideBounds := accStride_bounds (specs[i]'inside).dataLen slot.2.2.2.2.2.2.2.2
  have stride : (specs[i]'inside).stride =
      ((specs[i]'inside).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    simp [SerializedAccSpec.stride, full]
  rw [← stride] at strideBounds
  have grow : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  rw [grow] at strideBounds
  have offset := accOffsetNat_add_stride_le_total inside
  have ptr := layout.accPtr_toNat (Nat.le_of_lt inside)
  have nowrap := layout.noWrap
  have above := layout.aboveAccLo
  have safe : (accPtr input specs i).toNat + n < 2 ^ 64 := by omega
  rw [u64_add_ofNat_toNat_noWrap safe]
  omega

/-- The actual nextCursor full-marker branch reads exactly the eight-byte
length field, all of which is in account memory. -/
theorem cursor_length_bytes {s input specs ixLen}
    (layout : ValidSerializedInput s input specs ixLen) {i : Nat} (inside : i < specs.length)
    (marker : s.mem (accPtr input specs i) = 255) (k : Nat) (byte : k < 8) :
    ACC_MEM_LO.toNat ≤ (accPtr input specs i + 80 + UInt64.ofNat k).toNat := by
  have result := full_slot_bytes layout inside (full_of_marker layout inside marker)
    (n := 80 + k) (by omega)
  simpa only [UInt64.ofNat_add, UInt64.reduceOfNat, UInt64.add_assoc] using result

/-- The instruction-length, instruction data, and program-id trailer share the
same original serialization bound, including the zero-length instruction case. -/
theorem trailer_bytes {s input specs ixLen} (layout : ValidSerializedInput s input specs ixLen)
    {n : Nat} (byte : n < 8 + ixLen.toNat + 32) :
    ACC_MEM_LO.toNat ≤ (afterAccsPtr input specs + UInt64.ofNat n).toNat := by
  have ptr := layout.accPtr_toNat (Nat.le_refl specs.length)
  have nowrap := layout.noWrap
  have above := layout.aboveAccLo
  change (afterAccsPtr input specs).toNat = _ at ptr
  have safe : (afterAccsPtr input specs).toNat + n < 2 ^ 64 := by
    dsimp only [totalAccsBytes] at nowrap
    omega
  rw [u64_add_ofNat_toNat_noWrap safe]
  omega

end VaultV1.Proofs.MachineSerializedBounds
