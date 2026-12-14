import VaultV1.Proofs.CompilerCpiDecoding
import LeanSVM.Verify.CalleeLink
open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerScratchObs LeanSVM.Compiler.LowerSyscallFraming
namespace VaultV1.Proofs.CompilerCpiMemory

/-- The actual zero-data predicate agrees on its exact recursive read footprint. -/
theorem all_zero_agree (S : UInt64 → Prop) (s t : SvmState) (p : UInt64) (n : Nat)
    (agree : MemAgreeOutside S s.mem t.mem) (visible : BytesVisible S p n) :
    memAllZero s.mem p n = memAllZero t.mem p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [memAllZero, agree p visible.1, ih (p + 1) visible.2]

/-- Identical writes preserve agreement even without output separation. -/
theorem word_write_agree (S : UInt64 → Prop) (m n : Memory) (p v : UInt64)
    (agree : MemAgreeOutside S m n) :
    MemAgreeOutside S (memWriteU64 m p v) (memWriteU64 n p v) := by
  intro a outside
  simp only [memWriteU64, memWriteU8]
  repeat' first | rfl | split | exact agree a outside

theorem zero_write_agree (S : UInt64 → Prop) (m n : Memory) (p : UInt64) (len : Nat)
    (agree : MemAgreeOutside S m n) :
    MemAgreeOutside S (memZeroBytes m p len) (memZeroBytes n p len) := by
  intro a outside
  unfold memZeroBytes
  split
  · rfl
  · exact agree a outside

/-- Actual snapshot-copy semantics only inspect the source bytes corresponding
to the copied offsets; no equality of proposed output memories is assumed. -/
theorem copy_write_agree (S : UInt64 → Prop) (m n : Memory) (dst src : UInt64) (len : Nat)
    (agree : MemAgreeOutside S m n)
    (visible : ∀ off : Nat, off < len → ¬ S (src + UInt64.ofNat off)) :
    MemAgreeOutside S (memCopyBytes m dst src len) (memCopyBytes n dst src len) := by
  intro a outside
  unfold memCopyBytes
  dsimp only
  split
  · next inside => exact agree _ (visible _ inside)
  · exact agree a outside

/-- Output separation protects every private byte from native Allocate's two
length writes and zeroing. The frame uses the actual primitive implementations. -/
theorem allocation_protected (F : UInt64 → Prop) (mem : Memory) (info : CpiAccountInfo)
    (space : UInt64)
    (infoBound : (info.infoPtr + 16).toNat + 8 ≤ 2 ^ 64)
    (slotBound : (info.lamportsPtr + 8).toNat + 8 ≤ 2 ^ 64)
    (dataBound : info.dataPtr.toNat + space.toNat ≤ 2 ^ 64)
    (infoSeparate : BufferSeparated (info.infoPtr + 16) 8 F)
    (slotSeparate : BufferSeparated (info.lamportsPtr + 8) 8 F)
    (dataSeparate : BufferSeparated info.dataPtr space.toNat F) :
    ∀ a, F a → memZeroBytes (memWriteU64 (memWriteU64 mem (info.infoPtr + 16) space)
      (info.lamportsPtr + 8) space) info.dataPtr space.toNat a = mem a := by
  intro a protectedByte
  have dataOutside : ¬ inSpanNat info.dataPtr space.toNat a := fun inside => dataSeparate a inside protectedByte
  have slotOutside : ¬ inSpan (info.lamportsPtr + 8) 8 a := fun inside => slotSeparate a inside protectedByte
  have infoOutside : ¬ inSpan (info.infoPtr + 16) 8 a := fun inside => infoSeparate a inside protectedByte
  rw [memZeroBytes_outside _ _ _ _ dataBound dataOutside,
    memWriteU64_outside _ _ _ _ slotBound slotOutside,
    memWriteU64_outside _ _ _ _ infoBound infoOutside]

theorem assignment_protected (F : UInt64 → Prop) (mem : Memory) (dst src : UInt64)
    (bound : dst.toNat + 32 ≤ 2 ^ 64) (separate : BufferSeparated dst 32 F) :
    ∀ a, F a → memCopyBytes mem dst src 32 a = mem a := by
  intro a protectedByte
  exact memCopyBytes_outside mem dst src a 32 bound (fun inside => separate a inside protectedByte)

end VaultV1.Proofs.CompilerCpiMemory
