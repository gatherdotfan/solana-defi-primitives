import VaultV1.Proofs.MachineFrameGeometry
import VaultV1.Proofs.CompilerCpiDecoding
import VaultV1.Proofs.CompilerCpiPrivileges
open LeanSVM LeanSVM.Compiler
open LeanSVM.Compiler.LowerSyscallFraming
open VaultV1.Proofs.CompilerCpiDecoding VaultV1.Proofs.CompilerCpiPrivileges
namespace VaultV1.Proofs.MachineCpiVisibility
open MachineFrameGeometry

private theorem plus_offset (p : UInt64) (a b : Nat) :
    p + UInt64.ofNat a + UInt64.ofNat b = p + UInt64.ofNat (a + b) := by
  rw [UInt64.add_assoc, UInt64.ofNat_add]

/-- The runtime's recursive byte footprint follows modular pointer arithmetic. -/
theorem bytes_of_offsets (S : UInt64 → Prop) (p : UInt64) (n : Nat)
    (visible : ∀ off : Nat, off < n → ¬ S (p + UInt64.ofNat off)) : BytesVisible S p n := by
  induction n generalizing p with
  | zero => trivial
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · simpa only [UInt64.reduceOfNat, UInt64.add_zero] using visible 0 (by omega)
    · apply ih (p + 1)
      intro off inside
      have address : p + 1 + UInt64.ofNat off = p + UInt64.ofNat (off + 1) := by
        simpa only [UInt64.reduceOfNat, Nat.add_comm] using plus_offset p 1 off
      rw [address]
      exact visible (off + 1) (by omega)

/-- Every address of the two runtime u32 halves lies within the same eight bytes. -/
theorem word_of_offsets (S : UInt64 → Prop) (p : UInt64)
    (visible : ∀ off : Nat, off < 8 → ¬ S (p + UInt64.ofNat off)) : WordVisible S p := by
  intro q present
  simp only [UInt64.add_assoc, UInt64.reduceAdd, List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa only [UInt64.reduceOfNat, UInt64.add_zero] using visible 0 (by decide)
  · exact visible 1 (by decide)
  · exact visible 2 (by decide)
  · exact visible 3 (by decide)
  · exact visible 4 (by decide)
  · exact visible 5 (by decide)
  · exact visible 6 (by decide)
  · exact visible 7 (by decide)

theorem subword (S : UInt64 → Prop) (p : UInt64) (n offset : Nat)
    (visible : ∀ off : Nat, off < n → ¬ S (p + UInt64.ofNat off)) (fits : offset + 8 ≤ n) :
    WordVisible S (p + UInt64.ofNat offset) := by
  apply word_of_offsets
  intro off inside
  rw [plus_offset]
  exact visible (offset + off) (by omega)

theorem key_of_offsets (S : UInt64 → Prop) (p : UInt64)
    (visible : ∀ off : Nat, off < 32 → ¬ S (p + UInt64.ofNat off)) : KeyVisible S p := by
  refine ⟨?_, subword S p 32 8 visible (by decide), subword S p 32 16 visible (by decide),
    subword S p 32 24 visible (by decide)⟩
  simpa only [UInt64.reduceOfNat, UInt64.add_zero] using subword S p 32 0 visible (by decide)

theorem instruction_of_offsets (S : UInt64 → Prop) (p : UInt64)
    (visible : ∀ off : Nat, off < 40 → ¬ S (p + UInt64.ofNat off)) : InstructionVisible S p := by
  refine ⟨?_, subword S p 40 8 visible (by decide), subword S p 40 16 visible (by decide),
    subword S p 40 24 visible (by decide), subword S p 40 32 visible (by decide)⟩
  simpa only [UInt64.reduceOfNat, UInt64.add_zero] using subword S p 40 0 visible (by decide)

theorem info_of_offsets (S : UInt64 → Prop) (p : UInt64)
    (visible : ∀ off : Nat, off < 56 → ¬ S (p + UInt64.ofNat off)) : InfoVisible S p := by
  refine ⟨?_, subword S p 56 8 visible (by decide), subword S p 56 16 visible (by decide),
    subword S p 56 24 visible (by decide), subword S p 56 32 visible (by decide),
    visible 48 (by decide), visible 49 (by decide)⟩
  simpa only [UInt64.reduceOfNat, UInt64.add_zero] using subword S p 56 0 visible (by decide)

/-- Interval separation supplies all actual modular reads when its endpoint
does not wrap. -/
theorem offsets_of_buffer (S : UInt64 → Prop) (p : UInt64) (n : Nat)
    (bound : p.toNat + n ≤ 2 ^ 64) (separate : BufferSeparated p n S) :
    ∀ off : Nat, off < n → ¬ S (p + UInt64.ofNat off) := by
  intro off inside
  apply separate
  change p.toNat ≤ (p + UInt64.ofNat off).toNat ∧ (p + UInt64.ofNat off).toNat < p.toNat + n
  rw [LeanSVM.Verify.u64_add_ofNat_toNat_noWrap (by omega)]
  omega

/-- All bytes in an actual source-workspace sub-buffer are visible to syscalls. -/
theorem workspace_offsets (sp : UInt64) (room : 568 ≤ sp.toNat) (offset n : Nat)
    (fits : offset + n ≤ 448) :
    ∀ off : Nat, off < n → ¬ privateRegion sp (sp - 448 + UInt64.ofNat offset + UInt64.ofNat off) := by
  have geometry := workspace_buffer sp room offset n fits
  exact offsets_of_buffer _ _ n (by have bound := sp.toNat_lt; omega) geometry.2

/-- Authenticated account buffers are above the entire actual spill interval. -/
theorem account_offsets (sp p : UInt64) (n : Nat) (room : 568 ≤ sp.toNat)
    (stackLow : sp.toNat ≤ ACC_MEM_LO.toNat) (account : ACC_MEM_LO.toNat ≤ p.toNat)
    (bound : p.toNat + n ≤ 2 ^ 64) :
    ∀ off : Nat, off < n → ¬ privateRegion sp (p + UInt64.ofNat off) := by
  intro off inside
  apply account_visible sp _ room stackLow
  rw [LeanSVM.Verify.u64_add_ofNat_toNat_noWrap (by omega)]
  omega

end VaultV1.Proofs.MachineCpiVisibility
