import VaultV1.Proofs.CompilerCpiPrivileges
import VaultV1.Proofs.CompilerCpiMemory
import LeanSVM.Verify.InputCpiSpecs
open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerScratchObs LeanSVM.Compiler.LowerSyscallFraming
open VaultV1.Proofs.CompilerCpiPrivileges VaultV1.Proofs.CompilerCpiMemory
namespace VaultV1.Proofs.CompilerSystemCpi

/-! Native System Allocate/Assign relational semantics. Input opcode, target,
serialized structure and read-footprint premises describe actual native calls;
neither successful execution nor desired proposed memories are assumed. -/

theorem opcode_agree (S : UInt64 → Prop) (s t : SvmState) (p : UInt64)
    (agree : MemAgreeOutside S s.mem t.mem) (visible : WordVisible S p) :
    memReadU32 s.mem p = memReadU32 t.mem p := by
  have a := agree p (visible p (by simp))
  have b := agree (p + 1) (visible (p + 1) (by simp))
  have c := agree (p + 2) (visible (p + 2) (by simp))
  have d := agree (p + 3) (visible (p + 3) (by simp))
  simp only [memReadU32, a, b, c, d]

theorem allocate_eq (mem : Memory) (inv : CpiInvocation) (acc : CpiAccountInfo)
    (rest : List CpiAccountInfo) (system : isSystemProgInv mem inv)
    (length : inv.dataLen ≥ 12) (opcode : memReadU32 mem inv.dataPtr = 8)
    (infos : inv.infos = acc :: rest) :
    defaultCpiHandler mem inv =
      let space := memReadU64 mem (inv.dataPtr + 4)
      let allocated := inv.txDataAllocated + space
      if !cpiCalleeIsSigner mem inv 0 acc || !cpiCalleeIsWritable mem inv 0 acc ||
          acc.dataLen != 0 || !memIsZero32 mem acc.ownerPtr || space > MAX_PERMITTED_DATA_INCREASE ||
          allocated < inv.txDataAllocated || allocated > MAX_TX_DATA_ALLOC then (1, mem)
      else (0, memZeroBytes (memWriteU64 (memWriteU64 mem (acc.infoPtr + 16) space)
        (acc.lamportsPtr + 8) space) acc.dataPtr space.toNat) := by
  have system' : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
    memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = true := system
  have len4 : ¬ inv.dataLen < 4 := by
    have bound := UInt64.le_iff_toNat_le.mp length
    intro lower
    have lower := UInt64.lt_iff_toNat_lt.mp lower
    change 12 ≤ inv.dataLen.toNat at bound
    change inv.dataLen.toNat < 4 at lower
    omega
  have len12 : ¬ inv.dataLen < 12 := UInt64.not_lt.mpr length
  unfold defaultCpiHandler
  simp only [system', len4, len12, opcode, infos, Bool.false_eq_true, ite_false, ite_true,
    show ((8 : UInt32) == 2) = false by decide, show ((8 : UInt32) == 8) = true by decide]

theorem assign_eq (mem : Memory) (inv : CpiInvocation) (acc : CpiAccountInfo)
    (rest : List CpiAccountInfo) (system : isSystemProgInv mem inv)
    (length : inv.dataLen ≥ 36) (opcode : memReadU32 mem inv.dataPtr = 1)
    (infos : inv.infos = acc :: rest) :
    defaultCpiHandler mem inv =
      if memEq32 mem acc.ownerPtr (inv.dataPtr + 4) then (0, mem)
      else if !cpiCalleeIsSigner mem inv 0 acc || !cpiCalleeIsWritable mem inv 0 acc ||
        !memIsZero32 mem acc.ownerPtr || !memAllZero mem acc.dataPtr acc.dataLen.toNat then (1, mem)
      else (0, memCopyBytes mem acc.ownerPtr (inv.dataPtr + 4) 32) := by
  have system' : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
    memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = true := system
  have len4 : ¬ inv.dataLen < 4 := by
    have bound := UInt64.le_iff_toNat_le.mp length
    intro lower
    have lower := UInt64.lt_iff_toNat_lt.mp lower
    change 36 ≤ inv.dataLen.toNat at bound
    change inv.dataLen.toNat < 4 at lower
    omega
  have len36 : ¬ inv.dataLen < 36 := UInt64.not_lt.mpr length
  unfold defaultCpiHandler
  simp only [system', len4, len36, opcode, infos, Bool.false_eq_true, ite_false, ite_true,
    show ((1 : UInt32) == 2) = false by decide, show ((1 : UInt32) == 8) = false by decide,
    show ((1 : UInt32) == 1) = true by decide]

/-- Actual Allocate rejects or succeeds identically for arbitrary differing
private bytes, and its proposed outputs agree everywhere else. -/
theorem allocation_agree (S : UInt64 → Prop) (s t : SvmState) (inv : CpiInvocation)
    (acc : CpiAccountInfo) (rest : List CpiAccountInfo)
    (agree : MemAgreeOutside S s.mem t.mem) (visible : Visible S s inv)
    (programVisible : KeyVisible S inv.progKeyPtr) (ownerVisible : KeyVisible S acc.ownerPtr)
    (opcodeVisible : WordVisible S inv.dataPtr) (spaceVisible : WordVisible S (inv.dataPtr + 4))
    (system : isSystemProgInv s.mem inv) (length : inv.dataLen ≥ 12)
    (opcode : memReadU32 s.mem inv.dataPtr = 8) (infos : inv.infos = acc :: rest) :
    (defaultCpiHandler s.mem inv).1 = (defaultCpiHandler t.mem inv).1 ∧
      MemAgreeOutside S (defaultCpiHandler s.mem inv).2 (defaultCpiHandler t.mem inv).2 := by
  have member : acc ∈ inv.infos := by rw [infos]; exact List.mem_cons_self
  have sys := zero_key_agree S s t inv.progKeyPtr agree programVisible
  have sysT : isSystemProgInv t.mem inv := by
    change memIsZero32 t.mem inv.progKeyPtr = true
    rw [← sys]
    exact system
  have op := opcode_agree S s t inv.dataPtr agree opcodeVisible
  have sign := callee_signer_agree S s t inv 0 acc member agree visible
  have write := callee_writable_agree S s t inv 0 acc member agree visible
  have owner := zero_key_agree S s t acc.ownerPtr agree ownerVisible
  have space := readWord_agree S s t (inv.dataPtr + 4) agree spaceVisible
  change memReadU64 s.mem (inv.dataPtr + 4) = memReadU64 t.mem (inv.dataPtr + 4) at space
  rw [allocate_eq s.mem inv acc rest system length opcode infos,
    allocate_eq t.mem inv acc rest sysT length (op ▸ opcode) infos]
  rw [← sign, ← write, ← owner, ← space]
  dsimp only
  split
  · exact ⟨rfl, agree⟩
  · exact ⟨rfl, zero_write_agree S _ _ _ _
      (word_write_agree S _ _ _ _ (word_write_agree S _ _ _ _ agree))⟩

/-- Actual Assign includes the same-owner no-op and every rejection path. -/
theorem assignment_agree (S : UInt64 → Prop) (s t : SvmState) (inv : CpiInvocation)
    (acc : CpiAccountInfo) (rest : List CpiAccountInfo)
    (agree : MemAgreeOutside S s.mem t.mem) (visible : Visible S s inv)
    (programVisible : KeyVisible S inv.progKeyPtr) (ownerVisible : KeyVisible S acc.ownerPtr)
    (opcodeVisible : WordVisible S inv.dataPtr) (newOwnerVisible : KeyVisible S (inv.dataPtr + 4))
    (dataVisible : BytesVisible S acc.dataPtr acc.dataLen.toNat)
    (copyVisible : ∀ off : Nat, off < 32 → ¬ S (inv.dataPtr + 4 + UInt64.ofNat off))
    (system : isSystemProgInv s.mem inv) (length : inv.dataLen ≥ 36)
    (opcode : memReadU32 s.mem inv.dataPtr = 1) (infos : inv.infos = acc :: rest) :
    (defaultCpiHandler s.mem inv).1 = (defaultCpiHandler t.mem inv).1 ∧
      MemAgreeOutside S (defaultCpiHandler s.mem inv).2 (defaultCpiHandler t.mem inv).2 := by
  have member : acc ∈ inv.infos := by rw [infos]; exact List.mem_cons_self
  have sys := zero_key_agree S s t inv.progKeyPtr agree programVisible
  have sysT : isSystemProgInv t.mem inv := by
    change memIsZero32 t.mem inv.progKeyPtr = true
    rw [← sys]
    exact system
  have op := opcode_agree S s t inv.dataPtr agree opcodeVisible
  have sign := callee_signer_agree S s t inv 0 acc member agree visible
  have write := callee_writable_agree S s t inv 0 acc member agree visible
  have owner := zero_key_agree S s t acc.ownerPtr agree ownerVisible
  have same := keys_equal_agree S s t acc.ownerPtr (inv.dataPtr + 4) agree ownerVisible newOwnerVisible
  have zero := all_zero_agree S s t acc.dataPtr acc.dataLen.toNat agree dataVisible
  rw [assign_eq s.mem inv acc rest system length opcode infos,
    assign_eq t.mem inv acc rest sysT length (op ▸ opcode) infos]
  rw [← sign, ← write, ← owner, ← same, ← zero]
  split
  · exact ⟨rfl, agree⟩
  · split
    · exact ⟨rfl, agree⟩
    · exact ⟨rfl, copy_write_agree S _ _ _ _ _ agree copyVisible⟩

end VaultV1.Proofs.CompilerSystemCpi
