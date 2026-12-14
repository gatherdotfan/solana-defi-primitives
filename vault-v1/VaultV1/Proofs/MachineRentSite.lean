import VaultV1.Proofs.MachineFrameGeometry
import VaultV1.Proofs.CompilerSpillFrame

open LeanSVM LeanSVM.Compiler
open ProgramRefinement ProgramCallRefinement LowerSyscallFraming CompileProofs
namespace VaultV1.Proofs.MachineRentSite
open MachineFrameGeometry

/-- The Rent syscall at the entry workspace has the full machine spill
contract for arbitrary differing spill bytes and arbitrary Rent metadata.
The output address is derived from the actual entry frame, not supplied as an
unrelated safe buffer. Reaching this site is established separately. -/
theorem spill_frame (sp : UInt64) (room : 568 ≤ sp.toNat)
    (irMem machMem : Memory) (host : SvmMeta) (rv : UInt64)
    (post : Memory) (host' : SvmMeta)
    (agree : MemAgreeOutside (privateRegion sp) irMem machMem) :
    SpillFrame (privateRegion sp) (privateRegion sp)
      (fun mem => solanaSyscallSem.call "sol_get_rent_sysvar" (sp - 448, 0, 0, 0, 0) mem host)
      irMem machMem rv post host' := by
  have geometry := workspace_buffer sp room 0 24 (by decide)
  simp only [UInt64.reduceOfNat, UInt64.add_zero] at geometry
  apply CompilerSpillFrame.rent_spill_frame (privateRegion sp) (privateRegion sp)
    (sp - 448, 0, 0, 0, 0) irMem machMem host rv post host' agree
  · have bound := sp.toNat_lt
    change (sp - 448).toNat + 24 ≤ 2 ^ 64
    omega
  · exact geometry.2

/-- Runtime stack geometry constructs the actual successful Rent call. This
prevents the spill contract from being used only on an impossible return path. -/
theorem succeeds (sp : UInt64) (room : 568 ≤ sp.toNat)
    (below : sp.toNat ≤ ACC_MEM_LO.toNat) (aligned : sp.toNat % 8 = 0)
    (mem : Memory) (host : SvmMeta) :
    solanaSyscallSem.call "sol_get_rent_sysvar" (sp - 448, 0, 0, 0, 0) mem host =
      some (0, (CompilerRent.rentWrite (sp - 448) (SvmState.ofMemMeta mem host)).mem, host) := by
  have pointer : (sp - 448).toNat = sp.toNat - 448 := by
    rw [UInt64.toNat_sub_of_le sp 448 (UInt64.le_iff_toNat_le.mpr (by change 448 ≤ sp.toNat; omega))]
    rfl
  have nonzero : sp - 448 ≠ 0 := by
    intro zero
    have nat := congrArg UInt64.toNat zero
    rw [pointer] at nat
    change sp.toNat - 448 = 0 at nat
    omega
  have lower : ¬ (sp - 448).toNat ≥ ACC_MEM_LO.toNat := by rw [pointer]; omega
  have alignment : (sp - 448).toNat % 8 = 0 := by rw [pointer]; omega
  rw [CompilerRent.rent_call]
  simp only [nonzero, beq_iff_eq, Bool.false_eq_true, ite_false,
    lower, decide_false, alignment, bne_self_eq_false, Bool.false_or]

/-- The SDK runtime's concrete entry frame has an inhabited real Rent site;
only finite frame constants are computed, and syscall success is universal. -/
theorem runtime_entry_succeeds (mem : Memory) (host : SvmMeta) :
    solanaSyscallSem.call "sol_get_rent_sysvar" (0x200000e40, 0, 0, 0, 0) mem host =
      some (0, (CompilerRent.rentWrite 0x200000e40 (SvmState.ofMemMeta mem host)).mem, host) := by
  exact succeeds 0x200001000 (by decide) (by decide) (by decide) mem host

end VaultV1.Proofs.MachineRentSite
