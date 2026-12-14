import VaultV1.Proofs.MachinePdaCustodyFinalSeed
import VaultV1.Proofs.MachineKeySlotRegion

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerSyscallFraming
open LowerProofs ProgramRefinement ProgramCallRefinement CertifiedAdmissibility
namespace VaultV1.Proofs.MachinePdaFinalSeedVisibility
open ArtifactMachine MachineFrameGeometry MachineCpiVisibility

private theorem bytes_of_region (sp p : UInt64) (n : Nat)
    (room : 568 ≤ sp.toNat) (stackLow : sp.toNat ≤ ACC_MEM_LO.toNat)
    (region : MachineHelperBounds.Region sp p n) :
    BytesVisible (privateRegion sp) p n := by
  obtain ⟨bound,separate⟩ := MachineHelperBounds.region_safe sp p n room stackLow region
  exact bytes_of_offsets _ _ _ (offsets_of_buffer _ _ _ bound separate)

/-- The first Squads PDA's final seed is the authenticated multisig account
data window and has the live 32-byte length stored in its descriptor. -/
theorem multisig_final_seed {x : LowerObservation.Input} {specs ixLen f fc depth saved ir env dst rest}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (room : 568 ≤ x.initStackSp.toNat)
    (stackLow : x.initStackSp.toNat ≤ ACC_MEM_LO.toNat)
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_try_find_program_address"
        #[503,323,445,505,501] :: rest)) ir env) :
    BytesVisible (privateRegion x.initStackSp)
      ((SvmState.ofMemMeta ir.mem env).readU64 (x.initStackSp - 336))
      ((SvmState.ofMemMeta ir.mem env).readU64 (x.initStackSp - 328)).toNat := by
  have slot := MachinePdaPointerRegisters.multisig_slot layout reach
  have reg := MachinePdaPointerRegisters.multisig_register reach
  have ptr := MachinePdaPointerWrites.multisig_pointer reach
  rw [reg, slot.1] at ptr
  have len := MachinePdaLastStores.multisig_length reach
  have region := MachineKeySlotRegion.slot_key layout headroom
    (i := 2) (offset := 96) (Nat.le_of_lt (by simpa [MachineSlotSeeds.Known,
      MachineSlotSeeds.slotIndex] using slot.2)) (by decide)
  have visible := bytes_of_region x.initStackSp
    (accPtr x.ptr specs 2 + 96) 32 room stackLow region
  simpa only [svmState_readU64_eq_loadBytes, SvmState.ofMemMeta, ptr, len,
    UInt64.reduceToNat, MachineSlotSeeds.slotIndex] using visible

/-- The Vault PDA's final seed is the authenticated recipient account key
window and has the live 32-byte length stored in its descriptor. -/
theorem vault_final_seed {x : LowerObservation.Input} {specs ixLen f fc depth saved ir env dst rest}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (room : 568 ≤ x.initStackSp.toNat)
    (stackLow : x.initStackSp.toNat ≤ ACC_MEM_LO.toNat)
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_try_find_program_address"
        #[534,209,212,535,536] :: rest)) ir env) :
    BytesVisible (privateRegion x.initStackSp)
      ((SvmState.ofMemMeta ir.mem env).readU64 (x.initStackSp - 240))
      ((SvmState.ofMemMeta ir.mem env).readU64 (x.initStackSp - 232)).toNat := by
  have slot := MachinePdaPointerRegisters.vault_slot layout reach
  have reg := MachinePdaPointerRegisters.vault_register reach
  have ptr := MachinePdaPointerWrites.vault_pointer reach
  rw [reg, slot.1] at ptr
  have len := MachinePdaLastStores.vault_length reach
  have region := MachineKeySlotRegion.slot_key layout headroom
    (i := 1) (offset := 8) (Nat.le_of_lt (by simpa [MachineSlotSeeds.Known,
      MachineSlotSeeds.slotIndex] using slot.2)) (by decide)
  have visible := bytes_of_region x.initStackSp
    (accPtr x.ptr specs 1 + 8) 32 room stackLow region
  simpa only [svmState_readU64_eq_loadBytes, SvmState.ofMemMeta, ptr, len,
    UInt64.reduceToNat, MachineSlotSeeds.slotIndex] using visible

end VaultV1.Proofs.MachinePdaFinalSeedVisibility
