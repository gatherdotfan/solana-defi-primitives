import VaultV1.Proofs.MachinePdaPointerRegisters
import VaultV1.Proofs.MachinePdaDescriptors

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerSyscallFraming
open LowerProofs ProgramRefinement ProgramCallRefinement CertifiedAdmissibility
namespace VaultV1.Proofs.MachinePdaCustodyFinalSeed
open ArtifactMachine MachineFrameGeometry MachineCpiVisibility

/-- The final one-byte custody-index seed is read from the actual source
workspace at every reached second Squads PDA syscall. -/
theorem reached_visible {x : LowerObservation.Input} {f fc depth saved ir env dst rest}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_try_find_program_address"
        #[503,258,445,505,501] :: rest)) ir env)
    (room : 568 ≤ x.initStackSp.toNat) :
    BytesVisible (privateRegion x.initStackSp)
      ((SvmState.ofMemMeta ir.mem env).readU64 (x.initStackSp - 320))
      ((SvmState.ofMemMeta ir.mem env).readU64 (x.initStackSp - 312)).toNat := by
  have ptr := MachinePdaPointerWrites.custody_pointer reach
  rw [MachinePdaPointerRegisters.custody_register reach] at ptr
  have len := MachinePdaLastStores.custody_length reach
  have address : x.initStackSp - 376 = x.initStackSp - 448 + 72 := by
    simp only [UInt64.sub_eq_add_neg, UInt64.add_assoc]
    congr 1
  have visible : BytesVisible (privateRegion x.initStackSp)
      (x.initStackSp - 376) 1 := by
    apply bytes_of_offsets
    intro off inside
    have h := workspace_offsets x.initStackSp room 72 1 (by decide) off inside
    rw [address]
    simpa only [UInt64.ofNat_add, UInt64.reduceOfNat, UInt64.add_assoc] using h
  simpa only [svmState_readU64_eq_loadBytes, SvmState.ofMemMeta, ptr, len,
    UInt64.reduceToNat] using visible

end VaultV1.Proofs.MachinePdaCustodyFinalSeed
