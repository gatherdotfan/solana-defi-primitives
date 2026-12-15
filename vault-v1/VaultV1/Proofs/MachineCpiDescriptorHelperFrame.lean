import VaultV1.Proofs.MachineWriteInfoExecution
import VaultV1.Proofs.MachinePubkeyCopyExecution

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerSyscallFraming
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerProofs
namespace VaultV1.Proofs.MachineCpiDescriptorHelperFrame
open ArtifactMachine

/-- Both optimized marshalling helpers leave the entire live 48-byte seed
descriptor table untouched. This includes all six descriptor words. -/
theorem write_info (sp : UInt64) (room : 568 ≤ sp.toNat)
    (mem : UInt64 → UInt8) (acc a : UInt64)
    (inside : Buffer (sp - 256) 48 a) :
    SourceAccountInfo.infoMemory mem (sp - 112) acc a = mem a := by
  apply MachineWriteInfoExecution.memory_outside
  intro k hk same
  have desc : (sp - 256).toNat = sp.toNat - 256 := by
    have h := MachineWriteInfoExecution.stack_byte_nat sp room 256 0 (by decide) (by decide)
    simpa using h
  have out := MachineWriteInfoExecution.stack_byte_nat sp room 112 k (by decide) (by omega)
  change (sp - 112 + UInt64.ofNat k).toNat = sp.toNat - 112 + k at out
  rw [same] at inside
  change (sp - 256).toNat ≤ (sp - 112 + UInt64.ofNat k).toNat ∧
    (sp - 112 + UInt64.ofNat k).toNat < (sp - 256).toNat + 48 at inside
  rw [desc, out] at inside
  omega

theorem copy_key (sp : UInt64) (room : 568 ≤ sp.toNat)
    (mem : UInt64 → UInt8) (src a : UInt64)
    (inside : Buffer (sp - 256) 48 a) :
    MachinePubkeyCopyExecution.copyMemory mem (sp - 52) src a = mem a := by
  apply MachinePubkeyCopyExecution.memory_outside
  intro k hk same
  have desc : (sp - 256).toNat = sp.toNat - 256 := by
    have h := MachineWriteInfoExecution.stack_byte_nat sp room 256 0 (by decide) (by decide)
    simpa using h
  have out := MachineWriteInfoExecution.stack_byte_nat sp room 52 k (by decide) (by omega)
  change (sp - 52 + UInt64.ofNat k).toNat = sp.toNat - 52 + k at out
  rw [same] at inside
  change (sp - 256).toNat ≤ (sp - 52 + UInt64.ofNat k).toNat ∧
    (sp - 52 + UInt64.ofNat k).toNat < (sp - 256).toNat + 48 at inside
  rw [desc, out] at inside
  omega

/-- The actual reached account-info helper return preserves every descriptor
byte, regardless of the account's contents or aliasing. -/
theorem reached_write_info {x : LowerObservation.Input} {f fc saved ir env dst args rest}
    (reach : CertifiedAdmissibility.Reach program entryCert helperCerts
      x f fc 0 saved (.stmts (.call dst "fn_3_" args :: rest)) ir env)
    (room : 568 ≤ x.initStackSp.toNat)
    (fuel : Nat) (value : UInt64) (post : UInt64 → UInt8) (env' : SvmMeta)
    (run : evalIRProgBlocks program solanaSyscallSem
      MachineWriteInfoExecution.writeFunction fuel 0
      (initFuncIRState MachineWriteInfoExecution.writeFunction
        (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
        ir.rodataBase ir.rodataBytes) env = .halted value post env') :
    ∀ a, Buffer (x.initStackSp - 256) 48 a → post a = ir.mem a := by
  have effect := MachineWriteInfoExecution.reached_return reach fuel value post env' run
  rw [effect.2.1]
  intro a inside
  exact write_info x.initStackSp room ir.mem _ a inside

/-- The actual reached pubkey-copy helper return likewise preserves the full
descriptor table, including an overlapping source buffer. -/
theorem reached_copy_key {x : LowerObservation.Input} {f fc saved ir env dst rest}
    (reach : CertifiedAdmissibility.Reach program entryCert helperCerts
      x f fc 0 saved (.stmts (.call dst "fn_4_" #[565,212] :: rest)) ir env)
    (room : 568 ≤ x.initStackSp.toNat)
    (fuel : Nat) (value : UInt64) (post : UInt64 → UInt8) (env' : SvmMeta)
    (run : evalIRProgBlocks program solanaSyscallSem
      MachinePubkeyCopyExecution.copyFunction fuel 0
      (initFuncIRState MachinePubkeyCopyExecution.copyFunction
        (#[565,212].toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
        ir.rodataBase ir.rodataBytes) env = .halted value post env') :
    ∀ a, Buffer (x.initStackSp - 256) 48 a → post a = ir.mem a := by
  have output := MachineKeyCopyWorkspace.reached_value reach
  change evalIRProgBlocks program solanaSyscallSem MachinePubkeyCopyExecution.copyFunction fuel 0
    (initFuncIRState MachinePubkeyCopyExecution.copyFunction
      [ir.vregs 565, ir.vregs 212] ir.mem (ir.stackPtr + 4096)
      ir.rodataBase ir.rodataBytes) env = .halted value post env' at run
  rw [output,
    show signExt16 (-52) = -(52 : UInt64) by decide,
    UInt64.add_neg_eq_sub] at run
  have effect := MachinePubkeyCopyExecution.returns (x.initStackSp - 52) (ir.vregs 212)
    (ir.stackPtr + 4096) ir.rodataBase ir.rodataBytes ir.mem env fuel
    value post env' run
  rw [effect.2.1]
  intro a inside
  exact copy_key x.initStackSp room ir.mem _ a inside

end VaultV1.Proofs.MachineCpiDescriptorHelperFrame
