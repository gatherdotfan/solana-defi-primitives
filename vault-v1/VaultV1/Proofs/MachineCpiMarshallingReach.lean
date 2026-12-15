import VaultV1.Proofs.MachineCpiMarshalling
import VaultV1.Proofs.MachineScalarReach
import VaultV1.Proofs.MachineKeySource309Reach
import VaultV1.Proofs.MachineKeyWorkspaceReach

open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.CertifiedAdmissibility
namespace VaultV1.Proofs.MachineCpiMarshallingReach
set_option maxRecDepth 4096
open ArtifactMachine MachineCpiMarshalling

/-- Account arguments at both marshalling block entries follow from checked
control-flow dataflow and the original transaction input pointer. -/
theorem account_arguments {x : LowerObservation.Input} {f fc saved ir env bid}
    (site : bid = 304 ∨ bid = 311)
    (reach : Reach program entryCert helperCerts x f fc 0 saved (.block bid) ir env) :
    ir.vregs 5 = accPtr x.ptr [] 0 ∧
      ir.vregs 543 = ir.vregs 5 + 8 ∧ ir.vregs 309 = ir.vregs 176 + 8 := by
  have first := MachineFirstAccount.reached_first reach (by rcases site with rfl | rfl <;> decide) ([] : List SerializedAccSpec)
  have input : ir.vregs 0 = x.ptr := by
    rcases MachineInputRegister.reached reach with impossible | result
    · exact False.elim (impossible rfl)
    · exact result
  have key : ir.vregs 543 = ir.vregs 0 + 16 := by
    rcases MachineScalarReach.reached reach with impossible | result
    · exact False.elim (impossible rfl)
    · have value := result (.imm 543 .add64 0 16) (by
        rcases site with rfl | rfl <;> decide +kernel)
      exact value
  have system : ir.vregs 309 = ir.vregs 176 + 8 := by
    rcases MachineKeySource309Reach.reached reach with impossible | result
    · exact False.elim (impossible rfl)
    · exact result (by rcases site with rfl | rfl <;> decide)
  refine ⟨first, ?_, system⟩
  rw [key, input, first, SourceLayout.first_account, UInt64.add_assoc]
  rfl

/-- Executing the actual Allocate prefix from an operationally reached block
constructs the source image, without a siteMem or siteMeta assumption. -/
theorem allocate_from_reached_block {x : LowerObservation.Input} {f fc saved ir env}
    (reach : Reach program entryCert helperCerts x f fc 0 saved (.block 304) ir env)
    (fuel : Nat) (post : IRState) (final : SvmMeta)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem (fuel + 1)
      allocatePrefix ir env = some (post, final)) :
    post.mem = (Create.allocationState (SvmState.ofMemMeta ir.mem env) (ir.vregs 176)
      (accPtr x.ptr [] 0) (ir.vregs 534) (x.initStackSp - 168)).mem ∧ final = env := by
  obtain ⟨first, key, system⟩ := account_arguments (Or.inl rfl) reach
  have image := allocate_image ir env fuel (ir.vregs 176) key system
  rw [run] at image
  have stack : ir.stackPtr = x.initStackSp := by
    rcases MachineReach.shape reach with ⟨_,_,_,_,result⟩ | ⟨_,_,one,_,_,_⟩
    · exact result
    · omega
  simpa only [Option.map_some, Option.some.injEq, Prod.mk.injEq, first, stack] using image

/-- The Assign block inherits all workspace arguments from Allocate's checked
register dataflow, independently of native-call success assumptions. -/
theorem assign_arguments {x : LowerObservation.Input} {f fc saved ir env}
    (reach : Reach program entryCert helperCerts x f fc 0 saved (.block 311) ir env) :
    ir.vregs 565 = ir.stackPtr - 52 ∧ ir.vregs 570 = ir.stackPtr - 112 ∧
      ir.vregs 566 = ir.stackPtr - 128 ∧ ir.vregs 559 = ir.stackPtr - 56 := by
  have copy : ir.vregs 565 = ir.stackPtr - 52 := by
    rcases MachineKeyWorkspaceReach.reached reach with impossible | result
    · exact False.elim (impossible rfl)
    · have value := result (show MachineKeyWorkspaceCertificate.facts 311 = true by decide +kernel)
      change ir.vregs 565 = ir.stackPtr + signExt16 (-52) at value
      simpa only [show signExt16 (-52) = -(52 : UInt64) by decide, UInt64.add_neg_eq_sub] using value
  rcases MachineRegisterCertificate.reached MachineRegisterTable.checked reach with impossible | result
  · exact False.elim (impossible rfl)
  · refine ⟨copy, ?_, ?_, ?_⟩
    · have value := result (.stackBase 570 (-112)) (by decide +kernel)
      change ir.vregs 570 = ir.stackPtr + signExt16 (-112) at value
      simpa only [show signExt16 (-112) = -(112 : UInt64) by decide, UInt64.add_neg_eq_sub] using value
    · have value := result (.stackBase 566 (-128)) (by decide +kernel)
      change ir.vregs 566 = ir.stackPtr + signExt16 (-128) at value
      simpa only [show signExt16 (-128) = -(128 : UInt64) by decide, UInt64.add_neg_eq_sub] using value
    · have value := result (.stackBase 559 (-56)) (by decide +kernel)
      change ir.vregs 559 = ir.stackPtr + signExt16 (-56) at value
      simpa only [show signExt16 (-56) = -(56 : UInt64) by decide, UInt64.add_neg_eq_sub] using value

/-- The source Assign image follows from reached entry arguments and actual
prefix execution, including the sequential key-copy helper. -/
theorem assign_from_reached_block {x : LowerObservation.Input} {f fc saved ir env}
    (reach : Reach program entryCert helperCerts x f fc 0 saved (.block 311) ir env)
    (fuel : Nat) (post : IRState) (final : SvmMeta)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem (fuel + 1)
      assignPrefix ir env = some (post, final)) :
    post.mem = (Create.assignmentState (SvmState.ofMemMeta ir.mem env) (ir.vregs 176)
      (accPtr x.ptr [] 0) (ir.vregs 212) (ir.vregs 534) (x.initStackSp - 168)).mem ∧ final = env := by
  obtain ⟨first, key, system⟩ := account_arguments (Or.inr rfl) reach
  obtain ⟨copy, info, metaPtr, data⟩ := assign_arguments reach
  have image := assign_image ir env fuel (ir.vregs 176) key system copy info metaPtr data
  rw [run] at image
  have stack : ir.stackPtr = x.initStackSp := by
    rcases MachineReach.shape reach with ⟨_,_,_,_,result⟩ | ⟨_,_,one,_,_,_⟩
    · exact result
    · omega
  simpa only [Option.map_some, Option.some.injEq, Prod.mk.injEq, first, stack] using image

end VaultV1.Proofs.MachineCpiMarshallingReach
