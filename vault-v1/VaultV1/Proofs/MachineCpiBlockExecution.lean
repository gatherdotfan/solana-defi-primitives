import VaultV1.Proofs.MachineCpiRouteCertificate

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.CertifiedAdmissibility
open LeanSVM.Compiler.LowerSyscallFraming
namespace VaultV1.Proofs.MachineCpiBlockExecution
open ArtifactMachine MachineCpiDescriptorHelperFrame MachineCpiRouteCertificate

/-- At the reached Allocate helper call, the exact helper execution and every
ordinary tail store leave all six signer descriptors unchanged. -/
theorem allocate_helper_tail_frame {x : LowerObservation.Input}
    {f fc saved ir env final post}
    (room : 568 ≤ x.initStackSp.toNat)
    (stack : ir.stackPtr = x.initStackSp)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call none "fn_3_" #[570,5] ::
        (allocateBlock.stmts.toList.drop 14).take 5)) ir env)
    (fuel : Nat)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
      (.call none "fn_3_" #[570,5] ::
        (allocateBlock.stmts.toList.drop 14).take 5) ir env = some (post,final)) :
    ∀ a, Buffer (x.initStackSp - 256) 48 a → post.mem a = ir.mem a := by
  rw [evalIRProgStmts_cons_eq] at run
  simp only [MachineWriteInfoExecution.actual_helper] at run
  split at run
  · rename_i size
    cases helper : evalIRProgBlocks program solanaSyscallSem
        MachineWriteInfoExecution.writeFunction fuel 0
        (initFuncIRState MachineWriteInfoExecution.writeFunction
          (#[570,5].toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
          ir.rodataBase ir.rodataBytes) env with
    | stuck => simp only [helper] at run; cases run
    | halted rv mem' env' =>
      simp only [helper] at run
      have helperFrame := reached_write_info reach room fuel rv mem' env' helper
      have tailFrame := allocate_tail_frame fuel (ir.setMem mem') post env' final
        (by simpa only [IRState.setMem_stackPtr, stack] using room) run
      intro a inside
      have nextInside : Buffer ((ir.setMem mem').stackPtr - 256) 48 a := by
        simpa only [IRState.setMem_stackPtr, stack] using inside
      have afterTail := tailFrame a nextInside
      simpa only [IRState.setMem_mem] using
        afterTail.trans (helperFrame a inside)
  · cases run

end VaultV1.Proofs.MachineCpiBlockExecution
