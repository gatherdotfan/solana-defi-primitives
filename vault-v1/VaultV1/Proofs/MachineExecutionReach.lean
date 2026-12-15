import VaultV1.Proofs.MachineCpiPrefixReach

open LeanSVM LeanSVM.Compiler
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ProgramCallRefinement
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.CertifiedAdmissibility
namespace VaultV1.Proofs.MachineExecutionReach
open ArtifactMachine

/-- Executing a statement prefix supplies its actual reached continuation.
Helper calls use the evaluator's concrete helper result, never an assumed
source or desired state relation. -/
theorem executed_prefix {x : LowerObservation.Input} {f fc depth saved}
    (fuel : Nat) (pre suffix : List Stmt) (ir post : IRState) (env final : SvmMeta)
    (reach : Reach program entryCert helperCerts x f fc depth saved (.stmts (pre ++ suffix)) ir env)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel pre ir env = some (post,final)) :
    Reach program entryCert helperCerts x f fc depth saved (.stmts suffix) post final := by
  induction pre generalizing ir env with
  | nil =>
    rw [evalIRProgStmts_nil] at run
    cases run
    simpa using reach
  | cons s pre ih =>
    rw [evalIRProgStmts_cons_eq] at run
    cases s with
    | syscall dst sym args =>
      dsimp only at run
      split at run
      · cases run
      · rename_i rv mem host call
        exact ih _ _ (Reach.syscall (by simpa only [List.cons_append] using reach) call) run
    | call dst name args =>
      dsimp only at run
      split at run
      · cases run
      · rename_i hf found
        split at run
        · rename_i arity
          cases helper : evalIRProgBlocks program solanaSyscallSem hf fuel 0
              (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
                ir.rodataBase ir.rodataBytes) env with
          | stuck => simp only [helper] at run; cases run
          | halted rv mem host =>
            simp only [helper] at run
            exact ih _ _ (Reach.resume (by simpa only [List.cons_append] using reach) found
              (by simpa using arity) helper) run
        · cases run
    | _ =>
      dsimp only at run
      split at run
      · cases run
      · rename_i next step
        exact ih _ _ (Reach.plain (by simpa only [List.cons_append] using reach) step) run

end VaultV1.Proofs.MachineExecutionReach
