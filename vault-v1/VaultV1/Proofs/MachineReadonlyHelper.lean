import VaultV1.Proofs.MachineConfigAccess
open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineReadonlyHelper
open ArtifactMachine

def readonly (s : Stmt) : Bool := match s with
  | .store .. | .storeImm .. | .storeStack .. | .storeStackImm .. | .syscall .. | .call .. => false
  | _ => true

private theorem plain_memory {s : Stmt} {ir post : IRState}
    (read : readonly s = true) (run : evalIRStmt s ir = some post) : post.mem = ir.mem := by
  cases s <;> simp only [readonly, Bool.false_eq_true] at read
  all_goals simp only [evalIRStmt] at run
  all_goals repeat' first | (split at run) | (cases run)
  all_goals rfl

private theorem statements (p : Program) (sys : IRSyscallSem SvmMeta) (fuel : Nat)
    (ss : List Stmt) (ir post : IRState) (env final : SvmMeta)
    (read : ∀ s ∈ ss, readonly s = true)
    (run : evalIRProgBlocks.evalIRProgStmts p sys fuel ss ir env = some (post, final)) :
    post.mem = ir.mem := by
  induction ss generalizing ir env with
  | nil => rw [evalIRProgStmts_nil] at run; cases run; rfl
  | cons s rest ih =>
    have headRead := read s (List.mem_cons_self ..)
    have tailRead : ∀ t ∈ rest, readonly t = true := fun t ht => read t (List.mem_cons_of_mem _ ht)
    rw [evalIRProgStmts_cons_eq] at run
    cases s with
    | syscall => simp [readonly] at headRead
    | call => simp [readonly] at headRead
    | _ =>
      dsimp only at run
      split at run
      · cases run
      · rename_i intermediate step
        exact (ih _ _ tailRead run).trans (plain_memory headRead step)

/-- Read-only functions preserve memory for every successful execution fuel,
without evaluating the caller or assuming a successful helper result. -/
theorem returns (p : Program) (sys : IRSyscallSem SvmMeta) (f : Func)
    (safe : f.blocks.toList.all (fun b => b.stmts.toList.all readonly) = true)
    (fuel : Nat) (bid : BlockId) (ir : IRState) (env : SvmMeta)
    (value : UInt64) (mem : UInt64 → UInt8) (final : SvmMeta)
    (run : evalIRProgBlocks p sys f fuel bid ir env = .halted value mem final) : mem = ir.mem := by
  induction fuel generalizing bid ir env with
  | zero => simp [evalIRProgBlocks] at run
  | succ fuel ih =>
    rw [evalIRProgBlocks] at run
    split at run
    · cases run
    · rename_i b found
      have read := List.all_eq_true.mp safe b (List.mem_of_find?_eq_some found)
      split at run
      · cases run
      · rename_i post host executed
        have memory := statements p sys fuel b.stmts.toList ir post env host (List.all_eq_true.mp read) executed
        split at run
        · cases run; exact memory
        · cases run
        · split at run
          · cases run
          · split at run
            · have after := ih _ _ _ run
              exact after.trans ((bindParallelVals_mem _ _).trans memory)
            · cases run

/-- The actual parser helpers have no stores, helper calls or syscalls. -/
theorem actual_parser {helper : Func} {name : String}
    (nameOk : name = "fn_0_" ∨ name = "fn_1_")
    (found : findHelper? program.helpers.toList name = some helper) :
    helper.blocks.toList.all (fun b => b.stmts.toList.all readonly) = true := by
  rcases nameOk with rfl | rfl
  · have checked : (findHelper? program.helpers.toList "fn_0_").all
        (fun f => f.blocks.toList.all (fun b => b.stmts.toList.all readonly)) = true := by decide +kernel
    simpa only [found, Option.all_some] using checked
  · have checked : (findHelper? program.helpers.toList "fn_1_").all
        (fun f => f.blocks.toList.all (fun b => b.stmts.toList.all readonly)) = true := by decide +kernel
    simpa only [found, Option.all_some] using checked

end VaultV1.Proofs.MachineReadonlyHelper
