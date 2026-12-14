import VaultV1.Proofs.MachineReadonlyHelper
open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineExtendedParserMemory
open ArtifactMachine

def readonly (s : Stmt) : Bool := match s with
  | .store .. | .storeImm .. | .storeStack .. | .storeStackImm .. | .syscall .. => false
  | .call _ name _ => name == "fn_0_" || name == "fn_1_"
  | _ => true

private theorem plain_memory {s : Stmt} {ir post : IRState}
    (read : readonly s = true) (run : evalIRStmt s ir = some post) : post.mem = ir.mem := by
  cases s <;> simp only [readonly, Bool.false_eq_true] at read
  all_goals simp only [evalIRStmt] at run
  all_goals repeat' first | (split at run) | (cases run)
  all_goals rfl

/-- The actual parser helper and every permitted ordinary parser statement are
read-only, for all successful execution fuels and arbitrary memory contents. -/
theorem statements (fuel : Nat) (ss : List Stmt) (ir post : IRState) (env final : SvmMeta)
    (read : ∀ s ∈ ss, readonly s = true)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel ss ir env = some (post, final)) :
    post.mem = ir.mem := by
  induction ss generalizing ir env with
  | nil => rw [evalIRProgStmts_nil] at run; cases run; rfl
  | cons s rest ih =>
    have headRead := read s (List.mem_cons_self ..)
    have tailRead : ∀ t ∈ rest, readonly t = true := fun t ht => read t (List.mem_cons_of_mem _ ht)
    rw [evalIRProgStmts_cons_eq] at run
    cases s with
    | syscall => simp [readonly] at headRead
    | call dst name args =>
      have names : name = "fn_0_" ∨ name = "fn_1_" := by simpa [readonly] using headRead
      dsimp only at run
      split at run
      · cases run
      · rename_i helper found
        have safe := MachineReadonlyHelper.actual_parser names found
        split at run
        · split at run
          · cases run
          · rename_i value mem final' helperRun
            have result := MachineReadonlyHelper.returns program solanaSyscallSem helper safe fuel 0 _ env value mem final' helperRun
            have memory : mem = ir.mem := by simpa only [initFuncIRState, bindParallelVals_mem] using result
            rw [memory] at run
            have tail := ih _ _ tailRead run
            cases dst <;> exact tail
        · cases run
    | _ =>
      dsimp only at run
      split at run
      · cases run
      · rename_i intermediate step
        exact (ih _ _ tailRead run).trans (plain_memory headRead step)

/-- Exact ancestor set through the instruction-sysvar length validation. Later
writers, native syscalls, and error-return blocks are excluded. -/
def parserBlock (bid : BlockId) : Bool := [0,2,4,6,9,11,12,13,15,17,19,20,22,24,27,29,31,33,100,102,103,105,107,110,112,114,116,118,120,122,124,126,128,129,131,133,135,137,139,141,144,146,148,150,152,154].contains bid

def checkedBlock (b : Block) : Bool :=
  (!parserBlock b.id || b.stmts.toList.all readonly) &&
  b.term.succs.toList.all (fun tgt => !parserBlock tgt || parserBlock b.id)

theorem checked : program.entry.blocks.toList.all checkedBlock = true := by decide +kernel

private theorem found_id {blocks : List Block} {bid : BlockId} {b : Block}
    (found : findBlock? blocks bid = some b) : b.id = bid := by
  have filtered : (b.id == bid) = true :=
    List.find?_some (p := fun block : Block => block.id == bid) found
  simpa using filtered

private theorem jump_successor {term : Term} {ir : IRState} {target : BlockId} {args : Array VReg}
    (run : evalIRTerm term ir = .jump target args) : target ∈ term.succs.toList := by
  cases term <;> simp only [evalIRTerm] at run
  all_goals repeat' first | (split at run) | (cases run)
  all_goals simp [Term.succs]

/-- Every actual entry-state of the account parser still contains the original
serialized memory. No parser-success or memory-preservation premise is needed. -/
theorem reached {x : LowerObservation.Input} {f fc depth saved loc ir env}
    (reach : Reach program entryCert helperCerts x f fc depth saved loc ir env) :
    depth ≠ 0 ∨ match loc with
      | .block bid => parserBlock bid = true → ir.mem = x.initMem
      | .stmts _ => True := by
  induction reach with
  | entry => exact Or.inr (fun _ => rfl)
  | body => exact Or.inr trivial
  | plain => exact Or.inr trivial
  | syscall => exact Or.inr trivial
  | resume => exact Or.inr trivial
  | callee => exact Or.inl (by omega)
  | @jump f fc d saved bid ir env b fuel post env' tgt args tb previous found run jump target arity ih =>
    by_cases zero : d = 0
    · have func : f = program.entry := by
        rcases MachineReach.shape previous with ⟨func, _, _, _, _⟩ | ⟨_, _, helperDepth, _, _, _⟩
        · exact func
        · omega
      subst f
      apply Or.inr
      intro targetParser
      have check := List.all_eq_true.mp checked b (List.mem_of_find?_eq_some found)
      obtain ⟨read, successors⟩ := Bool.and_eq_true_iff.mp check
      have origin := List.all_eq_true.mp successors tgt (jump_successor jump)
      have parser : parserBlock b.id = true := by simpa [targetParser] using origin
      have allRead : b.stmts.toList.all readonly = true := by simpa [parser] using read
      rcases ih with nonzero | previousMemory
      · exact False.elim (nonzero zero)
      · have memory := statements fuel b.stmts.toList ir post env env' (List.all_eq_true.mp allRead) run
        have source : parserBlock bid = true := by simpa only [found_id found] using parser
        have paramsMemory : (bindBlockParams tb.params args post).mem = post.mem := by
          simp [bindBlockParams]
        exact paramsMemory.trans (memory.trans (previousMemory source))
    · exact Or.inl zero

end VaultV1.Proofs.MachineExtendedParserMemory
