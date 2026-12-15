import VaultV1.Proofs.MachineAllocateLengthReach
import VaultV1.Proofs.MachineExecutionReach

open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ProgramCallRefinement
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.CertifiedAdmissibility
namespace VaultV1.Proofs.MachineAssignLengthReach
open ArtifactMachine MachineFrameGeometry
set_option maxRecDepth 4096

/-- Configuration of the actual native host at reached Allocate calls. -/
def NativeCalls (x : LowerObservation.Input) : Prop :=
  ∀ f fc d saved ir env args rest,
    Reach program entryCert helperCerts x f fc d saved
      (.stmts (.syscall (some 576) "sol_invoke_signed_c" args :: rest)) ir env →
    MachineNativeMeta.Native env

theorem allocate_block_length {x : LowerObservation.Input} {specs ixLen fc saved ir env fuel post final}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (room : 568 ≤ x.initStackSp.toNat) (stackLow : x.initStackSp.toNat ≤ ACC_MEM_LO.toNat)
    (hosts : NativeCalls x)
    (reach : Reach program entryCert helperCerts x program.entry fc 0 saved (.block 304) ir env)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
      MachineCpiRouteCertificate.allocateBlock.stmts.toList ir env = some (post,final)) :
    loadBytes post.mem (accPtr x.ptr [] 0 + ABI.accDataLenOffset) .b8 = 144 := by
  have body := Reach.body reach MachineCpiRouteCertificate.actual_allocate
  rw [MachineCpiMarshalling.allocate_actual] at body run
  rw [MachineCpiPrefixReach.eval_append] at run
  cases first : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
      MachineCpiMarshalling.allocatePrefix ir env with
  | none => simp only [first,Option.bind_none] at run; cases run
  | some pair =>
    rcases pair with ⟨middle,host⟩
    simp only [first,Option.bind_some] at run
    have atCall := MachineExecutionReach.executed_prefix fuel _ _ ir middle env host body first
    rw [evalIRProgStmts_cons_eq] at run
    dsimp only at run
    split at run
    · cases run
    · rename_i rv mem metadata called
      have length := MachineAllocateLengthReach.allocate_length layout headroom room stackLow atCall
        (hosts _ _ _ _ _ _ _ _ atCall) rv mem metadata called
      rw [evalIRProgStmts_nil] at run
      cases run
      exact length

private theorem guard_memory {fuel ir post env final}
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
      MachineCpiSystemGuard.assignGuard.stmts.toList ir env = some (post,final)) : post.mem = ir.mem := by
  simp +decide [MachineCpiSystemGuard.assignGuard, evalIRProgStmts_cons_eq,
    evalIRProgStmts_nil, evalIRStmt, IRState.setVReg] at run
  rcases run with ⟨rfl,rfl⟩
  rfl

private theorem found_id {blocks : List Block} {bid : BlockId} {b : Block}
    (found : findBlock? blocks bid = some b) : b.id = bid := by
  have selected := List.find?_some (p := fun block : Block => block.id == bid) found
  simpa using selected

private theorem successor {term : Term} {ir : IRState} {target : BlockId} {args : Array VReg}
    (run : evalIRTerm term ir = .jump target args) : target ∈ term.succs.toList := by
  cases term <;> simp only [evalIRTerm] at run
  all_goals repeat' first | (split at run) | (cases run)
  all_goals simp [Term.succs]

/-- Actual control flow carries the successful Allocate length through the
read-only System guard to Assign. No desired account-length premise is used. -/
theorem reached {x : LowerObservation.Input} {specs ixLen f fc d saved loc ir env}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (room : 568 ≤ x.initStackSp.toNat) (stackLow : x.initStackSp.toNat ≤ ACC_MEM_LO.toNat)
    (hosts : NativeCalls x)
    (reach : Reach program entryCert helperCerts x f fc d saved loc ir env) :
    d ≠ 0 ∨ match loc with
    | .block bid => bid = 306 ∨ bid = 311 →
        loadBytes ir.mem (accPtr x.ptr [] 0 + ABI.accDataLenOffset) .b8 = 144
    | .stmts _ => True := by
  induction reach with
  | entry => exact Or.inr (by intro impossible; rcases impossible with impossible | impossible <;> cases impossible)
  | body | plain | syscall | resume => exact Or.inr trivial
  | callee => exact Or.inl (by omega)
  | @jump f fc d saved bid ir env b fuel post final tgt args tb previous found run branch target arity ih =>
    by_cases zero : d = 0
    · subst d
      have func : f = program.entry := by
        rcases MachineReach.shape previous with ⟨func,_,_,_,_⟩ | ⟨_,_,depthOne,_,_,_⟩
        · exact func
        · omega
      subst f
      apply Or.inr
      intro site
      have edges := MachineCpiRouteCertificate.incoming b
        (List.mem_of_find?_eq_some found) tgt (successor branch)
      rcases site with rfl | rfl
      · have id : bid = 304 := (found_id found).symm.trans (edges.2.2.1 rfl)
        subst bid
        rw [MachineCpiRouteCertificate.actual_allocate] at found
        cases found
        rw [MachineCpiSystemGuard.actual_assign] at target
        cases target
        have result := allocate_block_length layout headroom room stackLow hosts previous run
        simpa only [LowerProofs.bindBlockParams, MachineCpiSystemGuard.assignGuard,
          bindParallelVals, Array.toList_empty, List.zip_nil_left] using result
      · have id : bid = 306 := (found_id found).symm.trans (edges.2.2.2 rfl)
        subst bid
        rw [MachineCpiSystemGuard.actual_assign] at found
        cases found
        rw [MachineCpiRouteCertificate.actual_assign] at target
        cases target
        have before : loadBytes ir.mem (accPtr x.ptr [] 0 + ABI.accDataLenOffset) .b8 = 144 := by
          rcases ih with impossible | result
          · exact False.elim (impossible rfl)
          · exact result (Or.inl rfl)
        have result : loadBytes post.mem (accPtr x.ptr [] 0 + ABI.accDataLenOffset) .b8 = 144 := by
          rw [guard_memory run]
          exact before
        have empty : MachineCpiRouteCertificate.assignBlock.params = #[] := by decide +kernel
        simpa only [LowerProofs.bindBlockParams, empty, bindParallelVals, Array.toList_empty, List.zip_nil_left] using result
    · exact Or.inl zero

end VaultV1.Proofs.MachineAssignLengthReach
