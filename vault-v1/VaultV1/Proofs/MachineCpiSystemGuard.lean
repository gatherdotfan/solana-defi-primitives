import VaultV1.Proofs.MachineCpiPrefixReach

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ProgramCallRefinement
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.CertifiedAdmissibility
namespace VaultV1.Proofs.MachineCpiSystemGuard
open ArtifactMachine

/-- The actual two guards immediately before native creation marshalling. -/
def allocateGuard : Block :=
  { id := 302, params := #[], stmts := #[.storeStack .b8 (-224) 536,
      .storeStackImm .b8 (-216) 1, .load .b8 547 176 8, .load .b8 548 176 16,
      .load .b8 549 176 24, .load .b8 550 176 32,
      .binOp .or64 551 547 548, .binOp .or64 552 551 549, .binOp .or64 553 552 550],
    term := .brCmpImm .ne 553 0 181 #[] 304 #[] }

def assignGuard : Block :=
  { id := 306, params := #[], stmts := #[.load .b8 580 176 8, .load .b8 581 176 16,
      .load .b8 582 176 24, .load .b8 583 176 32,
      .binOp .or64 584 580 581, .binOp .or64 585 584 582, .binOp .or64 586 585 583],
    term := .brCmpImm .ne 586 0 181 #[] 311 #[] }

theorem actual_allocate : findBlock? program.entry.blocks.toList 302 = some allocateGuard := by decide +kernel
theorem actual_assign : findBlock? program.entry.blocks.toList 306 = some assignGuard := by decide +kernel

/-- Passing the real Allocate branch proves all four System key words zero in
its post-memory. The descriptor stores occur before the checked loads. -/
theorem allocate_pass (fuel : Nat) (ir post : IRState) (env final : SvmMeta) (args : Array VReg)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
      allocateGuard.stmts.toList ir env = some (post,final))
    (branch : evalIRTerm allocateGuard.term post = .jump 304 args) :
    Create.SystemKey (SvmState.ofMemMeta post.mem final) (post.vregs 176) := by
  simp +decide [allocateGuard, evalIRProgStmts_cons_eq, evalIRProgStmts_nil,
    evalIRStmt, IRState.setVReg, IRState.setMem, evalBinOp, evalAlu64, BinOp.toAluOp] at run
  rcases run with ⟨rfl,rfl⟩
  simp +decide [allocateGuard, evalIRTerm,
    CmpOp.evalU64, signExt32] at branch
  simp +decide [Create.SystemKey, SvmState.ofMemMeta, svmState_readU64_eq_loadBytes,
    AccountView.keyPtr, ABI.accKeyOffset,
    UInt64.add_assoc]
  split at branch
  · rename_i zero
    change _ = (0 : UInt64) at zero
    simpa only [UInt64.or_eq_zero_iff, and_assoc,
      show signExt16 8 = 8 by decide, show signExt16 16 = 16 by decide,
      show signExt16 24 = 24 by decide, show signExt16 32 = 32 by decide,
      show signExt32 1 = 1 by decide, show Int64.toUInt64 1 = 1 by decide] using zero
  · cases branch

/-- Assign repeats the full System-key guard after Allocate returns. -/
theorem assign_pass (fuel : Nat) (ir post : IRState) (env final : SvmMeta) (args : Array VReg)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
      assignGuard.stmts.toList ir env = some (post,final))
    (branch : evalIRTerm assignGuard.term post = .jump 311 args) :
    Create.SystemKey (SvmState.ofMemMeta post.mem final) (post.vregs 176) := by
  simp +decide [assignGuard, evalIRProgStmts_cons_eq, evalIRProgStmts_nil,
    evalIRStmt, IRState.setVReg, evalBinOp, evalAlu64, BinOp.toAluOp] at run
  rcases run with ⟨rfl,rfl⟩
  simp +decide [assignGuard, evalIRTerm,
    CmpOp.evalU64, signExt32] at branch
  simp +decide [Create.SystemKey, SvmState.ofMemMeta, svmState_readU64_eq_loadBytes,
    AccountView.keyPtr, ABI.accKeyOffset,
    UInt64.add_assoc]
  split at branch
  · rename_i zero
    change _ = (0 : UInt64) at zero
    simpa only [UInt64.or_eq_zero_iff, and_assoc,
      show signExt16 8 = 8 by decide, show signExt16 16 = 16 by decide,
      show signExt16 24 = 24 by decide, show signExt16 32 = 32 by decide,
      show signExt32 1 = 1 by decide, show Int64.toUInt64 1 = 1 by decide] using zero
  · cases branch

private theorem found_id {blocks : List Block} {bid : BlockId} {b : Block}
    (found : findBlock? blocks bid = some b) : b.id = bid := by
  have selected := List.find?_some (p := fun block : Block => block.id == bid) found
  simpa using selected

private theorem successor {term : Term} {ir : IRState} {target : BlockId} {args : Array VReg}
    (run : evalIRTerm term ir = .jump target args) : target ∈ term.succs.toList := by
  cases term <;> simp only [evalIRTerm] at run
  all_goals repeat' first | (split at run) | (cases run)
  all_goals simp [Term.succs]

/-- Control-flow reachability itself supplies the System key pin at either
marshalling block; an untrusted key cannot bypass its immediate predecessor. -/
theorem reached {x : LowerObservation.Input} {f fc d saved loc ir env}
    (reach : Reach program entryCert helperCerts x f fc d saved loc ir env) :
    d ≠ 0 ∨ match loc with
    | .block bid => bid = 304 ∨ bid = 311 →
        Create.SystemKey (SvmState.ofMemMeta ir.mem env) (ir.vregs 176)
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
      · have id : bid = 302 := (found_id found).symm.trans (edges.1 rfl)
        subst bid
        rw [actual_allocate] at found
        cases found
        rw [MachineCpiRouteCertificate.actual_allocate] at target
        cases target
        have result := allocate_pass fuel ir post env final args run branch
        have empty : MachineCpiRouteCertificate.allocateBlock.params = #[] := by decide +kernel
        simpa only [LowerProofs.bindBlockParams, empty, bindParallelVals, Array.toList_empty, List.zip_nil_left] using result
      · have id : bid = 306 := (found_id found).symm.trans (edges.2.2.2 rfl)
        subst bid
        rw [actual_assign] at found
        cases found
        rw [MachineCpiRouteCertificate.actual_assign] at target
        cases target
        have result := assign_pass fuel ir post env final args run branch
        have empty : MachineCpiRouteCertificate.assignBlock.params = #[] := by decide +kernel
        simpa only [LowerProofs.bindBlockParams, empty, bindParallelVals, Array.toList_empty, List.zip_nil_left] using result
    · exact Or.inl zero

/-- Public block-entry form with no unproved System-key premise. -/
theorem at_block {x : LowerObservation.Input} {f fc saved bid ir env}
    (site : bid = 304 ∨ bid = 311)
    (reach : Reach program entryCert helperCerts x f fc 0 saved (.block bid) ir env) :
    Create.SystemKey (SvmState.ofMemMeta ir.mem env) (ir.vregs 176) := by
  rcases reached reach with impossible | result
  · exact False.elim (impossible rfl)
  · exact result site

end VaultV1.Proofs.MachineCpiSystemGuard
