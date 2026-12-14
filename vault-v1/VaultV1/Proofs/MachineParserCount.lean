import VaultV1.Proofs.MachineFirstAccount
open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineParserCount
open ArtifactMachine

def guardThree : Block :=
  {id := 17, stmts := #[.load .b8 31 0 0], term := .brCmpImm .ult 31 3 16 #[] 19 #[]}
def guardEight : Block :=
  {id := 100, stmts := #[.load .b8 168 0 0], term := .brCmpImm .ult 168 8 16 #[] 102 #[]}

theorem actual_three : findBlock? program.entry.blocks.toList 17 = some guardThree := rfl
theorem actual_eight : findBlock? program.entry.blocks.toList 100 = some guardEight := rfl

theorem checked_predecessors : program.entry.blocks.toList.all (fun b =>
    b.term.succs.toList.all (fun t => (t != 19 || b.id == 17) && (t != 102 || b.id == 100))) = true := by
  decide +kernel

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

private theorem nat_lt {n k : Nat} (bound : n < 2 ^ 64) (small : k < 2 ^ 64) :
    UInt64.ofNat n < UInt64.ofNat k ↔ n < k := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt bound, Nat.mod_eq_of_lt small]

private theorem three_run {x : LowerObservation.Input} {specs ixLen fuel ir post env final args}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (memory : ir.mem = x.initMem) (pointer : ir.vregs 0 = x.ptr)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
      guardThree.stmts.toList ir env = some (post, final))
    (jump : evalIRTerm guardThree.term post = .jump 19 args) : 3 ≤ specs.length := by
  simp only [guardThree, evalIRProgStmts_cons_eq, evalIRStmt, evalIRProgStmts_nil] at run
  cases run
  have length := layout.numAccsEq
  rw [svmState_readU64_eq_loadBytes] at length
  change Proofs.loadBytes x.initMem x.ptr .b8 = UInt64.ofNat specs.length at length
  simp only [guardThree, evalIRTerm, CmpOp.evalU64, IRState.setVReg, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at jump
  change (if Proofs.loadBytes ir.mem (ir.vregs 0 + Proofs.signExt16 0) .b8 < (3 : UInt64)
    then IRTermResult.jump 16 #[] else .jump 19 #[]) = .jump 19 args at jump
  rw [show Proofs.signExt16 0 = 0 by rfl, UInt64.add_zero, pointer, memory, length] at jump
  split at jump
  · cases jump
  · rename_i notLess
    have natNot : ¬specs.length < 3 := by
      intro less
      exact notLess ((nat_lt layout.lenLt64 (by decide)).mpr less)
    omega

private theorem eight_run {x : LowerObservation.Input} {specs ixLen fuel ir post env final args}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (memory : ir.mem = x.initMem) (pointer : ir.vregs 0 = x.ptr)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
      guardEight.stmts.toList ir env = some (post, final))
    (jump : evalIRTerm guardEight.term post = .jump 102 args) : 8 ≤ specs.length := by
  simp only [guardEight, evalIRProgStmts_cons_eq, evalIRStmt, evalIRProgStmts_nil] at run
  cases run
  have length := layout.numAccsEq
  rw [svmState_readU64_eq_loadBytes] at length
  change Proofs.loadBytes x.initMem x.ptr .b8 = UInt64.ofNat specs.length at length
  simp only [guardEight, evalIRTerm, CmpOp.evalU64, IRState.setVReg, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at jump
  change (if Proofs.loadBytes ir.mem (ir.vregs 0 + Proofs.signExt16 0) .b8 < (8 : UInt64)
    then IRTermResult.jump 16 #[] else .jump 102 #[]) = .jump 102 args at jump
  rw [show Proofs.signExt16 0 = 0 by rfl, UInt64.add_zero, pointer, memory, length] at jump
  split at jump
  · cases jump
  · rename_i notLess
    have natNot : ¬specs.length < 8 := by
      intro less
      exact notLess ((nat_lt layout.lenLt64 (by decide)).mpr less)
    omega

/-- The actual guarded entry edges guarantee enough original serialized slots
for the fixed three-call and eight-call parser chains. -/
theorem reached {x : LowerObservation.Input} {specs ixLen f fc depth saved loc ir env}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (reach : Reach program entryCert helperCerts x f fc depth saved loc ir env) :
    depth ≠ 0 ∨ match loc with
      | .block bid => (bid = 19 → 3 ≤ specs.length) ∧ (bid = 102 → 8 ≤ specs.length)
      | .stmts _ => True := by
  induction reach with
  | entry => exact Or.inr ⟨by simp, by simp⟩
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
      have predecessor := List.all_eq_true.mp (List.all_eq_true.mp checked_predecessors b
        (List.mem_of_find?_eq_some found)) tgt (jump_successor jump)
      obtain ⟨three, eight⟩ := Bool.and_eq_true_iff.mp predecessor
      have pointer : ir.vregs 0 = x.ptr := by
        rcases MachineInputRegister.reached previous with impossible | result
        · exact False.elim (impossible zero)
        · exact result
      have memory : MachineParserMemory.parserBlock bid = true → ir.mem = x.initMem := by
        rcases MachineParserMemory.reached previous with impossible | result
        · exact False.elim (impossible zero)
        · exact result
      apply Or.inr
      constructor
      · intro targetId
        subst tgt
        have sourceId : bid = 17 := by simpa [found_id found] using three
        subst bid
        rw [actual_three] at found
        cases found
        exact three_run layout (memory rfl) pointer run jump
      · intro targetId
        subst tgt
        have sourceId : bid = 100 := by simpa [found_id found] using eight
        subst bid
        rw [actual_eight] at found
        cases found
        exact eight_run layout (memory rfl) pointer run jump
    · exact Or.inl zero

end VaultV1.Proofs.MachineParserCount
