import VaultV1.Proofs.MachineTrailerSeeds
open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineNoParserLoops
open ArtifactMachine MachineSlotSeeds

def loopThree : Block := {id := 20, params := #[38,39], term := .brCmpImm .ne 39 0 22 #[] 24 #[]}
def loopEight : Block := {id := 103, params := #[180,181], term := .brCmpImm .ne 181 0 105 #[] 107 #[]}

theorem actual_three : findBlock? program.entry.blocks.toList 20 = some loopThree := rfl
theorem actual_eight : findBlock? program.entry.blocks.toList 103 = some loopEight := rfl

def checkedEdge (b : Block) (t : BlockId) : Bool :=
  (t != 20 || b.id == 19 || b.id == 22) && (t != 22 || b.id == 20) &&
  (t != 103 || b.id == 102 || b.id == 105) && (t != 105 || b.id == 103)

theorem checked : program.entry.blocks.toList.all
    (fun b => b.term.succs.toList.all (checkedEdge b)) = true := by decide +kernel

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

def Facts (bid : BlockId) (ir : IRState) : Prop :=
  (bid = 20 → ir.vregs 39 = 0) ∧ (bid = 22 → False) ∧
  (bid = 103 → ir.vregs 181 = 0) ∧ (bid = 105 → False)

/-- Exact account-count guards make both generic parser continuation loops
unreachable. This fact is derived from actual IR edges and call results. -/
theorem reached {x : LowerObservation.Input} {specs ixLen f fc depth saved loc ir env}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (reach : Reach program entryCert helperCerts x f fc depth saved loc ir env) :
    depth ≠ 0 ∨ match loc with
      | .block bid => Facts bid ir
      | .stmts _ => True := by
  induction reach with
  | entry => exact Or.inr (by simp [Facts])
  | body => exact Or.inr trivial
  | plain => exact Or.inr trivial
  | syscall => exact Or.inr trivial
  | resume => exact Or.inr trivial
  | callee => exact Or.inl (by omega)
  | @jump f fc d saved bid ir env b fuel post env' tgt args tb previous found run jump target arity ih =>
    by_cases zero : d = 0
    · subst d
      have func : f = program.entry := by
        rcases MachineReach.shape previous with ⟨func, _, _, _, _⟩ | ⟨_, _, helperDepth, _, _, _⟩
        · exact func
        · omega
      subst f
      have edges := List.all_eq_true.mp (List.all_eq_true.mp checked b
        (List.mem_of_find?_eq_some found)) tgt (jump_successor jump)
      rcases ih with nonzero | held
      · exact False.elim (nonzero rfl)
      · apply Or.inr
        refine ⟨?_,?_,?_,?_⟩
        · intro targetId
          subst tgt
          have sourceId : bid = 19 ∨ bid = 22 := by simpa [checkedEdge, found_id found] using edges
          rcases sourceId with rfl | rfl
          · rw [MachineSlotSeeds.actual_three] at found
            cases found
            have result := MachineTrailerSeeds.three layout previous run
            simp only [blockThree, evalIRTerm] at jump
            cases jump
            rw [actual_three] at target
            cases target
            simpa [loopThree, bindBlockParams, bindParallelVals, IRState.setVReg] using result.2.2
          · exact False.elim (held.2.1 rfl)
        · intro targetId
          subst tgt
          have sourceId : bid = 20 := by simpa [checkedEdge, found_id found] using edges
          subst bid
          rw [actual_three] at found
          cases found
          rw [show loopThree.stmts.toList = [] by rfl, evalIRProgStmts_nil] at run
          cases run
          have zero := held.1 rfl
          simp [loopThree, evalIRTerm, CmpOp.evalU64, zero, show Proofs.signExt32 0 = 0 by rfl] at jump
        · intro targetId
          subst tgt
          have sourceId : bid = 102 ∨ bid = 105 := by simpa [checkedEdge, found_id found] using edges
          rcases sourceId with rfl | rfl
          · rw [MachineSlotSeeds.actual_eight] at found
            cases found
            have result := MachineTrailerSeeds.eight layout previous run
            simp only [blockEight, evalIRTerm] at jump
            cases jump
            rw [actual_eight] at target
            cases target
            simpa [loopEight, bindBlockParams, bindParallelVals, IRState.setVReg] using result.2.2
          · exact False.elim (held.2.2.2 rfl)
        · intro targetId
          subst tgt
          have sourceId : bid = 103 := by simpa [checkedEdge, found_id found] using edges
          subst bid
          rw [actual_eight] at found
          cases found
          rw [show loopEight.stmts.toList = [] by rfl, evalIRProgStmts_nil] at run
          cases run
          have zero := held.2.2.1 rfl
          simp [loopEight, evalIRTerm, CmpOp.evalU64, zero, show Proofs.signExt32 0 = 0 by rfl] at jump
    · exact Or.inl zero

end VaultV1.Proofs.MachineNoParserLoops
