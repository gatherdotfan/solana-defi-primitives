import VaultV1.Proofs.MachineSlotReach
open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineExactCount
open ArtifactMachine

def guardThree : Block :=
  {id := 15, stmts := #[.load .b8 27 0 0], term := .brCmpImm .ne 27 3 16 #[] 17 #[]}
def guardEight : Block :=
  {id := 13, stmts := #[.load .b8 165 0 0], term := .brCmpImm .ne 165 8 16 #[] 100 #[]}

theorem actual_three : findBlock? program.entry.blocks.toList 15 = some guardThree := rfl
theorem actual_eight : findBlock? program.entry.blocks.toList 13 = some guardEight := rfl

def checkedEdge (b : Block) (t : BlockId) : Bool :=
  (t != 17 || b.id == 15) && (t != 19 || b.id == 17) &&
  (t != 100 || b.id == 13) && (t != 102 || b.id == 100)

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

private theorem count_read {x : LowerObservation.Input} {specs ixLen f fc saved bid ir env}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (reach : Reach program entryCert helperCerts x f fc 0 saved (.block bid) ir env)
    (parser : MachineParserMemory.parserBlock bid = true) :
    Proofs.loadBytes ir.mem (ir.vregs 0 + Proofs.signExt16 0) .b8 = UInt64.ofNat specs.length := by
  have memory : ir.mem = x.initMem := by
    rcases MachineParserMemory.reached reach with impossible | result
    · exact False.elim (impossible rfl)
    · exact result parser
  have pointer : ir.vregs 0 = x.ptr := by
    rcases MachineInputRegister.reached reach with impossible | result
    · exact False.elim (impossible rfl)
    · exact result
  rw [memory, pointer, show Proofs.signExt16 0 = 0 by rfl, UInt64.add_zero]
  have read := layout.numAccsEq
  rw [svmState_readU64_eq_loadBytes] at read
  exact read

private theorem ofNat_inj_small {n k : Nat} (bound : n < 2 ^ 64) (small : k < 2 ^ 64)
    (eq : UInt64.ofNat n = UInt64.ofNat k) : n = k := by
  have h := congrArg UInt64.toNat eq
  simpa only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt bound, Nat.mod_eq_of_lt small] using h

def Facts (specs : List SerializedAccSpec) (bid : BlockId) (ir : IRState) : Prop :=
  (bid = 17 → specs.length = 3) ∧
  (bid = 19 → specs.length = 3 ∧ ir.vregs 31 = 3) ∧
  (bid = 100 → specs.length = 8) ∧
  (bid = 102 → specs.length = 8 ∧ ir.vregs 168 = 8)

/-- The actual public dispatch permits exactly three or eight accounts; it
also supplies the exact count registers at both outlined cursor chains. -/
theorem reached {x : LowerObservation.Input} {specs ixLen f fc depth saved loc ir env}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (reach : Reach program entryCert helperCerts x f fc depth saved loc ir env) :
    depth ≠ 0 ∨ match loc with
      | .block bid => Facts specs bid ir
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
          have sourceId : bid = 15 := by simpa [checkedEdge, found_id found] using edges
          subst bid
          rw [actual_three] at found
          cases found
          have read := count_read layout previous (by rfl)
          simp only [guardThree, evalIRProgStmts_cons_eq, evalIRStmt, evalIRProgStmts_nil] at run
          cases run
          simp only [guardThree, evalIRTerm, CmpOp.evalU64, IRState.setVReg,
            beq_self_eq_true, ↓reduceIte, read] at jump
          change (if UInt64.ofNat specs.length != 3 then IRTermResult.jump 16 #[] else .jump 17 #[]) = .jump 17 args at jump
          split at jump
          · cases jump
          · rename_i eq
            have countEq : UInt64.ofNat specs.length = 3 := by simpa using eq
            exact ofNat_inj_small layout.lenLt64 (by decide) countEq
        · intro targetId
          subst tgt
          have sourceId : bid = 17 := by simpa [checkedEdge, found_id found] using edges
          subst bid
          have count := held.1 rfl
          rw [MachineParserCount.actual_three] at found
          cases found
          have read := count_read layout previous (by rfl)
          rw [count] at read
          simp only [MachineParserCount.guardThree, evalIRProgStmts_cons_eq, evalIRStmt, evalIRProgStmts_nil] at run
          cases run
          rw [MachineSlotSeeds.actual_three] at target
          cases target
          exact ⟨count, by simpa [bindBlockParams, bindParallelVals, IRState.setVReg, MachineSlotSeeds.blockThree] using read⟩
        · intro targetId
          subst tgt
          have sourceId : bid = 13 := by simpa [checkedEdge, found_id found] using edges
          subst bid
          rw [actual_eight] at found
          cases found
          have read := count_read layout previous (by rfl)
          simp only [guardEight, evalIRProgStmts_cons_eq, evalIRStmt, evalIRProgStmts_nil] at run
          cases run
          simp only [guardEight, evalIRTerm, CmpOp.evalU64, IRState.setVReg,
            beq_self_eq_true, ↓reduceIte, read] at jump
          change (if UInt64.ofNat specs.length != 8 then IRTermResult.jump 16 #[] else .jump 100 #[]) = .jump 100 args at jump
          split at jump
          · cases jump
          · rename_i eq
            have countEq : UInt64.ofNat specs.length = 8 := by simpa using eq
            exact ofNat_inj_small layout.lenLt64 (by decide) countEq
        · intro targetId
          subst tgt
          have sourceId : bid = 100 := by simpa [checkedEdge, found_id found] using edges
          subst bid
          have count := held.2.2.1 rfl
          rw [MachineParserCount.actual_eight] at found
          cases found
          have read := count_read layout previous (by rfl)
          rw [count] at read
          simp only [MachineParserCount.guardEight, evalIRProgStmts_cons_eq, evalIRStmt, evalIRProgStmts_nil] at run
          cases run
          rw [MachineSlotSeeds.actual_eight] at target
          cases target
          exact ⟨count, by simpa [bindBlockParams, bindParallelVals, IRState.setVReg, MachineSlotSeeds.blockEight] using read⟩
    · exact Or.inl zero

end VaultV1.Proofs.MachineExactCount
