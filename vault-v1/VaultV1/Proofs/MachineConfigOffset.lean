import VaultV1.Proofs.MachineU16Access
open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineConfigOffset
open ArtifactMachine

def active (bid : BlockId) : Bool :=
  [185,254,256,257,259,261,264,266,268,270,271,274,275,278,279,282,284,286,288,290,292,
   294,296,298,300,302,304,305,306,307,308,309,311,312,313,314,315,316,318,320].contains bid

def choiceA : Block := {id := 251, stmts := #[.constImm 447 127], term := .jmp 185 #[447]}
def choiceB : Block := {id := 252, stmts := #[.constImm 448 95], term := .jmp 185 #[448]}
def choiceJoin : Block :=
  { id := 185, params := #[340],
    stmts := #[.binImm .add64 450 340 5, .binImm .add64 451 340 104],
    term := .brCmp .ugt 451 418 326 #[192] 254 #[]}

theorem actual_a : findBlock? program.entry.blocks.toList 251 = some choiceA := rfl
theorem actual_b : findBlock? program.entry.blocks.toList 252 = some choiceB := rfl
theorem actual_join : findBlock? program.entry.blocks.toList 185 = some choiceJoin := rfl

def checkBlock (b : Block) : Bool :=
  b.stmts.toList.all (fun s => s.defReg? != some 340) &&
  (b.id == 185 || !b.params.contains 340) &&
  b.term.succs.toList.all (fun t =>
    (t != 185 || b.id == 251 || b.id == 252) && (t == 185 || !active t || active b.id))

theorem checked : program.entry.blocks.toList.all checkBlock = true := by decide +kernel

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

private theorem no_definition (b : Block) (member : b ∈ program.entry.blocks.toList)
    (s : Stmt) (statement : s ∈ b.stmts.toList) : s.defReg? ≠ some 340 := by
  have all := List.all_eq_true.mp checked b member
  have nd := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp all).1).1 s statement
  simpa using nd

def Holds (depth : Nat) (loc : Location) (ir : IRState) : Prop := depth ≠ 0 ∨ match loc with
  | .block bid => active bid = true → (ir.vregs 340).toNat ≤ 127
  | .stmts ss => ∃ b ∈ program.entry.blocks.toList, ∃ pre,
      b.stmts.toList = pre ++ ss ∧ (active b.id = true → (ir.vregs 340).toNat ≤ 127)

private theorem step {d s rest ir post}
    (held : Holds d (.stmts (s :: rest)) ir)
    (effect : s.defReg? ≠ some 340 → post.vregs 340 = ir.vregs 340) :
    Holds d (.stmts rest) post := by
  rcases held with nonzero | ⟨b, member, pre, equation, state⟩
  · exact Or.inl nonzero
  · refine Or.inr ⟨b, member, pre ++ [s], ?_, ?_⟩
    · simpa only [List.append_assoc, List.singleton_append] using equation
    · have statement : s ∈ b.stmts.toList := by rw [equation]; simp
      rw [effect (no_definition b member s statement)]
      exact state

private theorem returned (ir : IRState) (dst : Option VReg) (value : UInt64)
    (mem : UInt64 → UInt8) (different : dst ≠ some 340) :
    (retState ir dst value mem).vregs 340 = ir.vregs 340 := by
  cases dst with
  | none => rfl
  | some d =>
    have ne : 340 ≠ d := by intro eq; exact different (by simp [eq])
    simp only [retState, IRState.setVReg_ne _ d 340 _ ne, IRState.setMem_vregs]

/-- The actual two predecessor blocks put 95 or 127 into the configuration
phi register. Every reached later configuration path retains its bound. -/
theorem reached {x : LowerObservation.Input} {f fc depth saved loc ir env}
    (reach : Reach program entryCert helperCerts x f fc depth saved loc ir env) :
    Holds depth loc ir := by
  induction reach with
  | entry => exact Or.inr (by simp [active])
  | @body f fc d saved bid ir env b previous found ih =>
    by_cases zero : d = 0
    · have func : f = program.entry := by
        rcases MachineReach.shape previous with ⟨func, _, _, _, _⟩ | ⟨_, _, helperDepth, _, _, _⟩
        · exact func
        · omega
      subst f
      rcases ih with nonzero | held
      · exact False.elim (nonzero zero)
      · refine Or.inr ⟨b, List.mem_of_find?_eq_some found, [], by simp, ?_⟩
        simpa only [found_id found] using held
    · exact Or.inl zero
  | @plain f fc d saved s rest ir env post previous run ih =>
    exact step ih (fun absent => evalIRStmt_vreg_of_defReg_ne _ _ _ _ absent run)
  | @syscall f fc d saved dst sym args rest ir env rv mem' env' previous run ih =>
    exact step ih (fun absent => returned ir dst rv mem' absent)
  | callee => exact Or.inl (by omega)
  | @resume f fc d saved dst name args rest ir env hf fuel rv mem' env' previous found arity run ih =>
    exact step ih (fun absent => returned ir dst rv mem' absent)
  | @jump f fc d saved bid ir env b fuel post env' tgt args tb previous found run jump target arity ih =>
    by_cases zero : d = 0
    · subst d
      have func : f = program.entry := by
        rcases MachineReach.shape previous with ⟨func, _, _, _, _⟩ | ⟨_, _, helperDepth, _, _, _⟩
        · exact func
        · omega
      subst f
      rcases ih with nonzero | held
      · exact False.elim (nonzero rfl)
      · apply Or.inr
        intro relevant
        have sourceCheck := List.all_eq_true.mp checked b (List.mem_of_find?_eq_some found)
        have edges := List.all_eq_true.mp (Bool.and_eq_true_iff.mp sourceCheck).2 tgt (jump_successor jump)
        by_cases isJoin : tgt = 185
        · subst tgt
          have source : bid = 251 ∨ bid = 252 := by
            simpa [found_id found] using (Bool.and_eq_true_iff.mp edges).1
          rw [actual_join] at target
          cases target
          rcases source with rfl | rfl
          · rw [actual_a] at found
            cases found
            simp only [choiceA, evalIRProgStmts_cons_eq, evalIRStmt, evalIRProgStmts_nil] at run
            cases run
            simp only [choiceA, evalIRTerm, IRTermResult.jump.injEq] at jump
            obtain ⟨_, rfl⟩ := jump
            change (127 : UInt64).toNat ≤ 127
            decide
          · rw [actual_b] at found
            cases found
            simp only [choiceB, evalIRProgStmts_cons_eq, evalIRStmt, evalIRProgStmts_nil] at run
            cases run
            simp only [choiceB, evalIRTerm, IRTermResult.jump.injEq] at jump
            obtain ⟨_, rfl⟩ := jump
            change (95 : UInt64).toNat ≤ 127
            decide
        · have sourceActive : active bid = true := by
            simpa [isJoin, relevant, found_id found] using (Bool.and_eq_true_iff.mp edges).2
          have unchanged := MachineFirstAccount.statements_keep_register program solanaSyscallSem fuel
            b.stmts.toList ir post env env' 340
            (no_definition b (List.mem_of_find?_eq_some found)) run
          have targetCheck := List.all_eq_true.mp checked tb (List.mem_of_find?_eq_some target)
          have noParameter : 340 ∉ tb.params.toList := by
            have empty := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp targetCheck).1).2
            have different : (tb.id == 185) = false := by simp [found_id target, isJoin]
            rw [different] at empty
            intro member
            have contains : tb.params.contains 340 = true := by simpa using List.contains_iff_mem.mpr member
            rw [contains] at empty
            cases empty
          rw [MachineRegisterFacts.parameters_preserve post tb.params args 340 noParameter, unchanged]
          exact held sourceActive
    · exact Or.inl zero

end VaultV1.Proofs.MachineConfigOffset
