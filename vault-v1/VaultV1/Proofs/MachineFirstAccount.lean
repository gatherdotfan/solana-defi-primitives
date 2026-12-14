import VaultV1.Proofs.MachineParserMemory
open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineFirstAccount
open ArtifactMachine MachineCursorInvariant

theorem statements_keep_register (p : Program) (sys : IRSyscallSem SvmMeta) (fuel : Nat)
    (ss : List Stmt) (ir post : IRState) (env final : SvmMeta) (r : VReg)
    (absent : ∀ s ∈ ss, s.defReg? ≠ some r)
    (run : evalIRProgBlocks.evalIRProgStmts p sys fuel ss ir env = some (post, final)) :
    post.vregs r = ir.vregs r := by
  induction ss generalizing ir env with
  | nil => rw [evalIRProgStmts_nil] at run; cases run; rfl
  | cons s rest ih =>
    have hs : s.defReg? ≠ some r := absent s (List.mem_cons_self ..)
    have tail : ∀ t ∈ rest, t.defReg? ≠ some r := fun t ht => absent t (List.mem_cons_of_mem _ ht)
    rw [evalIRProgStmts_cons_eq] at run
    cases s <;> dsimp only at run hs
    all_goals repeat' first | (split at run) | (cases run)
    all_goals first
      | exact (ih _ _ tail run).trans (by rfl)
      | exact (ih _ _ tail run).trans (by
          simp only [Stmt.defReg?, ne_eq, Option.some.injEq] at hs
          simp [IRState.setVReg, Ne.symm hs])
      | exact (ih _ _ tail run).trans (LowerProofs.evalIRStmt_vreg_of_defReg_ne _ _ _ _ hs ‹_›)

/-- The first-account register is defined once in the actual initial block,
never rebound by SSA parameters, and never overwritten by later statements. -/
theorem checked : program.entry.blocks.toList.all (fun b =>
    !b.params.contains 5 && (b.id == 0 || b.stmts.toList.all (fun s => s.defReg? != some 5))) = true := by
  decide +kernel

private theorem found_id {blocks : List Block} {bid : BlockId} {b : Block}
    (found : findBlock? blocks bid = some b) : b.id = bid := by
  have filtered : (b.id == bid) = true :=
    List.find?_some (p := fun block : Block => block.id == bid) found
  simpa using filtered

private theorem zero_result {fuel ir post env final}
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
      blockZero.stmts.toList ir env = some (post, final)) : post.vregs 5 = ir.vregs 0 + 8 := by
  simp only [blockZero, evalIRProgStmts_cons_eq, evalIRStmt, evalIRProgStmts_nil] at run
  cases run
  rfl

/-- The actual original first-account pointer survives every reached entry
block after initialization, even if later native calls alter account data. -/
theorem reached {x : LowerObservation.Input} {f fc depth saved loc ir env}
    (reach : Reach program entryCert helperCerts x f fc depth saved loc ir env) :
    depth ≠ 0 ∨ match loc with
      | .block bid => bid = 0 ∨ ir.vregs 5 = accPtr x.ptr [] 0
      | .stmts _ => True := by
  induction reach with
  | entry => exact Or.inr (Or.inl rfl)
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
      have postValue : post.vregs 5 = accPtr x.ptr [] 0 := by
        by_cases initial : bid = 0
        · subst bid
          rw [actual_zero] at found
          cases found
          have input : ir.vregs 0 = x.ptr := by
            rcases MachineInputRegister.reached previous with impossible | result
            · exact False.elim (impossible zero)
            · exact result
          rw [zero_result run, input]
          exact (SourceLayout.first_account x.ptr []).symm
        · rcases ih with nonzero | initialOrValue
          · exact False.elim (nonzero zero)
          · rcases initialOrValue with initial' | value
            · exact False.elim (initial initial')
            · have check := List.all_eq_true.mp checked b (List.mem_of_find?_eq_some found)
              have noDefs := (Bool.and_eq_true_iff.mp check).2
              have idNe : b.id ≠ 0 := by simpa only [found_id found] using initial
              have guard : (b.id == 0) = false := by simp [idNe]
              simp only [guard, Bool.false_or] at noDefs
              exact (statements_keep_register program solanaSyscallSem fuel b.stmts.toList ir post env env' 5
                (by intro s hs; simpa using List.all_eq_true.mp noDefs s hs) run).trans value
      have params := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked tb
        (List.mem_of_find?_eq_some target))).1
      have absent : 5 ∉ tb.params.toList := by
        intro member
        have yes := List.contains_iff_mem.mpr member
        simp only [Array.contains_toList] at yes
        rw [yes] at params
        cases params
      exact Or.inr (Or.inr ((MachineRegisterFacts.parameters_preserve post tb.params args 5 absent).trans postValue))
    · exact Or.inl zero

/-- Original serialized slot zero, with no assumed register-value premise. -/
theorem reached_first {x : LowerObservation.Input} {f fc saved bid ir env}
    (reach : Reach program entryCert helperCerts x f fc 0 saved (.block bid) ir env)
    (afterInitial : bid ≠ 0) (specs : List SerializedAccSpec) :
    ir.vregs 5 = accPtr x.ptr specs 0 := by
  rcases reached reach with impossible | zero | value
  · exact False.elim (impossible rfl)
  · exact False.elim (afterInitial zero)
  · simpa only [SourceLayout.first_account] using value

end VaultV1.Proofs.MachineFirstAccount
