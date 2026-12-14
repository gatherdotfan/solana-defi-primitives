import VaultV1.Proofs.MachineRegisterFacts
import VaultV1.Proofs.MachineDynamicAccess
open LeanSVM LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineInputRegister
open ArtifactMachine MachineRegisterFacts

/-- The actual entry never overwrites its original input register, including
through SSA block arguments and call/syscall destinations. -/
theorem checked : program.entry.blocks.toList.all (fun b =>
    !b.params.contains 0 && b.stmts.toList.all (fun s => s.defReg? != some 0)) = true := by
  decide +kernel

theorem initial (x : LowerObservation.Input) :
    (initFuncIRState program.entry [x.ptr] x.initMem x.initStackSp x.rodataBase program.rodata).vregs 0 = x.ptr := by
  have params : program.entry.params = #[0] := by decide +kernel
  simp [initFuncIRState, params, bindParallelVals, IRState.setVReg]

private theorem return_preserves (ir : IRState) (dst : Option VReg) (value : UInt64)
    (mem : UInt64 → UInt8) (different : dst ≠ some 0) :
    (retState ir dst value mem).vregs 0 = ir.vregs 0 := by
  cases dst with
  | none => rfl
  | some d =>
    have ne : 0 ≠ d := by intro eq; exact different (by simp [eq])
    simp only [retState, IRState.setVReg_ne _ d 0 _ ne, IRState.setMem_vregs]

private theorem statements_preserve (p : Program) (sys : IRSyscallSem SvmMeta) (fuel : Nat)
    (ss : List Stmt) (ir post : IRState) (env final : SvmMeta)
    (absent : ∀ s ∈ ss, s.defReg? ≠ some 0)
    (run : evalIRProgBlocks.evalIRProgStmts p sys fuel ss ir env = some (post, final)) :
    post.vregs 0 = ir.vregs 0 := by
  induction ss generalizing ir env with
  | nil => rw [evalIRProgStmts_nil] at run; cases run; rfl
  | cons s rest ih =>
    have hs : s.defReg? ≠ some 0 := absent s (List.mem_cons_self ..)
    have tail : ∀ t ∈ rest, t.defReg? ≠ some 0 := fun t ht => absent t (List.mem_cons_of_mem _ ht)
    rw [evalIRProgStmts_cons_eq] at run
    cases s <;> dsimp only at run hs
    all_goals repeat' first | (split at run) | (cases run)
    all_goals first
      | exact (ih _ _ tail run).trans (by rfl)
      | exact (ih _ _ tail run).trans (by
          simp only [Stmt.defReg?, ne_eq, Option.some.injEq] at hs
          simp [IRState.setVReg, Ne.symm hs])
      | exact (ih _ _ tail run).trans (LowerProofs.evalIRStmt_vreg_of_defReg_ne _ _ _ _ hs ‹_›)

private theorem entry_function {x f fc depth saved loc ir env}
    (reach : Reach program entryCert helperCerts x f fc depth saved loc ir env)
    (zero : depth = 0) : f = program.entry := by
  rcases MachineReach.shape reach with ⟨func, _, _, _, _⟩ | ⟨_, _, helperDepth, _, _, _⟩
  · exact func
  · omega

private theorem block_absent (b : Block) (member : b ∈ program.entry.blocks.toList) :
    0 ∉ b.params.toList ∧ ∀ s ∈ b.stmts.toList, s.defReg? ≠ some 0 := by
  have checkedBlock := List.all_eq_true.mp checked b member
  obtain ⟨params, stmts⟩ := Bool.and_eq_true_iff.mp checkedBlock
  constructor
  · intro member
    have contains := List.contains_iff_mem.mpr member
    simp only [Array.contains_toList] at contains
    rw [contains] at params
    cases params
  · intro s member
    have h := List.all_eq_true.mp stmts s member
    simpa using h

private theorem statement_absent {x f fc saved ir env s rest}
    (reach : Reach program entryCert helperCerts x f fc 0 saved (.stmts (s :: rest)) ir env) :
    s.defReg? ≠ some 0 := by
  obtain ⟨b, member, pre, equation⟩ := MachineSyscallInventory.reached_origin reach
  rw [entry_function reach rfl] at member
  apply (block_absent b member).2 s
  rw [equation]; simp

/-- The original authenticated input pointer survives every actual reached
entry operation; helper-local register files are deliberately excluded. -/
theorem reached {x f fc depth saved loc ir env}
    (reach : Reach program entryCert helperCerts x f fc depth saved loc ir env) :
    depth ≠ 0 ∨ ir.vregs 0 = x.ptr := by
  induction reach with
  | entry => exact Or.inr (initial x)
  | body _ _ ih => exact ih
  | @plain f fc d saved s rest ir env post previous run ih =>
    rcases ih with nonzero | value
    · exact Or.inl nonzero
    · by_cases zero : d = 0
      · subst d
        exact Or.inr ((evalIRStmt_vreg_of_defReg_ne s ir post 0 (statement_absent previous) run).trans value)
      · exact Or.inl zero
  | @syscall f fc d saved dst sym args rest ir env rv mem' env' previous run ih =>
    rcases ih with nonzero | value
    · exact Or.inl nonzero
    · by_cases zero : d = 0
      · subst d
        have absent : dst ≠ some 0 := statement_absent previous
        exact Or.inr ((return_preserves ir dst rv mem' absent).trans value)
      · exact Or.inl zero
  | callee => exact Or.inl (by omega)
  | @resume f fc d saved dst name args rest ir env hf fuel rv mem' env' previous found arity run ih =>
    rcases ih with nonzero | value
    · exact Or.inl nonzero
    · by_cases zero : d = 0
      · subst d
        have absent : dst ≠ some 0 := statement_absent previous
        exact Or.inr ((return_preserves ir dst rv mem' absent).trans value)
      · exact Or.inl zero
  | @jump f fc d saved bid ir env b fuel post env' tgt args tb previous found run jump target arity ih =>
    rcases ih with nonzero | value
    · exact Or.inl nonzero
    · by_cases zero : d = 0
      · subst d
        have func := entry_function previous rfl
        subst f
        have before := statements_preserve program solanaSyscallSem fuel b.stmts.toList ir post env env'
          (block_absent b (List.mem_of_find?_eq_some found)).2 run
        have params := (block_absent tb (List.mem_of_find?_eq_some target)).1
        exact Or.inr ((parameters_preserve post tb.params args 0 params).trans (before.trans value))
      · exact Or.inl zero

end VaultV1.Proofs.MachineInputRegister
