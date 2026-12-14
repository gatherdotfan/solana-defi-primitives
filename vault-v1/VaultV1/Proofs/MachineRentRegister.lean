import VaultV1.Proofs.MachineRentRegisterStatic

open LeanSVM LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs
namespace VaultV1.Proofs.MachineRentRegister
open ArtifactMachine MachineRentRegisterStatic

/-- Call results preserve register 2 when the destination differs from 2. -/
theorem return_preserves (ir : IRState) (dst : Option VReg) (value : UInt64)
    (mem : UInt64 → UInt8) (different : dst ≠ some 2) :
    (retState ir dst value mem).vregs 2 = ir.vregs 2 := by
  cases dst with
  | none => rfl
  | some d =>
    have ne : 2 ≠ d := by
      intro eq
      exact different (by simp [eq])
    simp only [retState, IRState.setVReg_ne _ d 2 _ ne, IRState.setMem_vregs]

/-- SSA block parameter binding cannot change an unbound register. -/
private theorem parallel_preserves (st : IRState) (bindings : List (VReg × UInt64))
    (r : VReg) (absent : ∀ pair ∈ bindings, pair.1 ≠ r) :
    (bindParallelVals st bindings).vregs r = st.vregs r := by
  induction bindings generalizing st with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨p, value⟩ := pair
    have ne : r ≠ p := Ne.symm (absent (p, value) (by simp))
    simp only [bindParallelVals]
    rw [ih (st.setVReg p value) (by
      intro pair member
      exact absent pair (List.mem_cons_of_mem _ member))]
    exact IRState.setVReg_ne st p r value ne

private theorem first_mem_zip {α β : Type} (xs : List α) (ys : List β)
    (pair : α × β) (member : pair ∈ xs.zip ys) : pair.1 ∈ xs := by
  induction xs generalizing ys with
  | nil => simp at member
  | cons x rest ih =>
    cases ys with
    | nil => simp at member
    | cons y ys =>
      simp only [List.zip_cons_cons, List.mem_cons] at member
      rcases member with head | tail
      · exact List.mem_cons.mpr (Or.inl (congrArg Prod.fst head))
      · exact List.mem_cons_of_mem _ (ih ys tail)

theorem block_parameters_preserve (st : IRState) (params args : Array VReg)
    (absent : 2 ∉ params.toList) :
    (bindBlockParams params args st).vregs 2 = st.vregs 2 := by
  unfold bindBlockParams
  apply parallel_preserves
  intro pair member same
  have first : pair.1 ∈ params.toList := first_mem_zip _ _ pair member
  exact absent (same ▸ first)

/-- Full IR statement execution preserves register 2 if none of its
statements defines it. This includes successful syscalls, helper returns,
memory writes, and ordinary statements. -/
theorem statements_preserve (p : Program) (sys : IRSyscallSem SvmMeta) (fuel : Nat)
    (ss : List Stmt) (ir post : IRState) (env final : SvmMeta)
    (absent : ∀ s ∈ ss, s.defReg? ≠ some 2)
    (run : evalIRProgBlocks.evalIRProgStmts p sys fuel ss ir env = some (post, final)) :
    post.vregs 2 = ir.vregs 2 := by
  induction ss generalizing ir env with
  | nil =>
    rw [evalIRProgStmts_nil] at run
    cases run
    rfl
  | cons s rest ih =>
    have hs : s.defReg? ≠ some 2 := absent s (List.mem_cons_self ..)
    have tail : ∀ t ∈ rest, t.defReg? ≠ some 2 := by
      intro t ht
      exact absent t (List.mem_cons_of_mem _ ht)
    rw [evalIRProgStmts_cons_eq] at run
    cases s <;> dsimp only at run hs
    all_goals
      repeat' first
        | (split at run)
        | (cases run)
    all_goals first
      | exact (ih _ _ tail run).trans (by rfl)
      | exact (ih _ _ tail run).trans (by
          simp only [Stmt.defReg?, ne_eq, Option.some.injEq] at hs
          simp [IRState.setVReg, Ne.symm hs])
      | exact (ih _ _ tail run).trans (LowerProofs.evalIRStmt_vreg_of_defReg_ne _ _ _ _ hs ‹_›)

/-- Executing the actual first block sets register 2 to its stack address,
regardless of the remaining statements' host effects. -/
theorem first_block_run (b : Block) (found : findBlock? program.entry.blocks.toList 0 = some b)
    (fuel : Nat) (ir post : IRState) (env final : SvmMeta)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
      b.stmts.toList ir env = some (post, final)) :
    post.vregs 2 = ir.stackPtr + LeanSVM.Compiler.Proofs.signExt16 (-448) := by
  obtain ⟨rest, statements, absent⟩ := found_zero_statements b found
  rw [statements, evalIRProgStmts_cons_eq] at run
  have preserved := statements_preserve program solanaSyscallSem fuel rest
    (ir.setVReg 2 (ir.stackPtr + LeanSVM.Compiler.Proofs.signExt16 (-448))) post env final absent
  have effect : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel rest
      (ir.setVReg 2 (ir.stackPtr + LeanSVM.Compiler.Proofs.signExt16 (-448))) env = some (post, final) := by
    simpa only [evalIRStmt] using run
  exact (preserved effect).trans (IRState.setVReg_same ..)

end VaultV1.Proofs.MachineRentRegister
