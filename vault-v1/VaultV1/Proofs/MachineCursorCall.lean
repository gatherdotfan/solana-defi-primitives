import VaultV1.Proofs.MachineSerializedBounds
open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineCursorCall
open ArtifactMachine MachineCursorHelper

/-- A real optimized helper call returns the canonical next slot and leaves the
caller's memory and metadata unchanged. Only the designated result register is
replaced. -/
theorem statement (fuel : Nat) (ir post : IRState) (env final : SvmMeta)
    (dst arg : VReg) (input : Ptr) (specs : List SerializedAccSpec) (ixLen : UInt64) (i : Nat)
    (layout : ValidSerializedInput ({mem := ir.mem} : SvmState) input specs ixLen)
    (inside : i < specs.length) (cursor : ir.vregs arg = accPtr input specs i)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
      [.call (some dst) "fn_0_" #[arg]] ir env = some (post, final)) :
    post = ir.setVReg dst (accPtr input specs (i + 1)) ∧ final = env := by
  rw [evalIRProgStmts_cons_eq] at run
  dsimp only at run
  rw [actual_helper] at run
  simp only [show (#[arg].size == cursorFunction.params.size) = true by rfl, ↓reduceIte] at run
  split at run
  · cases run
  · rename_i value mem final' helperRun
    have result := returns fuel
      (initFuncIRState cursorFunction ([arg].map ir.vregs) ir.mem (ir.stackPtr + 4096)
        ir.rodataBase ir.rodataBytes) env value mem final' helperRun
    have ptr : (initFuncIRState cursorFunction ([arg].map ir.vregs) ir.mem
        (ir.stackPtr + 4096) ir.rodataBase ir.rodataBytes).vregs 0 = accPtr input specs i := by
      simpa [initFuncIRState, cursorFunction, bindParallelVals, IRState.setVReg] using cursor
    rw [ptr] at result
    have next := SourceLayout.next_cursor layout inside
    change SourceHelpers.nextCursorValue ir.mem (accPtr input specs i) = _ at next
    change value = SourceHelpers.nextCursorValue ir.mem (accPtr input specs i) ∧ mem = ir.mem ∧ final' = env at result
    rw [next] at result
    obtain ⟨rfl, rfl, rfl⟩ := result
    rw [evalIRProgStmts_nil] at run
    cases run
    exact ⟨rfl, rfl⟩

/-- The actual loop bodies in both optimized parser traversals. -/
def loopBody (cursor remaining result decrement : VReg) : List Stmt :=
  [.call (some result) "fn_0_" #[cursor], .binImm .add64 decrement remaining (-1)]

private theorem decrement_nat (n : Nat) (positive : 0 < n) :
    UInt64.ofNat n + 18446744073709551615 = UInt64.ofNat (n - 1) := by
  have sub := UInt64.ofNat_sub (a := n) (b := 1) (by omega)
  change UInt64.ofNat (n - 1) = UInt64.ofNat n - 1 at sub
  simpa only [UInt64.sub_eq_add_neg, show -(1 : UInt64) = 18446744073709551615 by rfl] using sub.symm

/-- An actual completed loop body advances the serialized cursor and decreases
the authenticated remaining count by exactly one. -/
theorem body (fuel : Nat) (ir post : IRState) (env final : SvmMeta)
    (cursor remaining result decrement : VReg)
    (different : remaining ≠ result)
    (input : Ptr) (specs : List SerializedAccSpec) (ixLen : UInt64) (i : Nat)
    (layout : ValidSerializedInput ({mem := ir.mem} : SvmState) input specs ixLen)
    (inside : i < specs.length) (ptr : ir.vregs cursor = accPtr input specs i)
    (count : ir.vregs remaining = UInt64.ofNat (specs.length - i))
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
      (loopBody cursor remaining result decrement) ir env = some (post, final)) :
    post = (ir.setVReg result (accPtr input specs (i + 1))).setVReg decrement
      (UInt64.ofNat (specs.length - (i + 1))) ∧ final = env := by
  unfold loopBody at run
  rw [evalIRProgStmts_cons_eq] at run
  dsimp only at run
  rw [actual_helper] at run
  simp only [show (#[cursor].size == cursorFunction.params.size) = true by rfl, ↓reduceIte] at run
  split at run
  · cases run
  · rename_i value mem final' helperRun
    have resultEq := returns fuel
      (initFuncIRState cursorFunction ([cursor].map ir.vregs) ir.mem (ir.stackPtr + 4096)
        ir.rodataBase ir.rodataBytes) env value mem final' helperRun
    have valuePtr : (initFuncIRState cursorFunction ([cursor].map ir.vregs) ir.mem
        (ir.stackPtr + 4096) ir.rodataBase ir.rodataBytes).vregs 0 = accPtr input specs i := by
      simpa [initFuncIRState, cursorFunction, bindParallelVals, IRState.setVReg] using ptr
    rw [valuePtr] at resultEq
    have next := SourceLayout.next_cursor layout inside
    change SourceHelpers.nextCursorValue ir.mem (accPtr input specs i) = _ at next
    change value = SourceHelpers.nextCursorValue ir.mem (accPtr input specs i) ∧ mem = ir.mem ∧ final' = env at resultEq
    rw [next] at resultEq
    obtain ⟨rfl, rfl, rfl⟩ := resultEq
    simp only [evalIRProgStmts_cons_eq, evalIRStmt, evalIRProgStmts_nil] at run
    have remainingEq : (ir.setMem ir.mem |>.setVReg result (accPtr input specs (i + 1))).vregs remaining =
        UInt64.ofNat (specs.length - i) := by
      simpa [IRState.setVReg, different, IRState.setMem] using count
    rw [remainingEq] at run
    have dec := decrement_nat (specs.length - i) (by omega)
    have natDec : specs.length - i - 1 = specs.length - (i + 1) := by omega
    change some ((ir.setMem ir.mem |>.setVReg result (accPtr input specs (i + 1))).setVReg decrement
      (UInt64.ofNat (specs.length - i) + 18446744073709551615), _) = some (post, final) at run
    rw [dec, natDec] at run
    cases run
    exact ⟨rfl, rfl⟩

end VaultV1.Proofs.MachineCursorCall
