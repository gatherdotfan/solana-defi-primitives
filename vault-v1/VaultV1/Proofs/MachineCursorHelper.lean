import VaultV1.Proofs.MachineInputAccess
import VaultV1.Proofs.SourceLayout
open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineCursorHelper
open ArtifactMachine

/-- The actual outlined cursor helper, named separately to keep symbolic
execution from unfolding the entire optimized entry program. -/
def cursorFunction : Func :=
{ name := "LeanSVM.AccountView.nextCursor",
  labelPrefix := "fn_0_",
  isEntry := false,
  params := #[0],
  blocks := #[{ id := 0,
                params := #[],
                stmts := #[LeanSVM.Compiler.Stmt.load (LeanSVM.SBPF.MemSize.b1) 1 0 0],
                term := LeanSVM.Compiler.Term.brCmpImm (LeanSVM.Compiler.CmpOp.ne) 1 255 1 #[] 2 #[] },
              { id := 1,
                params := #[],
                stmts := #[LeanSVM.Compiler.Stmt.binImm (LeanSVM.Compiler.BinOp.add64) 5 0 8],
                term := LeanSVM.Compiler.Term.ret 5 },
              { id := 2,
                params := #[],
                stmts := #[LeanSVM.Compiler.Stmt.load (LeanSVM.SBPF.MemSize.b8) 8 0 80,
                           LeanSVM.Compiler.Stmt.binImm (LeanSVM.Compiler.BinOp.add64) 10 8 10343,
                           LeanSVM.Compiler.Stmt.binImm (LeanSVM.Compiler.BinOp.and64) 12 10 (-8),
                           LeanSVM.Compiler.Stmt.binOp (LeanSVM.Compiler.BinOp.add64) 13 0 12],
                term := LeanSVM.Compiler.Term.ret 13 }],
  stackAllocBytes := 0,
  nextVReg := 14 }

theorem actual_helper : findHelper? program.helpers.toList "fn_0_" = some cursorFunction := rfl

theorem execute_two (fuel : Nat) (ir : IRState) (env : SvmMeta) :
    evalIRProgBlocks program solanaSyscallSem cursorFunction (fuel + 2) 0 ir env =
      .halted (SourceHelpers.nextCursorValue ir.mem (ir.vregs 0)) ir.mem env := by
  have tag : (ir.mem (ir.vregs 0)).toUInt64 = 255 ↔ ir.mem (ir.vregs 0) = 255 := by
    constructor
    · intro eq
      have n := congrArg UInt64.toNat eq
      simp only [UInt8.toNat_toUInt64, UInt64.reduceToNat] at n
      exact UInt8.toNat_inj.mp n
    · intro eq; rw [eq]; rfl
  by_cases full : ir.mem (ir.vregs 0) = 255
  all_goals
    simp [evalIRProgBlocks, cursorFunction, findBlock?, evalIRProgStmts_cons_eq,
      evalIRProgStmts_nil, evalIRStmt, evalIRTerm, CmpOp.evalU64, Proofs.evalBinOp,
      bindBlockParams, bindParallelVals, IRState.setVReg, SourceHelpers.nextCursorValue,
      Proofs.loadBytes, full, tag, show Proofs.signExt16 0 = 0 by rfl,
      show Proofs.signExt16 80 = 80 by rfl, show Proofs.signExt32 255 = 255 by rfl,
      show Proofs.signExt32 8 = 8 by rfl, show Proofs.signExt32 10343 = 10343 by rfl,
      show Proofs.signExt32 (-8) = 18446744073709551608 by rfl]
  all_goals rfl

private theorem execute_one (ir : IRState) (env : SvmMeta) :
    evalIRProgBlocks program solanaSyscallSem cursorFunction 1 0 ir env = .stuck := by
  by_cases tag : Proofs.loadBytes ir.mem (ir.vregs 0 + Proofs.signExt16 0) .b1 = Proofs.signExt32 255
  all_goals simp [evalIRProgBlocks, cursorFunction, findBlock?, evalIRProgStmts_cons_eq,
    evalIRProgStmts_nil, evalIRStmt, evalIRTerm, CmpOp.evalU64, IRState.setVReg, tag]

/-- Every actual successful optimized helper execution returns the real cursor
calculation, with unchanged memory and host metadata; insufficient fuel cannot
produce a fabricated successful return. -/
theorem returns (fuel : Nat) (ir : IRState) (env : SvmMeta) (value : UInt64)
    (mem : UInt64 → UInt8) (final : SvmMeta)
    (run : evalIRProgBlocks program solanaSyscallSem cursorFunction fuel 0 ir env = .halted value mem final) :
    value = SourceHelpers.nextCursorValue ir.mem (ir.vregs 0) ∧ mem = ir.mem ∧ final = env := by
  cases fuel with
  | zero => simp [evalIRProgBlocks] at run
  | succ fuel =>
    cases fuel with
    | zero => rw [execute_one] at run; cases run
    | succ fuel =>
      rw [execute_two] at run
      cases run
      exact ⟨rfl, rfl, rfl⟩

/-- The actual optimized helper advances to the next canonical serialized slot.
The pointer and current memory are authenticated by the layout; the result is
not assumed from the name of the helper or a static register definition. -/
theorem serialized_return (fuel : Nat) (ir : IRState) (env : SvmMeta)
    (input : Ptr) (specs : List SerializedAccSpec) (ixLen : UInt64) (i : Nat)
    (layout : ValidSerializedInput ({mem := ir.mem} : SvmState) input specs ixLen)
    (inside : i < specs.length) (cursor : ir.vregs 0 = accPtr input specs i)
    (value : UInt64) (mem : UInt64 → UInt8) (final : SvmMeta)
    (run : evalIRProgBlocks program solanaSyscallSem cursorFunction fuel 0 ir env = .halted value mem final) :
    value = accPtr input specs (i + 1) ∧ mem = ir.mem ∧ final = env := by
  obtain ⟨valueEq, memory, host⟩ := returns fuel ir env value mem final run
  rw [cursor, SourceLayout.next_cursor layout inside] at valueEq
  exact ⟨valueEq, memory, host⟩

end VaultV1.Proofs.MachineCursorHelper
