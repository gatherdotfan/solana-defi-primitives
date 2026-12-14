import VaultV1.Proofs.MachineParserCount
open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineCursorChain
open ArtifactMachine

/-- The production statement evaluator composes across finite statement lists,
including real helper calls and native syscalls at the same fuel. -/
theorem eval_append (p : Program) (sys : IRSyscallSem SvmMeta) (fuel : Nat)
    (xs ys : List Stmt) (ir : IRState) (env : SvmMeta) :
    evalIRProgBlocks.evalIRProgStmts p sys fuel (xs ++ ys) ir env =
      match evalIRProgBlocks.evalIRProgStmts p sys fuel xs ir env with
      | none => none
      | some (post, final) => evalIRProgBlocks.evalIRProgStmts p sys fuel ys post final := by
  induction xs generalizing ir env with
  | nil => simp only [List.nil_append, evalIRProgStmts_nil]
  | cons s rest ih =>
    simp only [List.cons_append, evalIRProgStmts_cons_eq]
    cases s <;> dsimp only
    all_goals simp only [ih]
    all_goals repeat' first | rfl | split
    all_goals simp_all

def chain : VReg → List VReg → List Stmt
  | _, [] => []
  | source, dst :: rest => .call (some dst) "fn_0_" #[source] :: chain dst rest

def chainState (input : Ptr) (specs : List SerializedAccSpec) : Nat → List VReg → IRState → IRState
  | _, [], ir => ir
  | i, dst :: rest, ir => chainState input specs (i + 1) rest (ir.setVReg dst (accPtr input specs (i + 1)))

/-- Exact execution of each authenticated cursor chain. Every intermediate
pointer is derived from real helper execution and the original serialization;
no successful-parser or desired post-register premise is required. -/
theorem executes (destinations : List VReg) (source : VReg) (fuel : Nat)
    (input : Ptr) (specs : List SerializedAccSpec) (ixLen : UInt64) (i : Nat)
    (ir post : IRState) (env final : SvmMeta)
    (layout : ValidSerializedInput ({mem := ir.mem} : SvmState) input specs ixLen)
    (bound : i + destinations.length ≤ specs.length)
    (cursor : ir.vregs source = accPtr input specs i)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
      (chain source destinations) ir env = some (post, final)) :
    post = chainState input specs i destinations ir ∧ final = env := by
  induction destinations generalizing source i ir env with
  | nil => rw [chain, evalIRProgStmts_nil] at run; cases run; exact ⟨rfl,rfl⟩
  | cons dst rest ih =>
    have expanded : chain source (dst :: rest) =
        [.call (some dst) "fn_0_" #[source]] ++ chain dst rest := rfl
    rw [expanded, eval_append] at run
    split at run
    · cases run
    · rename_i mid host headRun
      have head := MachineCursorCall.statement fuel ir mid env host dst source input specs ixLen i
        layout (by simp only [List.length_cons] at bound; omega) cursor headRun
      obtain ⟨rfl,rfl⟩ := head
      have nextLayout : ValidSerializedInput
          ({mem := (ir.setVReg dst (accPtr input specs (i + 1))).mem} : SvmState) input specs ixLen := layout
      have nextCursor : (ir.setVReg dst (accPtr input specs (i + 1))).vregs dst = accPtr input specs (i + 1) := by simp
      exact ih dst (i + 1) _ _ nextLayout (by simp only [List.length_cons] at bound; omega) nextCursor run

end VaultV1.Proofs.MachineCursorChain
