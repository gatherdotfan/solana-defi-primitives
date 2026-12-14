import VaultV1.Proofs.MachineKeyCallInventory
import LeanSVM.Compiler.LowerNarrowMask

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineKeyWorkspaceFacts
open ArtifactMachine

def known (ir : IRState) : Prop :=
  ir.vregs 565 = ir.stackPtr + Proofs.signExt16 (-52)

def seed : Stmt := .stackAddr 565 (-52)

def transfer (held : Bool) (s : Stmt) : Bool :=
  if s = seed then true else if s.defReg? = some 565 then false else held

def blockTransfer (held : Bool) (ss : List Stmt) : Bool :=
  ss.foldl transfer held

theorem plain_sound {ir post : IRState} {s : Stmt} {held : Bool}
    (before : held = true → known ir)
    (run : evalIRStmt s ir = some post) :
    transfer held s = true → known post := by
  intro selected
  by_cases isSeed : s = seed
  · subst s
    simp only [seed, evalIRStmt, Option.some.injEq] at run
    subst post
    simp [known, IRState.setVReg_same]
  · have notSeed : s ≠ seed := isSeed
    by_cases defines : s.defReg? = some 565
    · simp [transfer, notSeed, defines] at selected
    · have unchanged := evalIRStmt_vreg_of_defReg_ne s ir post 565 defines run
      have stack := LeanSVM.Compiler.LowerNarrowMask.evalIRStmt_stackPtr_eq s ir post run
      simp [transfer, notSeed, defines] at selected
      rw [known, unchanged, stack]
      exact before selected

theorem returned_sound {ir : IRState} {held : Bool} {s : Stmt}
    (dst : Option VReg) (value : UInt64) (mem : UInt64 → UInt8)
    (definition : s.defReg? = dst) (different : s ≠ seed)
    (before : held = true → known ir) :
    transfer held s = true → known (retState ir dst value mem) := by
  intro selected
  by_cases defReg : dst = some 565
  · simp [transfer, different, definition, defReg] at selected
  · have previous : known ir := before (by simpa [transfer, different, definition, defReg] using selected)
    cases dst with
    | none => exact previous
    | some d =>
      have ne : 565 ≠ d := by intro eq; exact defReg (by simp [eq])
      simpa [known, retState, IRState.setVReg_ne _ d 565 _ ne] using previous

private theorem none_sound {ir : IRState} {held : Bool} {s : Stmt}
    (mem : UInt64 → UInt8) (definition : s.defReg? = none)
    (different : s ≠ seed) (before : held = true → known ir) :
    transfer held s = true → known (ir.setMem mem) := by
  simpa [retState] using
    (returned_sound (s := s) none 0 mem definition different before)

theorem statements_sound (p : Program) (sys : IRSyscallSem SvmMeta) (fuel : Nat)
    (ss : List Stmt) (held : Bool) (ir post : IRState)
    (env final : SvmMeta) (before : held = true → known ir)
    (run : evalIRProgBlocks.evalIRProgStmts p sys fuel ss ir env = some (post, final)) :
    blockTransfer held ss = true → known post := by
  induction ss generalizing held ir env with
  | nil => rw [evalIRProgStmts_nil] at run; cases run; exact before
  | cons s rest ih =>
    rw [evalIRProgStmts_cons_eq] at run
    change blockTransfer (transfer held s) rest = true → known post
    cases s <;> dsimp only at run
    all_goals repeat' first | (split at run) | (cases run)
    all_goals first
      | exact ih _ _ _ (plain_sound before ‹_›) run
      | exact ih _ _ _ (returned_sound _ _ _ rfl (by simp [seed]) before) run
      | exact ih _ _ _ (none_sound _ rfl (by simp [seed]) before) run
      | exact ih _ _ _ (plain_sound before rfl) run

def parameterFilter (params : Array VReg) (held : Bool) : Bool :=
  held && !params.contains 565

theorem parameters_sound (params args : Array VReg) {held : Bool} {ir : IRState}
    (before : held = true → known ir) :
    parameterFilter params held = true → known (bindBlockParams params args ir) := by
  intro selected
  have pair := Bool.and_eq_true_iff.mp selected
  have absent : 565 ∉ params.toList := by
    intro member
    have yes := List.contains_iff_mem.mpr member
    simp only [Array.contains_toList] at yes
    rw [yes] at pair
    cases pair.2
  have preserved := MachineRegisterFacts.parameters_preserve ir params args 565 absent
  have previous := before pair.1
  rw [known, preserved]
  simpa [known, bindBlockParams] using previous

end VaultV1.Proofs.MachineKeyWorkspaceFacts
