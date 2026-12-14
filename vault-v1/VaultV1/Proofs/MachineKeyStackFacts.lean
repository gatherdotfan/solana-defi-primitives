import VaultV1.Proofs.MachineKeyEqDirectRegion
import LeanSVM.Compiler.LowerNarrowMask

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineKeyStackFacts

def known (r : VReg) (off : Int16) (ir : IRState) : Prop :=
  ir.vregs r = ir.stackPtr + Proofs.signExt16 off

def seed (r : VReg) (off : Int16) : Stmt := .stackAddr r off

def transfer (r : VReg) (off : Int16) (held : Bool) (s : Stmt) : Bool :=
  if s = seed r off then true else if s.defReg? = some r then false else held

def blockTransfer (r : VReg) (off : Int16) (held : Bool) (ss : List Stmt) : Bool :=
  ss.foldl (transfer r off) held

theorem plain_sound {r : VReg} {off : Int16} {ir post : IRState}
    {s : Stmt} {held : Bool} (before : held = true → known r off ir)
    (run : evalIRStmt s ir = some post) :
    transfer r off held s = true → known r off post := by
  intro selected
  by_cases isSeed : s = seed r off
  · subst s
    simp only [seed, evalIRStmt, Option.some.injEq] at run
    subst post
    simp [known, IRState.setVReg_same]
  · by_cases defines : s.defReg? = some r
    · simp [transfer, isSeed, defines] at selected
    · have unchanged := evalIRStmt_vreg_of_defReg_ne s ir post r defines run
      have stack := LeanSVM.Compiler.LowerNarrowMask.evalIRStmt_stackPtr_eq s ir post run
      have previous : known r off ir := before (by simpa [transfer, isSeed, defines] using selected)
      rw [known, unchanged, stack]
      exact previous

theorem returned_sound {r : VReg} {off : Int16} {ir : IRState}
    {held : Bool} {s : Stmt} (dst : Option VReg) (value : UInt64)
    (mem : UInt64 → UInt8) (definition : s.defReg? = dst)
    (different : s ≠ seed r off) (before : held = true → known r off ir) :
    transfer r off held s = true → known r off (retState ir dst value mem) := by
  intro selected
  by_cases defReg : dst = some r
  · simp [transfer, different, definition, defReg] at selected
  · have previous : known r off ir := before (by simpa [transfer, different, definition, defReg] using selected)
    cases dst with
    | none => exact previous
    | some d =>
      have ne : r ≠ d := by intro eq; exact defReg (by simp [eq])
      simpa [known, retState, IRState.setVReg_ne _ d r _ ne] using previous

private theorem none_sound {r : VReg} {off : Int16} {ir : IRState}
    {held : Bool} {s : Stmt} (mem : UInt64 → UInt8)
    (definition : s.defReg? = none) (different : s ≠ seed r off)
    (before : held = true → known r off ir) :
    transfer r off held s = true → known r off (ir.setMem mem) := by
  simpa [retState] using
    (returned_sound (r := r) (off := off) (s := s)
      none 0 mem definition different before)

theorem statements_sound (r : VReg) (off : Int16) (p : Program)
    (sys : IRSyscallSem SvmMeta) (fuel : Nat) (ss : List Stmt)
    (held : Bool) (ir post : IRState) (env final : SvmMeta)
    (before : held = true → known r off ir)
    (run : evalIRProgBlocks.evalIRProgStmts p sys fuel ss ir env = some (post, final)) :
    blockTransfer r off held ss = true → known r off post := by
  induction ss generalizing held ir env with
  | nil => rw [evalIRProgStmts_nil] at run; cases run; exact before
  | cons s rest ih =>
    rw [evalIRProgStmts_cons_eq] at run
    change blockTransfer r off (transfer r off held s) rest = true → known r off post
    cases s <;> dsimp only at run
    all_goals repeat' first | (split at run) | (cases run)
    all_goals first
      | exact ih _ _ _ (plain_sound before ‹_›) run
      | exact ih _ _ _ (returned_sound _ _ _ rfl (by simp [seed]) before) run
      | exact ih _ _ _ (none_sound _ rfl (by simp [seed]) before) run
      | exact ih _ _ _ (plain_sound before rfl) run

def parameterFilter (r : VReg) (params : Array VReg) (held : Bool) : Bool :=
  held && !params.contains r

theorem parameters_sound (r : VReg) (off : Int16)
    (params args : Array VReg) {held : Bool} {ir : IRState}
    (before : held = true → known r off ir) :
    parameterFilter r params held = true →
      known r off (bindBlockParams params args ir) := by
  intro selected
  have pair := Bool.and_eq_true_iff.mp selected
  have absent : r ∉ params.toList := by
    intro member
    have yes := List.contains_iff_mem.mpr member
    simp only [Array.contains_toList] at yes
    rw [yes] at pair
    cases pair.2
  have preserved := MachineRegisterFacts.parameters_preserve ir params args r absent
  have previous := before pair.1
  rw [known, preserved]
  simpa [known, bindBlockParams] using previous

end VaultV1.Proofs.MachineKeyStackFacts
