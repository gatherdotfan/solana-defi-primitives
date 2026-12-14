import VaultV1.Proofs.MachineKeyEqStackRegions

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineKeySource309Facts

def known (ir : IRState) : Prop :=
  ir.vregs 309 = Proofs.evalBinImm .add64 (ir.vregs 176) 8

def seed : Stmt := .binImm .add64 309 176 8

def transfer (held : Bool) (s : Stmt) : Bool :=
  if s = seed then true
  else if s.defReg? = some 309 || s.defReg? = some 176 then false
  else held

def blockTransfer (held : Bool) (ss : List Stmt) : Bool :=
  ss.foldl transfer held

theorem plain_sound {ir post : IRState} {s : Stmt} {held : Bool}
    (before : held = true → known ir)
    (run : evalIRStmt s ir = some post) :
    transfer held s = true → known post := by
  intro selected
  by_cases isSeed : s = seed
  · subst s
    simp [seed, evalIRStmt] at run
    rcases run with ⟨_,_,equation⟩
    subst post
    simp [known, IRState.setVReg]
  · by_cases d309 : s.defReg? = some 309
    · simp [transfer, isSeed, d309] at selected
    · by_cases d176 : s.defReg? = some 176
      · simp [transfer, isSeed, d176] at selected
      · have same309 := evalIRStmt_vreg_of_defReg_ne s ir post 309 d309 run
        have same176 := evalIRStmt_vreg_of_defReg_ne s ir post 176 d176 run
        have previous : known ir := before (by simpa [transfer, isSeed, d309, d176] using selected)
        rw [known, same309, same176]
        exact previous

theorem returned_sound {ir : IRState} {held : Bool} {s : Stmt}
    (dst : Option VReg) (value : UInt64) (mem : UInt64 → UInt8)
    (definition : s.defReg? = dst) (different : s ≠ seed)
    (before : held = true → known ir) :
    transfer held s = true → known (retState ir dst value mem) := by
  intro selected
  by_cases d309 : dst = some 309
  · simp [transfer, different, definition, d309] at selected
  · by_cases d176 : dst = some 176
    · simp [transfer, different, definition, d176] at selected
    · have previous : known ir := before (by simpa [transfer, different, definition, d309, d176] using selected)
      cases dst with
      | none => exact previous
      | some d =>
        have ne309 : 309 ≠ d := by intro eq; exact d309 (by simp [eq])
        have ne176 : 176 ≠ d := by intro eq; exact d176 (by simp [eq])
        simpa [known, retState, IRState.setVReg_ne _ d 309 _ ne309,
          IRState.setVReg_ne _ d 176 _ ne176] using previous

private theorem none_sound {ir : IRState} {held : Bool} {s : Stmt}
    (mem : UInt64 → UInt8) (definition : s.defReg? = none)
    (different : s ≠ seed) (before : held = true → known ir) :
    transfer held s = true → known (ir.setMem mem) := by
  simpa [retState] using
    (returned_sound (s := s) none 0 mem definition different before)

theorem statements_sound (p : Program) (sys : IRSyscallSem SvmMeta)
    (fuel : Nat) (ss : List Stmt) (held : Bool) (ir post : IRState)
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
  held && !params.contains 309 && !params.contains 176

theorem parameters_sound (params args : Array VReg) {held : Bool} {ir : IRState}
    (before : held = true → known ir) :
    parameterFilter params held = true → known (bindBlockParams params args ir) := by
  intro selected
  obtain ⟨pair,no176⟩ := Bool.and_eq_true_iff.mp selected
  obtain ⟨yes,no309⟩ := Bool.and_eq_true_iff.mp pair
  have absent309 : 309 ∉ params.toList := by
    intro member
    have present := List.contains_iff_mem.mpr member
    simp only [Array.contains_toList] at present
    rw [present] at no309
    cases no309
  have absent176 : 176 ∉ params.toList := by
    intro member
    have present := List.contains_iff_mem.mpr member
    simp only [Array.contains_toList] at present
    rw [present] at no176
    cases no176
  have same309 := MachineRegisterFacts.parameters_preserve ir params args 309 absent309
  have same176 := MachineRegisterFacts.parameters_preserve ir params args 176 absent176
  have previous := before yes
  rw [known, same309, same176]
  exact previous

end VaultV1.Proofs.MachineKeySource309Facts
