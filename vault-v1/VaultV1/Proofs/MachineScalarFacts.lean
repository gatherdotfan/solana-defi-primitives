import VaultV1.Proofs.MachineProgramPointerReach
open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineScalarFacts

inductive Formula where
  | imm (dst : VReg) (op : BinOp) (src : VReg) (value : Int32)
  | bin (dst : VReg) (op : BinOp) (left right : VReg)
  | u16 (dst : VReg)
  deriving DecidableEq, Repr

instance : BEq Formula := ⟨fun a b => decide (a = b)⟩
instance : LawfulBEq Formula where
  eq_of_beq := by intro a b h; exact of_decide_eq_true h
  rfl := by intro a; exact decide_eq_true rfl

def Formula.registers : Formula → List VReg
  | .imm d _ s _ => [d,s]
  | .bin d _ l r => [d,l,r]
  | .u16 d => [d]

def Formula.Holds (f : Formula) (ir : IRState) : Prop := match f with
  | .imm d op s value => ir.vregs d = Proofs.evalBinImm op (ir.vregs s) value
  | .bin d op l r => ir.vregs d = Proofs.evalBinOp op (ir.vregs l) (ir.vregs r)
  | .u16 d => (ir.vregs d).toNat ≤ 65535

def FactsHold (fs : List Formula) (ir : IRState) : Prop := ∀ f ∈ fs, f.Holds ir

def tracked : List VReg := [309,328,347,261,263,264,265,270,271,272,273,275,277,287,421,450,453,454,461,522,
  600,602,603,604,606,228,229,231,514,530,99,100,103,105,106,108,111,595,520,543,293,300,307,281,285,463,465,82]

def generated : Stmt → List Formula
  | .binImm op dst src imm => if tracked.contains dst && dst != src then [.imm dst op src imm] else []
  | .binOp op dst l r => if tracked.contains dst && dst != l && dst != r then [.bin dst op l r] else []
  | .load .b2 dst _ _ => if tracked.contains dst then [.u16 dst] else []
  | _ => []

def kill (dst : Option VReg) (fs : List Formula) : List Formula :=
  fs.filter (fun f => match dst with | none => true | some d => !f.registers.contains d)

def transfer (fs : List Formula) (s : Stmt) : List Formula := kill s.defReg? fs ++ generated s

def blockTransfer (fs : List Formula) (ss : List Stmt) : List Formula := ss.foldl transfer fs

private theorem congruent (f : Formula) (ir post : IRState)
    (same : ∀ r ∈ f.registers, post.vregs r = ir.vregs r) (held : f.Holds ir) : f.Holds post := by
  cases f <;> simp only [Formula.Holds] at held ⊢
  · rw [same _ (by simp [Formula.registers]), same _ (by simp [Formula.registers])]; exact held
  · rw [same _ (by simp [Formula.registers]), same _ (by simp [Formula.registers]), same _ (by simp [Formula.registers])]; exact held
  · rw [same _ (by simp [Formula.registers])]; exact held

private theorem surviving {dst fs f} (member : f ∈ kill dst fs) :
    f ∈ fs ∧ ∀ r ∈ f.registers, dst ≠ some r := by
  obtain ⟨original, survives⟩ := List.mem_filter.mp member
  refine ⟨original, ?_⟩
  intro r used eq
  subst dst
  have yes := List.contains_iff_mem.mpr used
  simp only [yes] at survives
  cases survives

private theorem generated_sound {s : Stmt} {ir post : IRState}
    (run : evalIRStmt s ir = some post) : FactsHold (generated s) post := by
  intro f member
  cases s <;> simp only [generated] at member
  all_goals first | contradiction | skip
  case binImm op dst src value =>
    split at member
    · rename_i selected
      have ne : dst ≠ src := by simpa using (Bool.and_eq_true_iff.mp selected).2
      simp only [List.mem_singleton] at member
      subst f
      simp only [evalIRStmt] at run
      repeat' first | (split at run) | (cases run)
      all_goals simp only [Formula.Holds, IRState.setVReg_same, IRState.setVReg_ne _ dst src _ (Ne.symm ne)]
    · cases member
  case binOp op dst left right =>
    split at member
    · rename_i selected
      obtain ⟨leftCheck, rightNe⟩ := Bool.and_eq_true_iff.mp selected
      have nl : dst ≠ left := by simpa using (Bool.and_eq_true_iff.mp leftCheck).2
      have nr : dst ≠ right := by simpa using rightNe
      simp only [List.mem_singleton] at member
      subst f
      simp only [evalIRStmt] at run
      repeat' first | (split at run) | (cases run)
      all_goals simp only [Formula.Holds, IRState.setVReg_same, IRState.setVReg_ne _ dst left _ (Ne.symm nl),
        IRState.setVReg_ne _ dst right _ (Ne.symm nr)]
    · cases member
  case load sz dst base off =>
    cases sz <;> simp only at member
    all_goals first | contradiction | skip
    split at member
    · simp only [List.mem_singleton] at member
      subst f
      simp only [evalIRStmt] at run
      cases run
      simp only [Formula.Holds, IRState.setVReg_same]
      exact (Proofs.VRange.forMemSize_sound ir.mem (ir.vregs base + Proofs.signExt16 off) .b2).2
    · cases member

/-- Actual ordinary IR execution establishes the relational and u16 facts.
Relations mention only live registers, so arbitrary memory updates cannot
silently invalidate a retained scalar equation. -/
theorem plain_sound {fs s ir post} (held : FactsHold fs ir)
    (run : evalIRStmt s ir = some post) : FactsHold (transfer fs s) post := by
  intro f member
  rcases List.mem_append.mp member with old | fresh
  · obtain ⟨original, absent⟩ := surviving old
    exact congruent f ir post (fun r used => evalIRStmt_vreg_of_defReg_ne s ir post r (absent r used) run) (held f original)
  · exact generated_sound run f fresh

/-- Call/syscall returns preserve every equation that mentions no overwritten
register; memory and metadata effects remain unrestricted here. -/
theorem returned_sound (dst : Option VReg) (value : UInt64) (mem : UInt64 → UInt8)
    {fs ir} (held : FactsHold fs ir) : FactsHold (kill dst fs) (retState ir dst value mem) := by
  intro f member
  obtain ⟨original, absent⟩ := surviving member
  apply congruent f ir _ _ (held f original)
  intro r used
  cases dst with
  | none => rfl
  | some d =>
    have ne : r ≠ d := by intro eq; exact absent r used (by simp [eq])
    simp only [retState, IRState.setVReg_ne _ d r _ ne, IRState.setMem_vregs]

theorem call_sound {fs ir} (dst : Option VReg) (name : String) (args : Array VReg)
    (value : UInt64) (mem : UInt64 → UInt8) (held : FactsHold fs ir) :
    FactsHold (transfer fs (.call dst name args)) (retState ir dst value mem) := by
  simpa only [transfer, generated, Stmt.defReg?, List.append_nil] using returned_sound dst value mem held

theorem syscall_sound {fs ir} (dst : Option VReg) (name : String) (args : Array VReg)
    (value : UInt64) (mem : UInt64 → UInt8) (held : FactsHold fs ir) :
    FactsHold (transfer fs (.syscall dst name args)) (retState ir dst value mem) := by
  simpa only [transfer, generated, Stmt.defReg?, List.append_nil] using returned_sound dst value mem held

theorem statements_sound (p : Program) (sys : IRSyscallSem SvmMeta) (fuel : Nat)
    (ss : List Stmt) (fs : List Formula) (ir post : IRState) (env final : SvmMeta)
    (sound : FactsHold fs ir)
    (run : evalIRProgBlocks.evalIRProgStmts p sys fuel ss ir env = some (post, final)) :
    FactsHold (blockTransfer fs ss) post := by
  induction ss generalizing fs ir env with
  | nil => rw [evalIRProgStmts_nil] at run; cases run; exact sound
  | cons s rest ih =>
    rw [evalIRProgStmts_cons_eq] at run
    change FactsHold (blockTransfer (transfer fs s) rest) post
    cases s <;> dsimp only at run
    all_goals repeat' first | (split at run) | (cases run)
    all_goals first
      | exact ih _ _ _ (plain_sound sound ‹_›) run
      | exact ih _ _ _ (syscall_sound _ _ _ _ _ sound) run
      | exact ih _ _ _ (call_sound _ _ _ _ _ sound) run
      | exact ih _ _ _ (by
          simpa only [transfer, generated, Stmt.defReg?, List.append_nil, retState] using
            (returned_sound (fs := fs) (ir := ir) none 0 _ sound)) run
      | exact ih _ _ _ (plain_sound sound rfl) run

def parameterFilter (params : Array VReg) (fs : List Formula) : List Formula :=
  fs.filter (fun f => f.registers.all (fun r => !params.contains r))

theorem parameters_sound (params args : Array VReg) {fs ir} (sound : FactsHold fs ir) :
    FactsHold (parameterFilter params fs) (bindBlockParams params args ir) := by
  intro f member
  obtain ⟨original, filter⟩ := List.mem_filter.mp member
  apply congruent f ir _ _ (sound f original)
  intro r used
  apply MachineRegisterFacts.parameters_preserve
  intro present
  have bad := List.all_eq_true.mp filter r used
  have yes := List.contains_iff_mem.mpr present
  simp only [Array.contains_toList] at yes
  rw [yes] at bad
  cases bad

end VaultV1.Proofs.MachineScalarFacts
