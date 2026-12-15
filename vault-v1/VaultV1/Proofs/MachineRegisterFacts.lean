import VaultV1.Proofs.MachineRentReach
import LeanSVM.Compiler.LowerNarrowMask
open LeanSVM LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs LowerNarrowMask
namespace VaultV1.Proofs.MachineRegisterFacts

/-- Only constants and stack-relative addresses needed by actual PDA/CPI calls
are retained. The transfer semantics reuse the SDK's proved NarrowFact rules. -/
def tracked : List VReg := [17,323,258,209,445,503,505,501,499,534,535,536,557,559,566,570,561,
  317,601,497]
def selected : NarrowFact → Bool
  | .reg (.eqImm r _) | .stackBase r _ => tracked.contains r
  | _ => false

def transfer (fs : List NarrowFact) (s : Stmt) : List NarrowFact :=
  (transferNarrowStmt fs s).filter selected

def blockTransfer (fs : List NarrowFact) (ss : List Stmt) : List NarrowFact := ss.foldl transfer fs

theorem filter_sound {fs : List NarrowFact} {st : IRState} (sound : NarrowFactsHold fs st) :
    NarrowFactsHold (fs.filter selected) st := by
  intro f member
  exact sound f (List.mem_filter.mp member).1

theorem plain_sound {fs : List NarrowFact} {s : Stmt} {st post : IRState}
    (sound : NarrowFactsHold fs st) (run : evalIRStmt s st = some post) :
    NarrowFactsHold (transfer fs s) post := filter_sound (transferNarrow_sound sound run)

theorem syscall_sound {fs : List NarrowFact} {st : IRState} (d : Option VReg)
    (sym : String) (args : Array VReg) (value : UInt64) (mem : UInt64 → UInt8)
    (sound : NarrowFactsHold fs st) :
    NarrowFactsHold (transfer fs (.syscall d sym args)) (retState st d value mem) :=
  filter_sound (hostNarrow_sound sound)

theorem call_sound {fs : List NarrowFact} {st : IRState} (d : Option VReg)
    (name : String) (args : Array VReg) (value : UInt64) (mem : UInt64 → UInt8)
    (sound : NarrowFactsHold fs st) :
    NarrowFactsHold (transfer fs (.call d name args)) (retState st d value mem) :=
  filter_sound (hostNarrow_sound sound)

/-- Whole-block execution preserves this abstract interpretation, including
actual syscall effects and helper returns with arbitrary successful results. -/
theorem statements_sound (p : Program) (sys : IRSyscallSem SvmMeta) (fuel : Nat)
    (ss : List Stmt) (fs : List NarrowFact) (ir post : IRState) (env final : SvmMeta)
    (sound : NarrowFactsHold fs ir)
    (run : evalIRProgBlocks.evalIRProgStmts p sys fuel ss ir env = some (post, final)) :
    NarrowFactsHold (blockTransfer fs ss) post := by
  induction ss generalizing fs ir env with
  | nil =>
    rw [evalIRProgStmts_nil] at run
    cases run
    exact sound
  | cons s rest ih =>
    rw [evalIRProgStmts_cons_eq] at run
    change NarrowFactsHold (blockTransfer (transfer fs s) rest) post
    cases s <;> dsimp only at run
    all_goals
      repeat' first
        | (split at run)
        | (cases run)
    all_goals first
      | exact ih _ _ _ (plain_sound sound ‹_›) run
      | exact ih _ _ _ (syscall_sound _ _ _ _ _ sound) run
      | exact ih _ _ _ (call_sound _ _ _ _ _ sound) run
      | exact ih _ _ _ (filter_sound (hostNarrow_sound (d := none) (rv := 0) sound)) run
      | exact ih _ _ _ (plain_sound sound rfl) run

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

theorem parameters_preserve (st : IRState) (params args : Array VReg) (r : VReg)
    (absent : r ∉ params.toList) : (bindBlockParams params args st).vregs r = st.vregs r := by
  unfold bindBlockParams
  apply parallel_preserves
  intro pair member same
  have first : pair.1 ∈ params.toList := first_mem_zip _ _ pair member
  exact absent (same ▸ first)

/-- Checked block parameters cannot overwrite any selected constant/stack fact. -/
theorem parameters_sound (st : IRState) (params args : Array VReg) (fs : List NarrowFact)
    (sound : NarrowFactsHold fs st) (only : ∀ f ∈ fs, selected f = true)
    (absent : ∀ r ∈ tracked, r ∉ params.toList) :
    NarrowFactsHold fs (bindBlockParams params args st) := by
  intro f member
  have valid := only f member
  have holds := sound f member
  cases f with
  | reg fact =>
    cases fact with
    | eqImm r value =>
      change tracked.contains r = true at valid
      change (bindBlockParams params args st).vregs r = value
      rw [parameters_preserve st params args r (absent r (List.contains_iff_mem.mp valid))]
      exact holds
    | _ => cases valid
  | stackBase r off =>
    change tracked.contains r = true at valid
    change (bindBlockParams params args st).vregs r = (bindBlockParams params args st).stackPtr + _
    rw [parameters_preserve st params args r (absent r (List.contains_iff_mem.mp valid))]
    have stack : (bindBlockParams params args st).stackPtr = st.stackPtr := by
      exact bindParallelVals_stackPtr _ _
    rw [stack]
    exact holds
  | _ => cases valid

end VaultV1.Proofs.MachineRegisterFacts
