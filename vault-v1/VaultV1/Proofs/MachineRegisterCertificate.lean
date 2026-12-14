import VaultV1.Proofs.MachineRegisterFacts
open LeanSVM LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs LowerNarrowMask CertifiedAdmissibility
namespace VaultV1.Proofs.MachineRegisterCertificate
open MachineRegisterFacts
abbrev Table := List (BlockId × List NarrowFact)
def atBlock (table : Table) (bid : BlockId) : List NarrowFact := (table.lookup bid).getD []

def check (f : Func) (table : Table) : Bool :=
  (atBlock table 0).isEmpty && f.blocks.toList.all fun b =>
    (atBlock table b.id).all selected &&
    b.params.toList.all (fun r => !tracked.contains r) &&
    b.term.succs.toList.all fun target =>
      (atBlock table target).all fun fact =>
        (blockTransfer (atBlock table b.id) b.stmts.toList).contains fact

theorem checked_empty {f table} (checked : check f table = true) : atBlock table 0 = [] := by
  have h := (Bool.and_eq_true_iff.mp checked).1
  exact List.isEmpty_iff.mp h

theorem checked_selected {f table} (checked : check f table = true)
    (b : Block) (member : b ∈ f.blocks.toList) : ∀ fact ∈ atBlock table b.id, selected fact = true := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 b member
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1

theorem checked_parameters {f table} (checked : check f table = true)
    (b : Block) (member : b ∈ f.blocks.toList) : ∀ r ∈ tracked, r ∉ b.params.toList := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 b member
  have hp := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  intro r trackedMember paramMember
  have bad := List.all_eq_true.mp hp r paramMember
  simp only [Bool.not_eq_true'] at bad
  rw [List.contains_iff_mem.mpr trackedMember] at bad
  cases bad

theorem checked_edge {f table} (checked : check f table = true)
    (b : Block) (member : b ∈ f.blocks.toList) (target : BlockId) (edge : target ∈ b.term.succs.toList) :
    ∀ fact ∈ atBlock table target, fact ∈ blockTransfer (atBlock table b.id) b.stmts.toList := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 b member
  have targetCheck := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 target edge
  intro fact factMember
  exact List.contains_iff_mem.mp (List.all_eq_true.mp targetCheck fact factMember)

private theorem found_id {blocks : List Block} {bid : BlockId} {b : Block}
    (found : findBlock? blocks bid = some b) : b.id = bid := by
  have filtered : (b.id == bid) = true := by
    apply List.find?_some (p := fun block : Block => block.id == bid)
    exact found
  simpa using filtered

private theorem jump_successor {term : Term} {ir : IRState} {target : BlockId} {args : Array VReg}
    (run : evalIRTerm term ir = .jump target args) : target ∈ term.succs.toList := by
  cases term <;> simp only [evalIRTerm] at run
  all_goals repeat' first | (split at run) | (cases run)
  all_goals simp [Term.succs]

/-- The selected-register invariant is attached to actual reached blocks and
statement suffixes. Helper registers are local and excluded; their return
values are already covered by the abstract call transfer. -/
def Holds (p : Program) (table : Table) (depth : Nat) (loc : Location) (ir : IRState) : Prop :=
  depth ≠ 0 ∨ match loc with
  | .block bid => NarrowFactsHold (atBlock table bid) ir
  | .stmts ss => ∃ b ∈ p.entry.blocks.toList, ∃ pre,
      b.stmts.toList = pre ++ ss ∧ NarrowFactsHold (blockTransfer (atBlock table b.id) pre) ir

private theorem entry_function {p ec hs x f fc depth saved loc ir env}
    (reach : Reach p ec hs x f fc depth saved loc ir env) (zero : depth = 0) : f = p.entry := by
  induction reach with
  | entry => rfl
  | body _ _ ih | plain _ _ ih | syscall _ _ ih | resume _ _ _ _ ih | jump _ _ _ _ _ _ ih => exact ih zero
  | callee => omega

private theorem step_suffix {p table d s rest ir post}
    (held : Holds p table d (.stmts (s :: rest)) ir)
    (effect : ∀ fs, NarrowFactsHold fs ir → NarrowFactsHold (transfer fs s) post) :
    Holds p table d (.stmts rest) post := by
  rcases held with nonzero | ⟨b, member, pre, equation, sound⟩
  · exact Or.inl nonzero
  · refine Or.inr ⟨b, member, pre ++ [s], ?_, ?_⟩
    · simpa only [List.append_assoc, List.singleton_append] using equation
    · simpa only [blockTransfer, List.foldl_append, List.foldl_cons, List.foldl_nil] using effect _ sound

/-- The finite certificate implies the invariant over every actual Reach
constructor, including whole-block jumps and arbitrary host/helper effects. -/
theorem reached {p ec hs x f fc depth saved loc ir env} {table : Table}
    (checked : check p.entry table = true)
    (reach : Reach p ec hs x f fc depth saved loc ir env) : Holds p table depth loc ir := by
  induction reach with
  | entry =>
    apply Or.inr
    dsimp only
    rw [checked_empty checked]
    intro fact member
    cases member
  | @body f fc d saved bid ir env b previous found ih =>
    by_cases zero : d = 0
    · have func := entry_function previous zero
      subst f
      rcases ih with nonzero | sound
      · exact False.elim (nonzero zero)
      · refine Or.inr ⟨b, List.mem_of_find?_eq_some found, [], by simp, ?_⟩
        simpa only [blockTransfer, List.foldl_nil, found_id found] using sound
    · exact Or.inl zero
  | @plain f fc d saved s rest ir env post previous run ih =>
    exact step_suffix ih (fun _ sound => plain_sound sound run)
  | @syscall f fc d saved dst sym args rest ir env rv mem' env' previous run ih =>
    exact step_suffix ih (fun _ sound => syscall_sound dst sym args rv mem' sound)
  | callee => exact Or.inl (by omega)
  | @resume f fc d saved dst name args rest ir env hf fuel rv mem' env' previous found arity run ih =>
    exact step_suffix ih (fun _ sound => call_sound dst name args rv mem' sound)
  | @jump f fc d saved bid ir env b fuel post env' tgt args tb previous found run jump target arity ih =>
    by_cases zero : d = 0
    · have func := entry_function previous zero
      subst f
      rcases ih with nonzero | sound
      · exact False.elim (nonzero zero)
      · have member : b ∈ p.entry.blocks.toList := List.mem_of_find?_eq_some found
        have targetMember : tb ∈ p.entry.blocks.toList := List.mem_of_find?_eq_some target
        have evaluated := statements_sound p solanaSyscallSem fuel b.stmts.toList (atBlock table bid)
          ir post env env' sound run
        have targetSound : NarrowFactsHold (atBlock table tgt) post := by
          intro fact factMember
          apply evaluated fact
          rw [← found_id found]
          exact checked_edge checked b member tgt (jump_successor jump) fact factMember
        apply Or.inr
        have result := parameters_sound post tb.params args (atBlock table tb.id)
          (by simpa only [found_id target] using targetSound)
          (checked_selected checked tb targetMember) (checked_parameters checked tb targetMember)
        simpa only [found_id target] using result
    · exact Or.inl zero

end VaultV1.Proofs.MachineRegisterCertificate
