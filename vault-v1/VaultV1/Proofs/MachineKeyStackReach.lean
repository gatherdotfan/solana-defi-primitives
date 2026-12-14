import VaultV1.Proofs.MachineKeyStackCertificate
open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineKeyStackReach
open ArtifactMachine MachineKeyStackFacts MachineKeyStackCertificate

/-- The state at each actual instruction prefix carries the checked scalar
relations for that prefix; all host effects are handled through their real
return-register boundary. -/
def Holds (r : VReg) (off : Int16) (facts : BlockId → Bool)
    (depth : Nat) (loc : Location) (ir : IRState) : Prop := depth ≠ 0 ∨ match loc with
  | .block bid => facts bid = true → known r off ir
  | .stmts ss => ∃ b ∈ program.entry.blocks.toList, ∃ pre,
      b.stmts.toList = pre ++ ss ∧ (blockTransfer r off (facts b.id) pre = true → known r off ir)

private theorem found_id {blocks : List Block} {bid : BlockId} {b : Block}
    (found : findBlock? blocks bid = some b) : b.id = bid := by
  have filtered : (b.id == bid) = true :=
    List.find?_some (p := fun block : Block => block.id == bid) found
  simpa using filtered

private theorem jump_successor {term : Term} {ir : IRState} {target : BlockId} {args : Array VReg}
    (run : evalIRTerm term ir = .jump target args) : target ∈ term.succs.toList := by
  cases term <;> simp only [evalIRTerm] at run
  all_goals repeat' first | (split at run) | (cases run)
  all_goals simp [Term.succs]

private theorem step {r off facts d s rest ir post}
    (held : Holds r off facts d (.stmts (s :: rest)) ir)
    (effect : ∀ fs, (fs = true → known r off ir) → (transfer r off fs s = true → known r off post)) :
    Holds r off facts d (.stmts rest) post := by
  rcases held with nonzero | ⟨b, member, pre, equation, state⟩
  · exact Or.inl nonzero
  · refine Or.inr ⟨b, member, pre ++ [s], ?_, ?_⟩
    · simpa only [List.append_assoc, List.singleton_append] using equation
    · simpa only [blockTransfer, List.foldl_append, List.foldl_cons, List.foldl_nil]
        using effect (blockTransfer r off (facts b.id) pre) state

/-- Live key-workspace pointer formulas hold on every actual reachable optimized entry path,
including failures and paths with arbitrary completed host calls. -/
theorem reached (r : VReg) (off : Int16) (facts : BlockId → Bool)
    (checked : facts 0 = false ∧
      program.entry.blocks.toList.all (checkBlock r off facts) = true)
    {x : LowerObservation.Input} {f fc depth saved loc ir env}
    (reach : Reach program entryCert helperCerts x f fc depth saved loc ir env) :
    Holds r off facts depth loc ir := by
  induction reach with
  | entry =>
    apply Or.inr
    intro member
    rw [checked.1] at member
    cases member
  | @body f fc d saved bid ir env b previous found ih =>
    by_cases zero : d = 0
    · have func : f = program.entry := by
        rcases MachineReach.shape previous with ⟨func, _, _, _, _⟩ | ⟨_, _, helperDepth, _, _, _⟩
        · exact func
        · omega
      subst f
      rcases ih with nonzero | held
      · exact False.elim (nonzero zero)
      · refine Or.inr ⟨b, List.mem_of_find?_eq_some found, [], by simp, ?_⟩
        simpa only [blockTransfer, List.foldl_nil, found_id found] using held
    · exact Or.inl zero
  | @plain f fc d saved s rest ir env post previous run ih =>
    exact step ih (fun _ held => plain_sound held run)
  | @syscall f fc d saved dst sym args rest ir env rv mem' env' previous run ih =>
    exact step ih (fun _ held => returned_sound (r := r) (off := off) dst rv mem' rfl (by simp [seed]) held)
  | callee => exact Or.inl (by omega)
  | @resume f fc d saved dst name args rest ir env hf fuel rv mem' env' previous found arity run ih =>
    exact step ih (fun _ held => returned_sound (r := r) (off := off) dst rv mem' rfl (by simp [seed]) held)
  | @jump f fc d saved bid ir env b fuel post env' tgt args tb previous found run jump target arity ih =>
    by_cases zero : d = 0
    · subst d
      have func : f = program.entry := by
        rcases MachineReach.shape previous with ⟨func, _, _, _, _⟩ | ⟨_, _, helperDepth, _, _, _⟩
        · exact func
        · omega
      subst f
      rcases ih with nonzero | held
      · exact False.elim (nonzero rfl)
      · have hb : facts b.id = true → known r off ir := by simpa only [found_id found] using held
        have afterBlock := statements_sound r off program solanaSyscallSem fuel b.stmts.toList
          (facts b.id) ir post env env' hb run
        have afterParams := parameters_sound r off tb.params args afterBlock
        apply Or.inr
        intro selected
        exact afterParams (edge r off facts checked.2 b (List.mem_of_find?_eq_some found) tgt
          (jump_successor jump) tb target selected)
    · exact Or.inl zero

end VaultV1.Proofs.MachineKeyStackReach
