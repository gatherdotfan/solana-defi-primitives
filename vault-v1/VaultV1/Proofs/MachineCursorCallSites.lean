import VaultV1.Proofs.MachineCursorPersistence

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.ProgramCallRefinement
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.CertifiedAdmissibility
namespace VaultV1.Proofs.MachineCursorCallSites
open ArtifactMachine

private theorem found_id {blocks : List Block} {bid : BlockId} {b : Block}
    (found : findBlock? blocks bid = some b) : b.id = bid := by
  have filtered : (b.id == bid) = true :=
    List.find?_some (p := fun block : Block => block.id == bid) found
  simpa using filtered

def NoGenericParserLoop (depth : Nat) (loc : Location) : Prop :=
  depth ≠ 0 ∨ match loc with
  | .block bid => bid ≠ 22 ∧ bid ≠ 105
  | .stmts ss => ∃ b ∈ program.entry.blocks.toList, ∃ pre,
      b.stmts.toList = pre ++ ss ∧ b.id ≠ 22 ∧ b.id ≠ 105

/-- The two static generic cursor calls cannot become reached statement
locations on a valid serialized input. -/
theorem reached_no_generic {x : LowerObservation.Input}
    {specs : List SerializedAccSpec} {ixLen : UInt64}
    {f fc depth saved loc ir env}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (reach : Reach program entryCert helperCerts x f fc depth saved loc ir env) :
    NoGenericParserLoop depth loc := by
  induction reach with
  | entry => exact Or.inr ⟨by decide, by decide⟩
  | @body f fc d saved bid ir env b previous found ih =>
    by_cases zero : d = 0
    · subst d
      rcases ih with nonzero | ⟨not22,not105⟩
      · exact False.elim (nonzero rfl)
      · have func : f = program.entry := by
          rcases MachineReach.shape previous with ⟨entry, _, _, _, _⟩ |
            ⟨_, _, helperDepth, _, _, _⟩
          · exact entry
          · omega
        subst f
        exact Or.inr ⟨b, List.mem_of_find?_eq_some found, [], by simp,
          by simpa only [found_id found] using not22,
          by simpa only [found_id found] using not105⟩
    · exact Or.inl zero
  | @plain f fc d saved s rest ir env post previous run ih =>
    rcases ih with nonzero | ⟨b,member,pre,equation,not22,not105⟩
    · exact Or.inl nonzero
    · exact Or.inr ⟨b,member,pre ++ [s],
        by simpa only [List.append_assoc, List.singleton_append] using equation,
        not22,not105⟩
  | @syscall f fc d saved dst sym args rest ir env rv mem' env' previous run ih =>
    rcases ih with nonzero | ⟨b,member,pre,equation,not22,not105⟩
    · exact Or.inl nonzero
    · exact Or.inr ⟨b,member,pre ++ [.syscall dst sym args],
        by simpa only [List.append_assoc, List.singleton_append] using equation,
        not22,not105⟩
  | callee => exact Or.inl (by omega)
  | @resume f fc d saved dst name args rest ir env hf fuel rv mem' env' previous found arity run ih =>
    rcases ih with nonzero | ⟨b,member,pre,equation,not22,not105⟩
    · exact Or.inl nonzero
    · exact Or.inr ⟨b,member,pre ++ [.call dst name args],
        by simpa only [List.append_assoc, List.singleton_append] using equation,
        not22,not105⟩
  | @jump f fc d saved bid ir env b fuel post env' tgt args tb previous found run jump target arity ih =>
    by_cases zero : d = 0
    · subst d
      have finalReach := Reach.jump previous found run jump target arity
      rcases MachineNoParserLoops.reached layout finalReach with nonzero | facts
      · exact False.elim (nonzero rfl)
      · exact Or.inr ⟨facts.2.1, facts.2.2.2⟩
    · exact Or.inl zero

/-- Any reached optimized entry cursor call is in the traversal block or one
of the two fixed-count parser chains. The other two static calls lie in
unreachable generic continuation loops. -/
theorem reached_cursor_block {x : LowerObservation.Input}
    {specs : List SerializedAccSpec} {ixLen : UInt64}
    {f : Func} {fc : FuncCert} {saved : List (UInt64 × Nat × Nat)}
    {ir : IRState} {env : SvmMeta} {dst : Option VReg}
    {args : Array VReg} {rest : List Stmt}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_0_" args :: rest)) ir env) :
    ∃ b ∈ program.entry.blocks.toList,
      b.id = 4 ∨ b.id = 19 ∨ b.id = 102 := by
  rcases reached_no_generic layout reach with impossible |
    ⟨b,member,pre,equation,not22,not105⟩
  · exact False.elim (impossible rfl)
  have smem : Stmt.call dst "fn_0_" args ∈ b.stmts.toList := by
    rw [equation]
    simp
  have checked := List.all_eq_true.mp
    (List.all_eq_true.mp MachineCursorPersistence.checked_cursor_blocks b member)
    (Stmt.call dst "fn_0_" args) smem
  simp only [MachineCursorPersistence.cursorCall] at checked
  have found : b.id ∈ [4,19,22,102,105] := by
    exact List.contains_iff_mem.mp checked
  simp only [List.mem_cons, List.not_mem_nil, or_false] at found
  rcases found with h4 | h19 | h22 | h102 | h105
  · exact ⟨b,member,Or.inl h4⟩
  · exact ⟨b,member,Or.inr (Or.inl h19)⟩
  · exact False.elim (not22 h22)
  · exact ⟨b,member,Or.inr (Or.inr h102)⟩
  · exact False.elim (not105 h105)

end VaultV1.Proofs.MachineCursorCallSites
