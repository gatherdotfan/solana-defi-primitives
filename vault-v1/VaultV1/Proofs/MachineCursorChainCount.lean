import VaultV1.Proofs.MachineCursorCallSites

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.ProgramCallRefinement
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.CertifiedAdmissibility
namespace VaultV1.Proofs.MachineCursorChainCount
open ArtifactMachine

private theorem found_id {blocks : List Block} {bid : BlockId} {b : Block}
    (found : findBlock? blocks bid = some b) : b.id = bid := by
  have filtered : (b.id == bid) = true :=
    List.find?_some (p := fun block : Block => block.id == bid) found
  simpa using filtered

def Holds (specs : List SerializedAccSpec) (depth : Nat) (loc : Location) : Prop :=
  depth ≠ 0 ∨ match loc with
  | .block bid => (bid = 19 → 3 ≤ specs.length) ∧
      (bid = 102 → 8 ≤ specs.length)
  | .stmts ss => ∃ b ∈ program.entry.blocks.toList, ∃ pre,
      b.stmts.toList = pre ++ ss ∧
      (b.id = 19 → 3 ≤ specs.length) ∧
      (b.id = 102 → 8 ≤ specs.length)

/-- The guarded original-account-count facts remain available at each
intermediate statement of the fixed-count cursor chains. -/
theorem reached {x : LowerObservation.Input} {specs ixLen f fc depth saved loc ir env}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (reach : Reach program entryCert helperCerts x f fc depth saved loc ir env) :
    Holds specs depth loc := by
  induction reach with
  | entry => exact Or.inr ⟨by simp, by simp⟩
  | @body f fc d saved bid ir env b previous found ih =>
    by_cases zero : d = 0
    · subst d
      rcases ih with nonzero | ⟨three,eight⟩
      · exact False.elim (nonzero rfl)
      · have func : f = program.entry := by
          rcases MachineReach.shape previous with ⟨entry, _, _, _, _⟩ |
            ⟨_, _, helperDepth, _, _, _⟩
          · exact entry
          · omega
        subst f
        exact Or.inr ⟨b, List.mem_of_find?_eq_some found, [], by simp,
          by simpa only [found_id found] using three,
          by simpa only [found_id found] using eight⟩
    · exact Or.inl zero
  | @plain f fc d saved s rest ir env post previous run ih =>
    rcases ih with nonzero | ⟨b,member,pre,equation,three,eight⟩
    · exact Or.inl nonzero
    · exact Or.inr ⟨b,member,pre ++ [s],
        by simpa only [List.append_assoc, List.singleton_append] using equation,
        three,eight⟩
  | @syscall f fc d saved dst sym args rest ir env rv mem' env' previous run ih =>
    rcases ih with nonzero | ⟨b,member,pre,equation,three,eight⟩
    · exact Or.inl nonzero
    · exact Or.inr ⟨b,member,pre ++ [.syscall dst sym args],
        by simpa only [List.append_assoc, List.singleton_append] using equation,
        three,eight⟩
  | callee => exact Or.inl (by omega)
  | @resume f fc d saved dst name args rest ir env hf fuel rv mem' env' previous found arity run ih =>
    rcases ih with nonzero | ⟨b,member,pre,equation,three,eight⟩
    · exact Or.inl nonzero
    · exact Or.inr ⟨b,member,pre ++ [.call dst name args],
        by simpa only [List.append_assoc, List.singleton_append] using equation,
        three,eight⟩
  | @jump f fc d saved bid ir env b fuel post env' tgt args tb previous found run jump target arity ih =>
    by_cases zero : d = 0
    · subst d
      have finalReach := Reach.jump previous found run jump target arity
      rcases MachineParserCount.reached layout finalReach with nonzero | facts
      · exact False.elim (nonzero rfl)
      · exact Or.inr facts
    · exact Or.inl zero

/-- The original guarded account count remains attached to the exact entry
block and statement prefix containing a reached cursor call. -/
theorem reached_cursor_origin {x : LowerObservation.Input} {specs ixLen}
    {f : Func} {fc : FuncCert} {saved : List (UInt64 × Nat × Nat)}
    {ir : IRState} {env : SvmMeta} {dst : Option VReg}
    {args : Array VReg} {rest : List Stmt}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_0_" args :: rest)) ir env) :
    ∃ b ∈ program.entry.blocks.toList, ∃ pre,
      b.stmts.toList = pre ++ Stmt.call dst "fn_0_" args :: rest ∧
      (b.id = 19 → 3 ≤ specs.length) ∧
      (b.id = 102 → 8 ≤ specs.length) := by
  rcases reached layout reach with impossible | facts
  · exact False.elim (impossible rfl)
  · exact facts

end VaultV1.Proofs.MachineCursorChainCount
