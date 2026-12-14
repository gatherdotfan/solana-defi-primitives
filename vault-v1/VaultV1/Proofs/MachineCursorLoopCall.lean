import VaultV1.Proofs.MachineCursorChainCalls

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.ProgramCallRefinement
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.CertifiedAdmissibility
namespace VaultV1.Proofs.MachineCursorLoopCall
open ArtifactMachine

def Holds (x : LowerObservation.Input) (depth : Nat) (loc : Location)
    (ir : IRState) : Prop := depth ≠ 0 ∨ match loc with
  | .block _ => True
  | .stmts ss => ∀ dst rest,
      ss = Stmt.call dst "fn_0_" #[6] :: rest →
      MachineHelperBounds.Region x.initStackSp (ir.vregs 6) 88

/-- The cursor traversal's actual call argument remains in an authenticated
slot region at the exact reached call statement. -/
theorem reached {x : LowerObservation.Input} {specs ixLen f fc depth saved loc ir env}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc depth saved loc ir env) :
    Holds x depth loc ir := by
  induction reach with
  | entry => exact Or.inr trivial
  | @body f fc d saved bid ir env b previous found ih =>
    by_cases zero : d = 0
    · subst d
      apply Or.inr
      intro dst rest equation
      have func : f = program.entry := by
        rcases MachineReach.shape previous with ⟨entry, _, _, _, _⟩ |
          ⟨_, _, helperDepth, _, _, _⟩
        · exact entry
        · omega
      subst f
      have first := List.all_eq_true.mp MachineCursorChainCalls.checked_first b
        (List.mem_of_find?_eq_some found)
      have bidEq : b.id = bid := by
        have filtered : (b.id == bid) = true :=
          List.find?_some (p := fun block : Block => block.id == bid) found
        simpa using filtered
      have block4 : b.id = 4 := by
        simpa [MachineCursorChainCalls.firstGood, equation] using first
      have at4 : bid = 4 := bidEq.symm.trans block4
      subst bid
      rw [block4] at previous
      obtain ⟨_,_,_,region⟩ := MachineCursorRegion.loop_argument layout headroom previous
      exact region
    · exact Or.inl zero
  | @plain f fc d saved s rest ir env post previous run ih =>
    by_cases zero : d = 0
    · subst d
      apply Or.inr
      intro dst tail equation
      cases equation
      have pair := MachineCursorChainCalls.reached_pair previous
      cases s <;> simp [MachineCursorChainCalls.pairGood, evalIRStmt] at pair run
    · exact Or.inl zero
  | @syscall f fc d saved dst sym args rest ir env rv mem' env' previous run ih =>
    by_cases zero : d = 0
    · subst d
      apply Or.inr
      intro nextDst tail equation
      cases equation
      have pair := MachineCursorChainCalls.reached_pair previous
      simp [MachineCursorChainCalls.pairGood] at pair
    · exact Or.inl zero
  | callee => exact Or.inl (by omega)
  | @resume f fc d saved dst name args rest ir env hf fuel rv mem' env' previous found arity run ih =>
    by_cases zero : d = 0
    · subst d
      apply Or.inr
      intro nextDst tail equation
      cases equation
      have pair := MachineCursorChainCalls.reached_pair previous
      obtain ⟨_,_,_,_,_,nextChain,_⟩ := MachineCursorChainCalls.pair_to_chain pair
      simp [MachineCursorChainCalls.chainSources] at nextChain
    · exact Or.inl zero
  | @jump f fc d saved bid ir env b fuel post env' tgt args tb previous found run jump target arity ih =>
    by_cases zero : d = 0
    · exact Or.inr trivial
    · exact Or.inl zero

end VaultV1.Proofs.MachineCursorLoopCall
