import VaultV1.Proofs.MachineExtendedParserMemory
open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineSysvarMarker
open ArtifactMachine

def markerBlock : Block :=
  { id := 141, stmts := #[.load .b1 234 177 0],
    term := .brCmpImm .ne 234 255 326 #[192] 144 #[]}

theorem actual_marker : findBlock? program.entry.blocks.toList 141 = some markerBlock := rfl

def active (bid : BlockId) : Bool := [144,146,148,150,152,154].contains bid

def checkEdge (b : Block) (t : BlockId) : Bool :=
  (t != 144 || b.id == 141) && (t == 144 || !active t || active b.id)

theorem checked : program.entry.blocks.toList.all
    (fun b => b.term.succs.toList.all (checkEdge b)) = true := by decide +kernel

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

/-- The nonduplicate marker is authenticated by the executed branch against
original memory, including the preceding real pubkey-equality helper calls. -/
theorem reached {x : LowerObservation.Input} {specs ixLen f fc depth saved loc ir env}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (reach : Reach program entryCert helperCerts x f fc depth saved loc ir env) :
    depth ≠ 0 ∨ match loc with
    | .block bid => active bid = true → 7 < specs.length ∧ x.initMem (accPtr x.ptr specs 7) = 255
    | .stmts _ => True := by
  induction reach with
  | entry => exact Or.inr (by simp [active])
  | body => exact Or.inr trivial
  | plain => exact Or.inr trivial
  | syscall => exact Or.inr trivial
  | resume => exact Or.inr trivial
  | callee => exact Or.inl (by omega)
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
      · apply Or.inr
        intro relevant
        have edges := List.all_eq_true.mp (List.all_eq_true.mp checked b
          (List.mem_of_find?_eq_some found)) tgt (jump_successor jump)
        by_cases initial : tgt = 144
        · subst tgt
          have source : bid = 141 := by simpa [checkEdge, found_id found] using (Bool.and_eq_true_iff.mp edges).1
          subst bid
          rw [actual_marker] at found
          cases found
          have root : ir.vregs 177 = accPtr x.ptr specs 7 ∧ 7 < specs.length := by
            rcases MachineSlotReach.reached layout previous with impossible | result
            · exact False.elim (impossible rfl)
            · exact result 177 (by decide +kernel)
          have memory : ir.mem = x.initMem := by
            rcases MachineExtendedParserMemory.reached previous with impossible | result
            · exact False.elim (impossible rfl)
            · exact result (by rfl)
          simp only [markerBlock, evalIRProgStmts_cons_eq, evalIRStmt, evalIRProgStmts_nil] at run
          cases run
          simp only [markerBlock, evalIRTerm, CmpOp.evalU64, IRState.setVReg_same] at jump
          change (if Proofs.loadBytes ir.mem (ir.vregs 177 + Proofs.signExt16 0) .b1 != 255 then
            IRTermResult.jump 326 #[192] else .jump 144 #[]) = .jump 144 args at jump
          split at jump
          · cases jump
          · rename_i eq
            have eq : Proofs.loadBytes ir.mem (ir.vregs 177 + Proofs.signExt16 0) .b1 = 255 := by simpa using eq
            refine ⟨root.2, ?_⟩
            rw [memory, root.1] at eq
            have natEq := congrArg UInt64.toNat eq
            change (x.initMem (accPtr x.ptr specs 7 + 0)).toUInt64.toNat = 255 at natEq
            simp only [UInt64.add_zero, UInt8.toNat_toUInt64] at natEq
            exact UInt8.toNat_inj.mp natEq
        · have sourceActive : active bid = true := by
            simpa [checkEdge, initial, relevant, found_id found] using (Bool.and_eq_true_iff.mp edges).2
          exact held sourceActive
    · exact Or.inl zero

end VaultV1.Proofs.MachineSysvarMarker
