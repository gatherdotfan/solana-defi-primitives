import VaultV1.Proofs.MachineSysvarMarker
open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineSysvarLength
open ArtifactMachine

def lengthBlock : Block :=
  { id := 152, stmts := #[.load .b8 257 177 80, .constImm 258 4],
    term := .brCmpImm .ult 257 4 326 #[192] 154 #[] }
def readBlock : Block :=
  { id := 154, stmts := #[.binImm .add64 261 177 88, .load .b2 262 177 88,
      .binImm .add64 263 257 (-2), .binOp .add64 264 261 263, .load .b2 265 264 0],
    term := .brCmp .uge 265 262 326 #[192] 156 #[] }

theorem actual_length : findBlock? program.entry.blocks.toList 152 = some lengthBlock := rfl
theorem actual_read : findBlock? program.entry.blocks.toList 154 = some readBlock := rfl

def checkBlock (b : Block) : Bool :=
  (b.id != 154 || b.stmts.toList.all (fun s => s.defReg? != some 257)) &&
  b.term.succs.toList.all (fun t => t != 154 || b.id == 152)

theorem checked : program.entry.blocks.toList.all checkBlock = true := by decide +kernel

def Facts (specs : List SerializedAccSpec) (ir : IRState) : Prop :=
  ∃ inside : 7 < specs.length, (specs[7]'inside).isDup = false ∧
    ir.vregs 257 = (specs[7]'inside).dataLen ∧ 4 ≤ (specs[7]'inside).dataLen.toNat

def Holds (specs : List SerializedAccSpec) (depth : Nat) (loc : Location) (ir : IRState) : Prop :=
  depth ≠ 0 ∨ match loc with
  | .block bid => bid = 154 → Facts specs ir
  | .stmts ss => ∃ b ∈ program.entry.blocks.toList, ∃ pre,
      b.stmts.toList = pre ++ ss ∧ (b.id = 154 → Facts specs ir)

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

private theorem step {specs d s rest ir post}
    (held : Holds specs d (.stmts (s :: rest)) ir)
    (effect : s.defReg? ≠ some 257 → post.vregs 257 = ir.vregs 257) :
    Holds specs d (.stmts rest) post := by
  rcases held with nonzero | ⟨b, member, pre, equation, state⟩
  · exact Or.inl nonzero
  · refine Or.inr ⟨b, member, pre ++ [s], ?_, ?_⟩
    · simpa only [List.append_assoc, List.singleton_append] using equation
    · intro isRead
      have statement : s ∈ b.stmts.toList := by rw [equation]; simp
      have blockCheck := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked b member)).1
      have stmts : b.stmts.toList.all (fun s => s.defReg? != some 257) = true := by simpa [isRead] using blockCheck
      have absent : s.defReg? ≠ some 257 := by simpa using List.all_eq_true.mp stmts s statement
      obtain ⟨inside, full, value, lower⟩ := state isRead
      exact ⟨inside, full, (effect absent).trans value, lower⟩

private theorem returned (ir : IRState) (dst : Option VReg) (value : UInt64)
    (mem : UInt64 → UInt8) (different : dst ≠ some 257) :
    (retState ir dst value mem).vregs 257 = ir.vregs 257 := by
  cases dst with
  | none => rfl
  | some d =>
    have ne : 257 ≠ d := by intro eq; exact different (by simp [eq])
    simp only [retState, IRState.setVReg_ne _ d 257 _ ne, IRState.setMem_vregs]

/-- The trailing-index block receives the original full sysvar account length,
and the real minimum-length guard establishes that subtraction by two is safe. -/
theorem reached {x : LowerObservation.Input} {specs ixLen f fc depth saved loc ir env}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (reach : Reach program entryCert helperCerts x f fc depth saved loc ir env) :
    Holds specs depth loc ir := by
  induction reach with
  | entry => exact Or.inr (by simp)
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
        simpa only [found_id found] using held
    · exact Or.inl zero
  | @plain f fc d saved s rest ir env post previous run ih =>
    exact step ih (fun absent => evalIRStmt_vreg_of_defReg_ne _ _ _ _ absent run)
  | @syscall f fc d saved dst sym args rest ir env rv mem' env' previous run ih =>
    exact step ih (fun absent => returned ir dst rv mem' absent)
  | callee => exact Or.inl (by omega)
  | @resume f fc d saved dst name args rest ir env hf fuel rv mem' env' previous found arity run ih =>
    exact step ih (fun absent => returned ir dst rv mem' absent)
  | @jump f fc d saved bid ir env b fuel post env' tgt args tb previous found run jump target arity ih =>
    by_cases zero : d = 0
    · subst d
      have func : f = program.entry := by
        rcases MachineReach.shape previous with ⟨func, _, _, _, _⟩ | ⟨_, _, helperDepth, _, _, _⟩
        · exact func
        · omega
      subst f
      apply Or.inr
      intro isRead
      subst tgt
      have edges := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked b
        (List.mem_of_find?_eq_some found))).2 154 (jump_successor jump)
      have source : bid = 152 := by simpa [found_id found] using edges
      subst bid
      rw [actual_length] at found
      cases found
      rw [actual_read] at target
      cases target
      have marked : 7 < specs.length ∧ x.initMem (accPtr x.ptr specs 7) = 255 := by
        rcases MachineSysvarMarker.reached layout previous with impossible | result
        · exact False.elim (impossible rfl)
        · exact result rfl
      have full := MachineSerializedBounds.full_of_marker layout marked.1 marked.2
      have pointer : ir.vregs 177 = accPtr x.ptr specs 7 := by
        rcases MachineSlotReach.reached layout previous with impossible | result
        · exact False.elim (impossible rfl)
        · exact (result 177 (by decide +kernel)).1
      have memory : ir.mem = x.initMem := by
        rcases MachineExtendedParserMemory.reached previous with impossible | result
        · exact False.elim (impossible rfl)
        · exact result rfl
      have slot := layout.slotsValid 7 marked.1
      simp only [ValidAccSlot, full, Bool.false_eq_true, ↓reduceIte] at slot
      have length : Proofs.loadBytes ir.mem (ir.vregs 177 + Proofs.signExt16 80) .b8 = (specs[7]'marked.1).dataLen := by
        rw [memory, pointer]
        have read := slot.2.2.2.2.2.2.2.1
        rw [svmState_readU64_eq_loadBytes] at read
        exact read
      simp only [lengthBlock, evalIRProgStmts_cons_eq, evalIRStmt, evalIRProgStmts_nil] at run
      cases run
      simp only [lengthBlock, evalIRTerm, CmpOp.evalU64, IRState.setVReg, Nat.reduceBEq, ↓reduceIte, decide_eq_true_eq] at jump
      change (if Proofs.loadBytes ir.mem (ir.vregs 177 + Proofs.signExt16 80) .b8 < 4 then
        IRTermResult.jump 326 #[192] else .jump 154 #[]) = .jump 154 args at jump
      rw [length] at jump
      split at jump
      · cases jump
      · rename_i lower
        have bound : 4 ≤ (specs[7]'marked.1).dataLen.toNat := by
          rw [UInt64.lt_iff_toNat_lt] at lower
          change ¬ _ < 4 at lower
          omega
        refine ⟨marked.1, full, ?_, bound⟩
        simpa only [bindBlockParams, bindParallelVals, readBlock, List.zip_nil_left, Array.toList_empty,
          IRState.setVReg, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] using length
    · exact Or.inl zero

end VaultV1.Proofs.MachineSysvarLength
