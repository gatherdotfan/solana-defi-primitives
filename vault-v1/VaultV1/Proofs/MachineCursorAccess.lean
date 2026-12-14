import VaultV1.Proofs.MachineCursorInvariant
open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineCursorAccess
open ArtifactMachine MachineCursorInvariant

def active (bid : BlockId) : Prop := bid = 0 ∨ bid = 2 ∨ bid = 4

def Holds (x : LowerObservation.Input) (specs : List SerializedAccSpec)
    (depth : Nat) (loc : Location) (ir : IRState) : Prop := depth ≠ 0 ∨ match loc with
  | .block _ => True
  | .stmts ss => ∃ b ∈ program.entry.blocks.toList, ∃ pre,
      b.stmts.toList = pre ++ ss ∧ (active b.id ∨ ir.vregs 6 = afterAccsPtr x.ptr specs)

theorem checked_defs : program.entry.blocks.toList.all
    (fun b => b.stmts.toList.all (fun s => s.defReg? != some 6)) = true := by decide +kernel

private theorem found_id {blocks : List Block} {bid : BlockId} {b : Block}
    (found : findBlock? blocks bid = some b) : b.id = bid := by
  have filtered : (b.id == bid) = true :=
    List.find?_some (p := fun block : Block => block.id == bid) found
  simpa using filtered

private theorem step {x specs d s rest ir post}
    (held : Holds x specs d (.stmts (s :: rest)) ir)
    (effect : s.defReg? ≠ some 6 → post.vregs 6 = ir.vregs 6) :
    Holds x specs d (.stmts rest) post := by
  rcases held with nonzero | ⟨b, member, pre, equation, state⟩
  · exact Or.inl nonzero
  · refine Or.inr ⟨b, member, pre ++ [s], ?_, ?_⟩
    · simpa only [List.append_assoc, List.singleton_append] using equation
    · rcases state with active | value
      · exact Or.inl active
      · have memberStmt : s ∈ b.stmts.toList := by rw [equation]; simp
        have absent : s.defReg? ≠ some 6 := by
          simpa using List.all_eq_true.mp (List.all_eq_true.mp checked_defs b member) s memberStmt
        exact Or.inr ((effect absent).trans value)

private theorem returned (ir : IRState) (dst : Option VReg) (value : UInt64)
    (mem : UInt64 → UInt8) (different : dst ≠ some 6) :
    (retState ir dst value mem).vregs 6 = ir.vregs 6 := by
  cases dst with
  | none => rfl
  | some d =>
    have ne : 6 ≠ d := by intro eq; exact different (by simp [eq])
    simp only [retState, IRState.setVReg_ne _ d 6 _ ne, IRState.setMem_vregs]

/-- The proved trailer pointer survives every actual statement after the loop,
including arbitrary subsequent host effects and helper returns. -/
theorem reached {x : LowerObservation.Input} {specs ixLen f fc depth saved loc ir env}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (reach : Reach program entryCert helperCerts x f fc depth saved loc ir env) :
    Holds x specs depth loc ir := by
  induction reach with
  | entry => exact Or.inr trivial
  | @body f fc d saved bid ir env b previous found ih =>
    by_cases zero : d = 0
    · subst d
      have func : f = program.entry := by
        rcases MachineReach.shape previous with ⟨func, _, _, _, _⟩ | ⟨_, _, helperDepth, _, _, _⟩
        · exact func
        · omega
      subst f
      refine Or.inr ⟨b, List.mem_of_find?_eq_some found, [], by simp, ?_⟩
      by_cases activeBid : active bid
      · exact Or.inl (by simpa only [found_id found] using activeBid)
      · apply Or.inr
        simp only [active, not_or] at activeBid
        exact reached_trailer layout previous activeBid.1 activeBid.2.1 activeBid.2.2
    · exact Or.inl zero
  | @plain f fc d saved s rest ir env post previous run ih =>
    exact step ih (fun absent => evalIRStmt_vreg_of_defReg_ne _ _ _ _ absent run)
  | @syscall f fc d saved dst sym args rest ir env rv mem' env' previous run ih =>
    exact step ih (fun absent => returned ir dst rv mem' absent)
  | callee => exact Or.inl (by omega)
  | @resume f fc d saved dst name args rest ir env hf fuel rv mem' env' previous found arity run ih =>
    exact step ih (fun absent => returned ir dst rv mem' absent)
  | jump => exact Or.inr trivial

def basedOnCursor : Stmt → Bool
  | .load _ _ base _ | .store _ base _ _ | .storeImm _ base _ _ => base == 6
  | _ => false

def fitsCursor : Stmt → Bool
  | .load sz _ base off | .store sz base off _ | .storeImm sz base off _ =>
      if base == 6 then decide (0 ≤ off.toInt ∧ off.toInt + memSizeNat sz ≤ 40) else true
  | _ => true

/-- The two actual cursor accesses occur after the completed parser loop, and
both fit in the original serialized instruction trailer. -/
theorem checked_sites : program.entry.blocks.toList.all (fun b =>
    b.stmts.toList.all (fun s => fitsCursor s &&
      (if b.id == 0 || b.id == 2 || b.id == 4 then !basedOnCursor s else true))) = true := by
  decide +kernel

noncomputable def count : Nat := program.entry.blocks.toList.foldl
  (fun n b => n + (b.stmts.toList.filter basedOnCursor).length) 0

theorem actual_count : count = 2 := by decide +kernel

private theorem byte_bound {x : LowerObservation.Input} {specs ixLen}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (sz : SBPF.MemSize) (off : Int16)
    (fits : 0 ≤ off.toInt ∧ off.toInt + memSizeNat sz ≤ 40)
    (k : Nat) (inside : k < memSizeNat sz) :
    ACC_MEM_LO.toNat ≤ (afterAccsPtr x.ptr specs + Proofs.signExt16 off + UInt64.ofNat k).toNat := by
  have offsetInt : (off.toInt.toNat : Int) = off.toInt := by omega
  have address : afterAccsPtr x.ptr specs + Proofs.signExt16 off + UInt64.ofNat k =
      afterAccsPtr x.ptr specs + UInt64.ofNat (off.toInt.toNat + k) := by
    rw [LowerHelperABI.signExt16_ofInt, ← offsetInt, MachineFrameGeometry.ofInt_nat,
      UInt64.add_assoc, UInt64.ofNat_add]
    simp only [Int.toNat_natCast]
  rw [address]
  exact MachineSerializedBounds.trailer_bytes layout (by omega)

/-- Every actual dynamic access based on register 6 is above account memory.
Its real runtime pointer follows from the original serialization and actual
Reach; neither the pointer value nor successful parsing is assumed. -/
theorem reached_bounds {x : LowerObservation.Input} {specs ixLen f fc saved ir env s rest}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (reach : Reach program entryCert helperCerts x f fc 0 saved (.stmts (s :: rest)) ir env)
    (cursorBased : basedOnCursor s = true) : MachineDynamicAccess.DynamicAccountBounds ir s := by
  rcases reached layout reach with impossible | ⟨b, member, pre, equation, state⟩
  · exact False.elim (impossible rfl)
  · have memberStmt : s ∈ b.stmts.toList := by rw [equation]; simp
    have checked := List.all_eq_true.mp (List.all_eq_true.mp checked_sites b member) s memberStmt
    obtain ⟨fits, postLoop⟩ := Bool.and_eq_true_iff.mp checked
    have value : ir.vregs 6 = afterAccsPtr x.ptr specs := by
      rcases state with activeBid | value
      · rcases activeBid with zero | two | four
        all_goals simp_all
      · exact value
    cases s <;> simp only [basedOnCursor, beq_iff_eq, Bool.false_eq_true] at cursorBased
    all_goals subst cursorBased
    all_goals
      simp only [fitsCursor, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at fits
      intro k inside
      change ACC_MEM_LO.toNat ≤ (ir.vregs 6 + _ + UInt64.ofNat k).toNat
      rw [value]
      exact byte_bound layout _ _ fits k inside

end VaultV1.Proofs.MachineCursorAccess
