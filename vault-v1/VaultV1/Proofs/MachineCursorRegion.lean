import VaultV1.Proofs.MachineLinkedAccessFrontier
import VaultV1.Proofs.MachineCursorInvariant

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.ProgramCallRefinement
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.CertifiedAdmissibility
namespace VaultV1.Proofs.MachineCursorRegion
open ArtifactMachine

/-- Any canonical serialized slot has enough authenticated account memory for
the two loads in the outlined cursor helper. -/
theorem slot_region {x : LowerObservation.Input} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (layout : ValidSerializedInput
      ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    {i : Nat} (inside : i < specs.length) :
    MachineHelperBounds.Region x.initStackSp (accPtr x.ptr specs i) 88 := by
  have position := layout.accPtr_toNat (Nat.le_of_lt inside)
  have offset := accOffsetNat_le_total (Nat.le_of_lt inside)
  have room : (accPtr x.ptr specs i).toNat + 88 ≤ 2 ^ 64 := by
    unfold MachineWideHeadroom.Headroom at headroom
    omega
  exact Or.inl ⟨by have lower := layout.aboveAccLo; omega, room⟩

/-- At the actual account-traversal loop, the nextCursor call argument points
to a complete serialized account slot in authenticated account memory. -/
theorem loop_argument {x : LowerObservation.Input} {specs : List SerializedAccSpec}
    {ixLen : UInt64} {f : Func} {fc : FuncCert}
    {saved : List (UInt64 × Nat × Nat)} {ir : IRState} {env : SvmMeta}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc 0 saved (.block 4) ir env) :
    ∃ i, i < specs.length ∧ ir.vregs 6 = accPtr x.ptr specs i ∧
      MachineHelperBounds.Region x.initStackSp (ir.vregs 6) 88 := by
  have invariant := MachineCursorInvariant.reached layout reach
  rcases invariant with impossible | held
  · exact False.elim (impossible rfl)
  have loop : MachineCursorInvariant.Loop x specs ir true := by
    simpa [MachineCursorInvariant.BlockInvariant] using held
  obtain ⟨_,i,le,strict,ptr,_⟩ := loop
  have inside : i < specs.length := strict rfl
  refine ⟨i,inside,ptr,?_⟩
  rw [ptr]
  exact slot_region layout headroom inside

/-- Both guarded fixed-count parser chains begin at authentic slot zero. -/
theorem chain_first_argument {x : LowerObservation.Input} {specs : List SerializedAccSpec}
    {ixLen : UInt64} {f : Func} {fc : FuncCert}
    {saved : List (UInt64 × Nat × Nat)} {bid : BlockId}
    {ir : IRState} {env : SvmMeta}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (chainBlock : bid = 19 ∨ bid = 102)
    (reach : Reach program entryCert helperCerts x f fc 0 saved (.block bid) ir env) :
    ir.vregs 5 = accPtr x.ptr specs 0 ∧
      MachineHelperBounds.Region x.initStackSp (ir.vregs 5) 88 := by
  have enough : 0 < specs.length := by
    rcases MachineParserCount.reached layout reach with impossible | both
    · exact False.elim (impossible rfl)
    · rcases chainBlock with rfl | rfl
      · have count := both.1 rfl; omega
      · have count := both.2 rfl; omega
  have ptr := MachineFirstAccount.reached_first reach
    (by rcases chainBlock with rfl | rfl <;> decide) specs
  have position := layout.accPtr_toNat (Nat.zero_le specs.length)
  have offset := accOffsetNat_le_total (Nat.zero_le specs.length)
  have room : (accPtr x.ptr specs 0).toNat + 88 ≤ 2 ^ 64 := by
    unfold MachineWideHeadroom.Headroom at headroom
    omega
  refine ⟨ptr,Or.inl ?_⟩
  rw [ptr]
  exact ⟨by have lower := layout.aboveAccLo; omega, room⟩

/-- The actual nextCursor helper receives the authenticated loop pointer in
its parameter register when called from the initial traversal block. -/
theorem loop_helper_start {x : LowerObservation.Input} {specs : List SerializedAccSpec}
    {ixLen : UInt64} {f : Func} {fc : FuncCert}
    {saved : List (UInt64 × Nat × Nat)} {ir : IRState} {env : SvmMeta}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc 0 saved (.block 4) ir env) :
    MachineHelperBounds.Region x.initStackSp
      ((initFuncIRState MachineCursorHelper.cursorFunction ([6].map ir.vregs)
        ir.mem (ir.stackPtr + 4096) ir.rodataBase ir.rodataBytes).vregs 0) 88 := by
  obtain ⟨_,_,_,region⟩ := loop_argument layout headroom reach
  simpa [initFuncIRState, MachineCursorHelper.cursorFunction,
    bindParallelVals, IRState.setVReg] using region

/-- The first call of either fixed-count chain starts with a complete
authenticated account slot in the cursor helper parameter register. -/
theorem chain_first_helper_start {x : LowerObservation.Input}
    {specs : List SerializedAccSpec} {ixLen : UInt64}
    {f : Func} {fc : FuncCert} {saved : List (UInt64 × Nat × Nat)}
    {bid : BlockId} {ir : IRState} {env : SvmMeta}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (chainBlock : bid = 19 ∨ bid = 102)
    (reach : Reach program entryCert helperCerts x f fc 0 saved (.block bid) ir env) :
    MachineHelperBounds.Region x.initStackSp
      ((initFuncIRState MachineCursorHelper.cursorFunction ([5].map ir.vregs)
        ir.mem (ir.stackPtr + 4096) ir.rodataBase ir.rodataBytes).vregs 0) 88 := by
  obtain ⟨_, region⟩ := chain_first_argument layout headroom chainBlock reach
  simpa [initFuncIRState, MachineCursorHelper.cursorFunction,
    bindParallelVals, IRState.setVReg] using region

/-- Every reached ordinary cursor-helper access is spill-safe once its live
parameter points to an authenticated 88-byte region. The other helper base
registers have zero memory width in the actual optimized function. -/
theorem reached_cursor_site {x : LowerObservation.Input}
    {f : Func} {fc : FuncCert} {saved : List (UInt64 × Nat × Nat)}
    {ir : IRState} {env : SvmMeta} {s : Stmt} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc 1 saved
      (.stmts (s :: rest)) ir env)
    (name : f.name = "LeanSVM.AccountView.nextCursor")
    (privateEq : x.privateRegion = MachineFrameGeometry.privateRegion x.initStackSp)
    (room : 568 ≤ x.initStackSp.toNat)
    (below : x.initStackSp.toNat ≤ ACC_MEM_LO.toNat)
    (region : MachineHelperBounds.Region x.initStackSp (ir.vregs 0) 88) :
    stmtMemDisjointFromSpills x.privateRegion ir s := by
  have zeroWidth (base : VReg) (ne : base ≠ 0) :
      MachineHelperBounds.width f base = 0 := by
    simp [MachineHelperBounds.width, name, ne]
  have primary := MachineHelperBounds.region_safe x.initStackSp (ir.vregs 0) 88
    room below region
  apply MachineHelperBounds.reached_helper_site reach
  · intro base
    by_cases eq : base = 0
    · subst base
      simpa [MachineHelperBounds.width, name, privateEq] using primary.2
    · rw [zeroWidth base eq]
      intro a inside
      change (ir.vregs base).toNat ≤ a.toNat ∧
        a.toNat < (ir.vregs base).toNat at inside
      omega
  · intro base
    by_cases eq : base = 0
    · subst base
      simpa [MachineHelperBounds.width, name] using primary.1
    · rw [zeroWidth base eq]
      exact Nat.le_of_lt (ir.vregs base).toNat_lt

end VaultV1.Proofs.MachineCursorRegion
