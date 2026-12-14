import VaultV1.Proofs.MachineKeySource309Reach

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineKeyEq309Region
open ArtifactMachine MachineKeySource309Facts MachineKeySource309Certificate

def need : Stmt → Bool
  | .call _ "fn_1_" args => args == #[328,309] || args == #[347,309]
  | _ => false

def checkStmts (fs : Bool) : List Stmt → Bool
  | [] => true
  | s :: rest => (!need s || fs) && checkStmts (transfer fs s) rest

theorem checked : program.entry.blocks.toList.all
    (fun b => checkStmts (facts b.id) b.stmts.toList) = true := by decide +kernel

private theorem at_prefix (fs : Bool) (pre : List Stmt) (s : Stmt)
    (rest : List Stmt) (check : checkStmts fs (pre ++ s :: rest) = true)
    (needed : need s = true) : blockTransfer fs pre = true := by
  induction pre generalizing fs with
  | nil =>
    have first := (Bool.and_eq_true_iff.mp check).1
    simpa [needed, blockTransfer] using first
  | cons a pre ih =>
    exact ih (transfer fs a) (Bool.and_eq_true_iff.mp check).2

theorem region309 {x : LowerObservation.Input} {specs ixLen f fc saved ir env}
    {dst : Option VReg} {args : Array VReg} {rest : List Stmt}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_1_" args :: rest)) ir env)
    (site : args = #[328,309] ∨ args = #[347,309]) :
    MachineHelperBounds.Region x.initStackSp (ir.vregs 309) 32 := by
  have needed : need (.call dst "fn_1_" args) = true := by
    rcases site with rfl | rfl <;> simp [need]
  rcases MachineKeySource309Reach.reached reach with impossible |
    ⟨b,member,pre,equation,knownAtPrefix⟩
  · exact False.elim (impossible rfl)
  · have check := List.all_eq_true.mp checked b member
    rw [equation] at check
    have selected := at_prefix _ pre _ rest check needed
    have value := knownAtPrefix selected
    change ir.vregs 309 = ir.vregs 176 + Proofs.signExt32 8 at value
    rcases MachineSlotReach.reached layout reach with impossible |
      ⟨b',member',pre',equation',slotKnown⟩
    · exact False.elim (impossible rfl)
    · have statement : Stmt.call dst "fn_1_" args ∈ b'.stmts.toList := by
        rw [equation']
        simp
      have allBlock := List.all_eq_true.mp MachineKeyCopySource.checked b' member'
      have allStmt := List.all_eq_true.mp allBlock _ statement
      have rootMember : 176 ∈ MachineKeyCopySource.slotRequired
          (.call dst "fn_1_" args) := by
        rcases site with rfl | rfl <;> simp [MachineKeyCopySource.slotRequired,
          MachineKeyCopySource.slotRoot]
      have selectedRoot := List.all_eq_true.mp allStmt 176 rootMember
      have slot := slotKnown 176 (List.contains_iff_mem.mp selectedRoot)
      have window := MachineKeySlotRegion.slot_key layout headroom
        (i := MachineSlotSeeds.slotIndex 176) (offset := 8)
        (Nat.le_of_lt slot.2) (by omega)
      rw [value, show Proofs.signExt32 8 = UInt64.ofNat 8 by decide, slot.1]
      exact window

theorem account_pair {x : LowerObservation.Input} {specs ixLen f fc saved ir env}
    {dst : Option VReg} {rest : List Stmt}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_1_" #[328,309] :: rest)) ir env) :
    MachineHelperBounds.Region x.initStackSp (ir.vregs 328) 32 ∧
    MachineHelperBounds.Region x.initStackSp (ir.vregs 309) 32 := by
  exact ⟨MachineKeyEqDirectRegion.slot_source (r := 328) (root := 171)
      (imm := 40) (offset := 40) layout headroom reach
      (by simp [MachineScalarSites.required])
      (by simp [MachineKeyEqDirectRegion.slotRequired]) (by decide) (by omega),
    region309 layout headroom reach (Or.inl rfl)⟩

theorem vault_pair {x : LowerObservation.Input} {specs ixLen f fc saved ir env}
    {dst : Option VReg} {rest : List Stmt}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_1_" #[347,309] :: rest)) ir env) :
    MachineHelperBounds.Region x.initStackSp (ir.vregs 347) 32 ∧
    MachineHelperBounds.Region x.initStackSp (ir.vregs 309) 32 := by
  exact ⟨MachineKeyEqDirectRegion.first_account_source
      (r := 347) (imm := 48) (offset := 40)
      layout headroom reach (by simp [MachineScalarSites.required])
      (by decide) (by omega),
    region309 layout headroom reach (Or.inr rfl)⟩

end VaultV1.Proofs.MachineKeyEq309Region
