import VaultV1.Proofs.MachineKeyStackReach

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineKeyEqStackRegions
open ArtifactMachine MachineKeyStackFacts MachineKeyStackCertificate

def need505 : Stmt → Bool
  | .call _ "fn_1_" args => args == #[520,505] || args == #[530,505]
  | _ => false

def need535 : Stmt → Bool
  | .call _ "fn_1_" args => args == #[543,535]
  | _ => false

def checkStmts (need : Stmt → Bool) (r : VReg) (off : Int16)
    (fs : Bool) : List Stmt → Bool
  | [] => true
  | s :: rest => (!need s || fs) && checkStmts need r off (transfer r off fs s) rest

theorem checked505 : program.entry.blocks.toList.all
    (fun b => checkStmts need505 505 (-304) (facts505 b.id) b.stmts.toList) = true := by
  decide +kernel

theorem checked535 : program.entry.blocks.toList.all
    (fun b => checkStmts need535 535 (-208) (facts535 b.id) b.stmts.toList) = true := by
  decide +kernel

private theorem at_prefix (need : Stmt → Bool) (r : VReg) (off : Int16)
    (fs : Bool) (pre : List Stmt) (s : Stmt) (rest : List Stmt)
    (check : checkStmts need r off fs (pre ++ s :: rest) = true)
    (needed : need s = true) : blockTransfer r off fs pre = true := by
  induction pre generalizing fs with
  | nil =>
    have first := (Bool.and_eq_true_iff.mp check).1
    simpa [needed, blockTransfer] using first
  | cons a pre ih =>
    exact ih (transfer r off fs a) (Bool.and_eq_true_iff.mp check).2

private theorem reached_value {x : LowerObservation.Input} {f fc saved ir env}
    {s : Stmt} {rest : List Stmt} (need : Stmt → Bool)
    (r : VReg) (off : Int16) (facts : BlockId → Bool)
    (dataflow : facts 0 = false ∧
      program.entry.blocks.toList.all (checkBlock r off facts) = true)
    (sites : program.entry.blocks.toList.all
      (fun b => checkStmts need r off (facts b.id) b.stmts.toList) = true)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (s :: rest)) ir env) (needed : need s = true) :
    ir.vregs r = x.initStackSp + Proofs.signExt16 off := by
  rcases MachineKeyStackReach.reached r off facts dataflow reach with impossible |
    ⟨b,member,pre,equation,knownAtPrefix⟩
  · exact False.elim (impossible rfl)
  · have check := List.all_eq_true.mp sites b member
    rw [equation] at check
    have selected := at_prefix need r off _ pre s rest check needed
    have value := knownAtPrefix selected
    have stack : ir.stackPtr = x.initStackSp := by
      rcases MachineReach.shape reach with ⟨_,_,_,_,result⟩ |
        ⟨_,_,depthOne,_,_,_⟩
      · exact result
      · omega
    simpa [MachineKeyStackFacts.known, stack] using value

private theorem arithmetic (sp : UInt64) (off : Int16) (workspaceOff : Nat)
    (signed : Proofs.signExt16 off = UInt64.ofInt ((workspaceOff : Int) - 448)) :
    sp + Proofs.signExt16 off = sp - 448 + UInt64.ofNat workspaceOff := by
  have intEq : (workspaceOff : Int) - 448 = -448 + workspaceOff := by omega
  rw [signed, intEq, UInt64.ofInt_add, MachineFrameGeometry.ofInt_nat]
  have neg : UInt64.ofInt (-448) = -(448 : UInt64) := by decide +kernel
  rw [neg, UInt64.sub_eq_add_neg, UInt64.add_assoc]

theorem region505 {x : LowerObservation.Input} {f fc saved ir env}
    {dst : Option VReg} {args : Array VReg} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_1_" args :: rest)) ir env)
    (use : args = #[520,505] ∨ args = #[530,505]) :
    MachineHelperBounds.Region x.initStackSp (ir.vregs 505) 32 := by
  have needed : need505 (.call dst "fn_1_" args) = true := by
    rcases use with rfl | rfl <;> simp [need505]
  have value := reached_value need505 505 (-304) facts505
    MachineKeyStackCertificate.checked505 checked505 reach needed
  have signed : Proofs.signExt16 (-304) = UInt64.ofInt ((144 : Int) - 448) := by decide
  rw [value, arithmetic x.initStackSp (-304) 144 signed]
  exact MachineKeySlotRegion.workspace_key x.initStackSp 144 (by decide)

theorem region535 {x : LowerObservation.Input} {f fc saved ir env}
    {dst : Option VReg} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_1_" #[543,535] :: rest)) ir env) :
    MachineHelperBounds.Region x.initStackSp (ir.vregs 535) 32 := by
  have value := reached_value need535 535 (-208) facts535
    MachineKeyStackCertificate.checked535 checked535 reach (by simp [need535])
  have signed : Proofs.signExt16 (-208) = UInt64.ofInt ((240 : Int) - 448) := by decide
  rw [value, arithmetic x.initStackSp (-208) 240 signed]
  exact MachineKeySlotRegion.workspace_key x.initStackSp 240 (by decide)

theorem second_account_workspace {x : LowerObservation.Input}
    {specs ixLen f fc saved ir env} {dst : Option VReg} {rest : List Stmt}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_1_" #[520,505] :: rest)) ir env) :
    MachineHelperBounds.Region x.initStackSp (ir.vregs 520) 32 ∧
    MachineHelperBounds.Region x.initStackSp (ir.vregs 505) 32 := by
  exact ⟨MachineKeyEqDirectRegion.slot_source (r := 520) (root := 172)
      (imm := 8) (offset := 8) layout headroom reach
      (by simp [MachineScalarSites.required])
      (by simp [MachineKeyEqDirectRegion.slotRequired]) (by decide) (by omega),
    region505 reach (Or.inl rfl)⟩

theorem first_account_workspace {x : LowerObservation.Input}
    {specs ixLen f fc saved ir env} {dst : Option VReg} {rest : List Stmt}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_1_" #[530,505] :: rest)) ir env) :
    MachineHelperBounds.Region x.initStackSp (ir.vregs 530) 32 ∧
    MachineHelperBounds.Region x.initStackSp (ir.vregs 505) 32 := by
  exact ⟨MachineKeyCopySource.source (name := "fn_1_")
      (args := #[530,505]) (r := 530) (root := 171)
      layout headroom reach
      (by simp [MachineKeySourceSites.required, MachineKeySourceCertificate.formula])
      (by simp [MachineKeyCopySource.slotRequired, MachineKeyCopySource.slotRoot]),
    region505 reach (Or.inr rfl)⟩

theorem vault_workspace {x : LowerObservation.Input}
    {specs ixLen f fc saved ir env} {dst : Option VReg} {rest : List Stmt}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_1_" #[543,535] :: rest)) ir env) :
    MachineHelperBounds.Region x.initStackSp (ir.vregs 543) 32 ∧
    MachineHelperBounds.Region x.initStackSp (ir.vregs 535) 32 := by
  exact ⟨MachineKeyEqDirectRegion.first_account_source
      (r := 543) (imm := 16) (offset := 8)
      layout headroom reach (by simp [MachineScalarSites.required])
      (by decide) (by omega),
    region535 reach⟩

end VaultV1.Proofs.MachineKeyEqStackRegions
