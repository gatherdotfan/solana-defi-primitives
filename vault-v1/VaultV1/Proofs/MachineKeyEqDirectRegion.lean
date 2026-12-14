import VaultV1.Proofs.MachineKeyEqCoreRegions

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineKeyEqDirectRegion
open ArtifactMachine

def slotRequired : Stmt → List VReg
  | .call _ "fn_1_" args =>
    if args == #[82,61] then [34]
    else if args == #[99,100] then [34,35]
    else if args == #[103,100] then [34,35]
    else if args == #[520,505] then [172]
    else if args == #[328,309] then [171]
    else if args == #[105,106] || args == #[108,106] ||
      args == #[111,106] then [34]
    else []
  | _ => []

theorem checked : program.entry.blocks.toList.all (fun b =>
    b.stmts.toList.all (fun s => (slotRequired s).all
      (fun r => (MachineSlotCertificate.facts b.id).contains r))) = true := by
  decide +kernel

theorem slot_source {x : LowerObservation.Input} {specs ixLen f fc saved ir env}
    {dst : Option VReg} {args : Array VReg} {rest : List Stmt}
    {r root : VReg} {imm : Int32} {offset : Nat}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_1_" args :: rest)) ir env)
    (formulaMember : MachineScalarFacts.Formula.imm r .add64 root imm ∈
      MachineScalarSites.required (.call dst "fn_1_" args))
    (slotMember : root ∈ slotRequired (.call dst "fn_1_" args))
    (immediate : Proofs.signExt32 imm = UInt64.ofNat offset)
    (fits : offset + 32 ≤ 262144) :
    MachineHelperBounds.Region x.initStackSp (ir.vregs r) 32 := by
  have formula := MachineScalarSites.reached reach _ formulaMember
  change ir.vregs r = ir.vregs root + Proofs.signExt32 imm at formula
  rcases MachineSlotReach.reached layout reach with impossible |
    ⟨b,member,pre,equation,known⟩
  · exact False.elim (impossible rfl)
  · have statement : Stmt.call dst "fn_1_" args ∈ b.stmts.toList := by
      rw [equation]
      simp
    have allBlock := List.all_eq_true.mp checked b member
    have allStmt := List.all_eq_true.mp allBlock _ statement
    have selected := List.all_eq_true.mp allStmt root slotMember
    have slot := known root (List.contains_iff_mem.mp selected)
    have window := MachineKeySlotRegion.slot_key layout headroom
      (i := MachineSlotSeeds.slotIndex root) (offset := offset)
      (Nat.le_of_lt slot.2) fits
    rw [formula, immediate, slot.1]
    exact window

theorem first_account_source {x : LowerObservation.Input}
    {specs ixLen f fc saved ir env} {dst : Option VReg}
    {args : Array VReg} {rest : List Stmt}
    {r : VReg} {imm : Int32} {offset : Nat}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_1_" args :: rest)) ir env)
    (formulaMember : MachineScalarFacts.Formula.imm r .add64 0 imm ∈
      MachineScalarSites.required (.call dst "fn_1_" args))
    (immediate : Proofs.signExt32 imm = UInt64.ofNat (8 + offset))
    (fits : offset + 32 ≤ 262144) :
    MachineHelperBounds.Region x.initStackSp (ir.vregs r) 32 := by
  have formula := MachineScalarSites.reached reach _ formulaMember
  change ir.vregs r = ir.vregs 0 + Proofs.signExt32 imm at formula
  have root : ir.vregs 0 = x.ptr := by
    rcases MachineInputRegister.reached reach with impossible | result
    · exact False.elim (impossible rfl)
    · exact result
  have window := MachineKeySlotRegion.slot_key layout headroom
    (i := 0) (offset := offset) (Nat.zero_le specs.length) fits
  have address : x.ptr + UInt64.ofNat (8 + offset) =
      accPtr x.ptr specs 0 + UInt64.ofNat offset := by
    rw [SourceLayout.first_account, UInt64.ofNat_add, UInt64.add_assoc]
    rfl
  rw [formula,root,immediate,address]
  exact window

theorem two_account_keys {x : LowerObservation.Input} {specs ixLen f fc saved ir env}
    {dst : Option VReg} {rest : List Stmt}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_1_" #[99,100] :: rest)) ir env) :
    MachineHelperBounds.Region x.initStackSp (ir.vregs 99) 32 ∧
    MachineHelperBounds.Region x.initStackSp (ir.vregs 100) 32 := by
  exact ⟨slot_source (r := 99) (root := 34) (imm := 8) (offset := 8)
      layout headroom reach (by simp [MachineScalarSites.required])
      (by simp [slotRequired]) (by decide) (by omega),
    slot_source (r := 100) (root := 35) (imm := 8) (offset := 8)
      layout headroom reach (by simp [MachineScalarSites.required])
      (by simp [slotRequired]) (by decide) (by omega)⟩

theorem stored_owner_and_account {x : LowerObservation.Input}
    {specs ixLen f fc saved ir env} {dst : Option VReg} {rest : List Stmt}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_1_" #[103,100] :: rest)) ir env) :
    MachineHelperBounds.Region x.initStackSp (ir.vregs 103) 32 ∧
    MachineHelperBounds.Region x.initStackSp (ir.vregs 100) 32 := by
  exact ⟨slot_source (r := 103) (root := 34) (imm := 192) (offset := 192)
      layout headroom reach (by simp [MachineScalarSites.required])
      (by simp [slotRequired]) (by decide) (by omega),
    slot_source (r := 100) (root := 35) (imm := 8) (offset := 8)
      layout headroom reach (by simp [MachineScalarSites.required])
      (by simp [slotRequired]) (by decide) (by omega)⟩

theorem first_stored_key {x : LowerObservation.Input} {specs ixLen f fc saved ir env}
    {dst : Option VReg} {rest : List Stmt}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_1_" #[105,106] :: rest)) ir env) :
    MachineHelperBounds.Region x.initStackSp (ir.vregs 105) 32 ∧
    MachineHelperBounds.Region x.initStackSp (ir.vregs 106) 32 := by
  exact ⟨slot_source (r := 105) (root := 34) (imm := 96) (offset := 96)
      layout headroom reach (by simp [MachineScalarSites.required])
      (by simp [slotRequired]) (by decide) (by omega),
    first_account_source (r := 106) (imm := 16) (offset := 8)
      layout headroom reach (by simp [MachineScalarSites.required])
      (by decide) (by omega)⟩

theorem second_stored_key {x : LowerObservation.Input} {specs ixLen f fc saved ir env}
    {dst : Option VReg} {rest : List Stmt}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_1_" #[108,106] :: rest)) ir env) :
    MachineHelperBounds.Region x.initStackSp (ir.vregs 108) 32 ∧
    MachineHelperBounds.Region x.initStackSp (ir.vregs 106) 32 := by
  exact ⟨slot_source (r := 108) (root := 34) (imm := 128) (offset := 128)
      layout headroom reach (by simp [MachineScalarSites.required])
      (by simp [slotRequired]) (by decide) (by omega),
    first_account_source (r := 106) (imm := 16) (offset := 8)
      layout headroom reach (by simp [MachineScalarSites.required])
      (by decide) (by omega)⟩

theorem third_stored_key {x : LowerObservation.Input} {specs ixLen f fc saved ir env}
    {dst : Option VReg} {rest : List Stmt}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_1_" #[111,106] :: rest)) ir env) :
    MachineHelperBounds.Region x.initStackSp (ir.vregs 111) 32 ∧
    MachineHelperBounds.Region x.initStackSp (ir.vregs 106) 32 := by
  exact ⟨slot_source (r := 111) (root := 34) (imm := 160) (offset := 160)
      layout headroom reach (by simp [MachineScalarSites.required])
      (by simp [slotRequired]) (by decide) (by omega),
    first_account_source (r := 106) (imm := 16) (offset := 8)
      layout headroom reach (by simp [MachineScalarSites.required])
      (by decide) (by omega)⟩

theorem program_key {x : LowerObservation.Input} {specs ixLen f fc saved ir env}
    {dst : Option VReg} {rest : List Stmt}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_1_" #[595,212] :: rest)) ir env) :
    MachineHelperBounds.Region x.initStackSp (ir.vregs 595) 32 ∧
    MachineHelperBounds.Region x.initStackSp (ir.vregs 212) 32 := by
  exact ⟨first_account_source (r := 595) (imm := 48) (offset := 40)
      layout headroom reach (by simp [MachineScalarSites.required])
      (by decide) (by omega),
    MachineKeyProgramRegion.reached_argument layout reach (by decide +kernel +revert)⟩

end VaultV1.Proofs.MachineKeyEqDirectRegion
