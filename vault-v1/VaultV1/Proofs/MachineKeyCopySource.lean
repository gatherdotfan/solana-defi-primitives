import VaultV1.Proofs.MachineKeySourceSites

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineKeyCopySource
open ArtifactMachine

def slotRoot : VReg → Option VReg
  | 228 => some 173
  | 229 => some 174
  | 231 => some 175
  | 530 => some 171
  | 309 => some 176
  | _ => none

def slotRequired : Stmt → List VReg
  | .call _ "fn_1_" args => args.toList.filterMap slotRoot
  | .call _ "fn_4_" args =>
    if args == #[602,228] then [173]
    else if args == #[603,229] then [174]
    else if args == #[604,231] then [175]
    else if args == #[606,530] then [171]
    else []
  | _ => []

theorem checked : program.entry.blocks.toList.all (fun b =>
    b.stmts.toList.all (fun s => (slotRequired s).all
      (fun r => (MachineSlotCertificate.facts b.id).contains r))) = true := by
  decide +kernel

theorem source {x : LowerObservation.Input} {specs ixLen f fc saved ir env}
    {dst : Option VReg} {name : String} {args : Array VReg} {rest : List Stmt}
    {r root : VReg}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst name args :: rest)) ir env)
    (formulaMember : MachineScalarFacts.Formula.imm r .add64 root 8 ∈
      MachineKeySourceSites.required (.call dst name args))
    (slotMember : root ∈ slotRequired (.call dst name args)) :
    MachineHelperBounds.Region x.initStackSp (ir.vregs r) 32 := by
  have formula := MachineKeySourceSites.reached reach _ formulaMember
  change ir.vregs r = ir.vregs root + Proofs.signExt32 8 at formula
  rcases MachineSlotReach.reached layout reach with impossible | ⟨b, member, pre, equation, known⟩
  · exact False.elim (impossible rfl)
  · have statement : Stmt.call dst name args ∈ b.stmts.toList := by
      rw [equation]
      simp
    have allBlock := List.all_eq_true.mp checked b member
    have allStmt := List.all_eq_true.mp allBlock _ statement
    have selected := List.all_eq_true.mp allStmt root slotMember
    have rootFact : root ∈ MachineSlotCertificate.facts b.id :=
      List.contains_iff_mem.mp selected
    have slot := known root rootFact
    have window := MachineKeySlotRegion.slot_key layout headroom
      (i := MachineSlotSeeds.slotIndex root) (offset := 8)
      (Nat.le_of_lt slot.2) (by omega)
    rw [formula, show Proofs.signExt32 8 = UInt64.ofNat 8 by decide, slot.1]
    exact window

theorem first_key {x : LowerObservation.Input} {specs ixLen f fc saved ir env}
    {dst : Option VReg} {rest : List Stmt}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_4_" #[602,228] :: rest)) ir env) :
    MachineHelperBounds.Region x.initStackSp (ir.vregs 228) 32 :=
  source (r := 228) (root := 173) layout headroom reach (by simp [MachineKeySourceSites.required,
    MachineKeySourceCertificate.formula]) (by simp [slotRequired])

theorem second_key {x : LowerObservation.Input} {specs ixLen f fc saved ir env}
    {dst : Option VReg} {rest : List Stmt}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_4_" #[603,229] :: rest)) ir env) :
    MachineHelperBounds.Region x.initStackSp (ir.vregs 229) 32 :=
  source (r := 229) (root := 174) layout headroom reach (by simp [MachineKeySourceSites.required,
    MachineKeySourceCertificate.formula]) (by simp [slotRequired])

theorem third_key {x : LowerObservation.Input} {specs ixLen f fc saved ir env}
    {dst : Option VReg} {rest : List Stmt}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_4_" #[604,231] :: rest)) ir env) :
    MachineHelperBounds.Region x.initStackSp (ir.vregs 231) 32 :=
  source (r := 231) (root := 175) layout headroom reach (by simp [MachineKeySourceSites.required,
    MachineKeySourceCertificate.formula]) (by simp [slotRequired])

theorem fourth_key {x : LowerObservation.Input} {specs ixLen f fc saved ir env}
    {dst : Option VReg} {rest : List Stmt}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_4_" #[606,530] :: rest)) ir env) :
    MachineHelperBounds.Region x.initStackSp (ir.vregs 530) 32 :=
  source (r := 530) (root := 171) layout headroom reach (by simp [MachineKeySourceSites.required,
    MachineKeySourceCertificate.formula]) (by simp [slotRequired])

end VaultV1.Proofs.MachineKeyCopySource
