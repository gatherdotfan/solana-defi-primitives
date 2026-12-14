import VaultV1.Proofs.MachineZeroWordsLoopReach

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.ProgramCallRefinement
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.CertifiedAdmissibility
namespace VaultV1.Proofs.MachineKeyCopyDestination
open ArtifactMachine

/-- A reached optimized copy call with a checked constant input-relative
destination points to a 32-byte canonical first-account key window. -/
private theorem destination {x : LowerObservation.Input} {specs ixLen f fc saved ir env}
    {dst : Option VReg} {args : Array VReg} {rest : List Stmt}
    {r : VReg} {imm : Int32} {offset : Nat}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_4_" args :: rest)) ir env)
    (selected : MachineScalarFacts.Formula.imm r .add64 0 imm ∈
      MachineScalarSites.required (.call dst "fn_4_" args))
    (immediate : Proofs.signExt32 imm = UInt64.ofNat (8 + offset))
    (fits : offset + 32 ≤ 262144) :
    MachineHelperBounds.Region x.initStackSp (ir.vregs r) 32 := by
  have scalar := MachineScalarSites.reached reach _ selected
  change ir.vregs r = ir.vregs 0 + Proofs.signExt32 imm at scalar
  have root : ir.vregs 0 = x.ptr := by
    rcases MachineInputRegister.reached reach with impossible | result
    · exact False.elim (impossible rfl)
    · exact result
  have slot := MachineKeySlotRegion.slot_key layout headroom
    (i := 0) (offset := offset) (Nat.zero_le specs.length) fits
  have address : x.ptr + UInt64.ofNat (8 + offset) =
      accPtr x.ptr specs 0 + UInt64.ofNat offset := by
    rw [SourceLayout.first_account, UInt64.ofNat_add, UInt64.add_assoc]
    rfl
  rw [scalar,root,immediate,address]
  exact slot

theorem first_key {x : LowerObservation.Input} {specs ixLen f fc saved ir env}
    {dst : Option VReg} {rest : List Stmt}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_4_" #[602,228] :: rest)) ir env) :
    MachineHelperBounds.Region x.initStackSp (ir.vregs 602) 32 :=
  destination (r := 602) (imm := 104) (offset := 96)
    layout headroom reach (by simp [MachineScalarSites.required])
    (by decide) (by omega)

theorem second_key {x : LowerObservation.Input} {specs ixLen f fc saved ir env}
    {dst : Option VReg} {rest : List Stmt}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_4_" #[603,229] :: rest)) ir env) :
    MachineHelperBounds.Region x.initStackSp (ir.vregs 603) 32 :=
  destination (r := 603) (imm := 136) (offset := 128)
    layout headroom reach (by simp [MachineScalarSites.required])
    (by decide) (by omega)

theorem third_key {x : LowerObservation.Input} {specs ixLen f fc saved ir env}
    {dst : Option VReg} {rest : List Stmt}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_4_" #[604,231] :: rest)) ir env) :
    MachineHelperBounds.Region x.initStackSp (ir.vregs 604) 32 :=
  destination (r := 604) (imm := 168) (offset := 160)
    layout headroom reach (by simp [MachineScalarSites.required])
    (by decide) (by omega)

theorem fourth_key {x : LowerObservation.Input} {specs ixLen f fc saved ir env}
    {dst : Option VReg} {rest : List Stmt}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_4_" #[606,530] :: rest)) ir env) :
    MachineHelperBounds.Region x.initStackSp (ir.vregs 606) 32 :=
  destination (r := 606) (imm := 200) (offset := 192)
    layout headroom reach (by simp [MachineScalarSites.required])
    (by decide) (by omega)

end VaultV1.Proofs.MachineKeyCopyDestination
