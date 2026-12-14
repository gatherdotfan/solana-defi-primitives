import VaultV1.Proofs.MachineKeyProgramRegion

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.ProgramCallRefinement
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.CertifiedAdmissibility
namespace VaultV1.Proofs.MachineKeySlotRegion

/-- A bounded window from an authentic serialized account slot lies outside
compiler spills. The caller separately proves the live register identity. -/
theorem slot_window {x : LowerObservation.Input} {specs ixLen}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    {i offset width : Nat} (inside : i ≤ specs.length)
    (offsetBound : offset + width ≤ 262144) (positive : width > 0) :
    MachineHelperBounds.Region x.initStackSp
      (accPtr x.ptr specs i + UInt64.ofNat offset) width := by
  have ptr := layout.accPtr_toNat inside
  have offsetLe := accOffsetNat_le_total inside
  have above := MachineWideHeadroom.slot_byte layout headroom inside
    (n := offset) (by omega)
  have noWrap : (accPtr x.ptr specs i + UInt64.ofNat offset).toNat + width ≤ 2 ^ 64 := by
    have add := u64_add_ofNat_toNat_noWrap (a := accPtr x.ptr specs i)
      (k := offset) (by
        unfold MachineWideHeadroom.Headroom at headroom
        omega)
    rw [add]
    unfold MachineWideHeadroom.Headroom at headroom
    omega
  exact Or.inl ⟨above,noWrap⟩

/-- Any 32-byte key window at a finite offset from an authentic serialized
account slot lies outside compiler spills. -/
theorem slot_key {x : LowerObservation.Input} {specs ixLen}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    {i offset : Nat} (inside : i ≤ specs.length) (offsetBound : offset + 32 ≤ 262144) :
    MachineHelperBounds.Region x.initStackSp
      (accPtr x.ptr specs i + UInt64.ofNat offset) 32 :=
  slot_window layout headroom inside offsetBound (by omega)

/-- A 32-byte key window wholly inside the caller's 448-byte source workspace
is separated from the compiler spill interval. -/
theorem workspace_key (sp : UInt64) (off : Nat) (fits : off + 32 ≤ 448) :
    MachineHelperBounds.Region sp (sp - 448 + UInt64.ofNat off) 32 :=
  Or.inr ⟨off,rfl,fits⟩

end VaultV1.Proofs.MachineKeySlotRegion
