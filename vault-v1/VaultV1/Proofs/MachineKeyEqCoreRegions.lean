import VaultV1.Proofs.MachineKeyCopyRegions

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineKeyEqCoreRegions
open ArtifactMachine

theorem first_second {x : LowerObservation.Input} {specs ixLen f fc saved ir env}
    {dst : Option VReg} {rest : List Stmt}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_1_" #[228,229] :: rest)) ir env) :
    MachineHelperBounds.Region x.initStackSp (ir.vregs 228) 32 ∧
    MachineHelperBounds.Region x.initStackSp (ir.vregs 229) 32 := by
  exact ⟨MachineKeyCopySource.source (name := "fn_1_") (r := 228) (root := 173)
      layout headroom reach (by simp [MachineKeySourceSites.required, MachineKeySourceCertificate.formula]) (by simp [MachineKeyCopySource.slotRequired, MachineKeyCopySource.slotRoot]),
    MachineKeyCopySource.source (name := "fn_1_") (r := 229) (root := 174)
      layout headroom reach (by simp [MachineKeySourceSites.required, MachineKeySourceCertificate.formula]) (by simp [MachineKeyCopySource.slotRequired, MachineKeyCopySource.slotRoot])⟩

theorem first_third {x : LowerObservation.Input} {specs ixLen f fc saved ir env}
    {dst : Option VReg} {rest : List Stmt}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_1_" #[228,231] :: rest)) ir env) :
    MachineHelperBounds.Region x.initStackSp (ir.vregs 228) 32 ∧
    MachineHelperBounds.Region x.initStackSp (ir.vregs 231) 32 := by
  exact ⟨MachineKeyCopySource.source (name := "fn_1_") (r := 228) (root := 173)
      layout headroom reach (by simp [MachineKeySourceSites.required, MachineKeySourceCertificate.formula]) (by simp [MachineKeyCopySource.slotRequired, MachineKeyCopySource.slotRoot]),
    MachineKeyCopySource.source (name := "fn_1_") (r := 231) (root := 175)
      layout headroom reach (by simp [MachineKeySourceSites.required, MachineKeySourceCertificate.formula]) (by simp [MachineKeyCopySource.slotRequired, MachineKeyCopySource.slotRoot])⟩

theorem second_third {x : LowerObservation.Input} {specs ixLen f fc saved ir env}
    {dst : Option VReg} {rest : List Stmt}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_1_" #[229,231] :: rest)) ir env) :
    MachineHelperBounds.Region x.initStackSp (ir.vregs 229) 32 ∧
    MachineHelperBounds.Region x.initStackSp (ir.vregs 231) 32 := by
  exact ⟨MachineKeyCopySource.source (name := "fn_1_") (r := 229) (root := 174)
      layout headroom reach (by simp [MachineKeySourceSites.required, MachineKeySourceCertificate.formula]) (by simp [MachineKeyCopySource.slotRequired, MachineKeyCopySource.slotRoot]),
    MachineKeyCopySource.source (name := "fn_1_") (r := 231) (root := 175)
      layout headroom reach (by simp [MachineKeySourceSites.required, MachineKeySourceCertificate.formula]) (by simp [MachineKeyCopySource.slotRequired, MachineKeyCopySource.slotRoot])⟩

end VaultV1.Proofs.MachineKeyEqCoreRegions
