import VaultV1.Proofs.MachineKeyEqConfigMemberRegion

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineKeyEqSysvarRegion
open ArtifactMachine MachineScalarFacts MachineScalarCertificate

def required : Stmt → List VReg
  | .call _ "fn_1_" args => if args == #[285,212] then [177] else []
  | _ => []

theorem checked : program.entry.blocks.toList.all (fun b =>
    b.stmts.toList.all (fun s => (required s).all
      (fun r => (MachineSlotCertificate.facts b.id).contains r))) = true := by
  decide +kernel

theorem pair {x : LowerObservation.Input} {specs ixLen f fc saved ir env}
    {dst : Option VReg} {rest : List Stmt}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_1_" #[285,212] :: rest)) ir env) :
    MachineHelperBounds.Region x.initStackSp (ir.vregs 285) 32 ∧
    MachineHelperBounds.Region x.initStackSp (ir.vregs 212) 32 := by
  have scalar := MachineScalarSites.reached reach
  have a := scalar (formula 261) (by simp [MachineScalarSites.required])
  have b := scalar (formula 273) (by simp [MachineScalarSites.required])
  have c := scalar (formula 281) (by simp [MachineScalarSites.required])
  have d := scalar (formula 285) (by simp [MachineScalarSites.required])
  change ir.vregs 261 = ir.vregs 177 + 88 at a
  change (ir.vregs 273).toNat ≤ 65535 at b
  change ir.vregs 281 = ir.vregs 273 + 266 at c
  change ir.vregs 285 = ir.vregs 261 + ir.vregs 281 at d
  rcases MachineSlotReach.reached layout reach with impossible |
    ⟨block,member,pre,equation,known⟩
  · exact False.elim (impossible rfl)
  · have statement : Stmt.call dst "fn_1_" #[285,212] ∈ block.stmts.toList := by
      rw [equation]
      simp
    have allBlock := List.all_eq_true.mp checked block member
    have allStmt := List.all_eq_true.mp allBlock _ statement
    have selected := List.all_eq_true.mp allStmt 177 (by simp [required])
    have root := known 177 (List.contains_iff_mem.mp selected)
    let total : Nat := 88 + (ir.vregs 273).toNat + 266
    have fits : total + 32 ≤ 262144 := by dsimp [total]; omega
    have window := MachineKeySlotRegion.slot_key layout headroom
      (i := 7) (offset := total) (by
        have h := root.2
        simpa [MachineSlotSeeds.slotIndex] using Nat.le_of_lt h) fits
    have address : ir.vregs 285 = accPtr x.ptr specs 7 + UInt64.ofNat total := by
      rw [d,a,c,root.1]
      dsimp [total]
      simp only [MachineSlotSeeds.slotIndex, UInt64.ofNat_add,
        UInt64.ofNat_toNat, UInt64.add_assoc]
      rfl
    exact ⟨address ▸ window,
      MachineKeyProgramRegion.reached_argument layout reach (by decide +kernel +revert)⟩

end VaultV1.Proofs.MachineKeyEqSysvarRegion
