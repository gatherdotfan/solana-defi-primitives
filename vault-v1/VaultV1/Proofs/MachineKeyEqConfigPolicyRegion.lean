import VaultV1.Proofs.MachineKeyEqSysvarRegion

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineKeyEqConfigPolicyRegion
open ArtifactMachine MachineScalarFacts MachineScalarCertificate

def required : Stmt → Bool
  | .call _ "fn_1_" args =>
    args == #[461,228] || args == #[463,229] || args == #[465,231]
  | _ => false

theorem checked : program.entry.blocks.toList.all (fun b =>
    b.stmts.toList.all (fun s => !required s ||
      ((MachineSlotCertificate.facts b.id).contains 172 &&
        MachineConfigOffset.active b.id))) = true := by
  decide +kernel

private theorem derived {x : LowerObservation.Input} {specs ixLen f fc saved ir env}
    {dst : Option VReg} {args : Array VReg} {rest : List Stmt}
    {r : VReg} {offset : Nat}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_1_" args :: rest)) ir env)
    (shape : args = #[461,228] ∨ args = #[463,229] ∨ args = #[465,231])
    (value : ir.vregs r = ir.vregs 461 + UInt64.ofNat offset)
    (small : offset ≤ 66) :
    MachineHelperBounds.Region x.initStackSp (ir.vregs r) 32 := by
  have scalar := MachineScalarSites.reached reach
  have common (v : VReg) (member : v ∈ [421,450,461]) :
      formula v ∈ MachineScalarSites.required (.call dst "fn_1_" args) := by
    rcases shape with h | h | h <;> subst args <;>
      simp only [List.mem_cons, List.not_mem_nil] at member <;>
      rcases member with h | h | h | h <;>
      simp_all [MachineScalarSites.required]
  have a := scalar (formula 421) (common 421 (by simp))
  have b := scalar (formula 450) (common 450 (by simp))
  have c := scalar (formula 461) (common 461 (by simp))
  change ir.vregs 421 = ir.vregs 172 + 88 at a
  change ir.vregs 450 = ir.vregs 340 + 5 at b
  change ir.vregs 461 = ir.vregs 421 + ir.vregs 450 at c
  rcases MachineConfigOffset.reached reach with impossible |
    ⟨block,member,pre,equation,knownOffset⟩
  · exact False.elim (impossible rfl)
  · have statement : Stmt.call dst "fn_1_" args ∈ block.stmts.toList := by
      rw [equation]
      simp
    have allBlock := List.all_eq_true.mp checked block member
    have allStmt := List.all_eq_true.mp allBlock _ statement
    have selected : required (.call dst "fn_1_" args) = true := by
      rcases shape with h | h | h <;> subst args <;> simp [required]
    have tests : ((MachineSlotCertificate.facts block.id).contains 172 &&
        MachineConfigOffset.active block.id) = true := by
      simpa [selected] using allStmt
    have active := (Bool.and_eq_true_iff.mp tests).2
    have bounded := knownOffset active
    rcases MachineSlotReach.reached layout reach with impossible' |
      ⟨block',member',pre',equation',knownSlot⟩
    · exact False.elim (impossible' rfl)
    · have statement' : Stmt.call dst "fn_1_" args ∈ block'.stmts.toList := by
        rw [equation']
        simp
      have allBlock' := List.all_eq_true.mp checked block' member'
      have allStmt' := List.all_eq_true.mp allBlock' _ statement'
      have tests' : ((MachineSlotCertificate.facts block'.id).contains 172 &&
          MachineConfigOffset.active block'.id) = true := by
        simpa [selected] using allStmt'
      have root := knownSlot 172 (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp tests').1)
      let total : Nat := 88 + (ir.vregs 340).toNat + 5 + offset
      have fits : total + 32 ≤ 262144 := by dsimp [total]; omega
      have window := MachineKeySlotRegion.slot_key layout headroom
        (i := 2) (offset := total) (by
          have h := root.2
          simpa [MachineSlotSeeds.slotIndex] using Nat.le_of_lt h) fits
      have address : ir.vregs r = accPtr x.ptr specs 2 + UInt64.ofNat total := by
        rw [value,c,a,b,root.1]
        dsimp [total]
        simp only [MachineSlotSeeds.slotIndex, UInt64.ofNat_add,
          UInt64.ofNat_toNat, UInt64.add_assoc]
        rfl
      exact address ▸ window

theorem first_member {x : LowerObservation.Input} {specs ixLen f fc saved ir env}
    {dst : Option VReg} {rest : List Stmt}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_1_" #[461,228] :: rest)) ir env) :
    MachineHelperBounds.Region x.initStackSp (ir.vregs 461) 32 ∧
    MachineHelperBounds.Region x.initStackSp (ir.vregs 228) 32 := by
  exact ⟨derived (r := 461) (offset := 0) layout headroom reach (Or.inl rfl)
      (by simp) (by omega),
    MachineKeyCopySource.source (name := "fn_1_") (args := #[461,228])
      (r := 228) (root := 173) layout headroom reach
      (by simp [MachineKeySourceSites.required, MachineKeySourceCertificate.formula])
      (by simp [MachineKeyCopySource.slotRequired, MachineKeyCopySource.slotRoot])⟩

theorem second_member {x : LowerObservation.Input} {specs ixLen f fc saved ir env}
    {dst : Option VReg} {rest : List Stmt}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_1_" #[463,229] :: rest)) ir env) :
    MachineHelperBounds.Region x.initStackSp (ir.vregs 463) 32 ∧
    MachineHelperBounds.Region x.initStackSp (ir.vregs 229) 32 := by
  have scalar := MachineScalarSites.reached reach (formula 463)
    (by simp [MachineScalarSites.required])
  change ir.vregs 463 = ir.vregs 461 + Proofs.signExt32 33 at scalar
  rw [show Proofs.signExt32 33 = UInt64.ofNat 33 by decide] at scalar
  exact ⟨derived (r := 463) (offset := 33) layout headroom reach
      (Or.inr (Or.inl rfl)) (by simpa using scalar) (by omega),
    MachineKeyCopySource.source (name := "fn_1_") (args := #[463,229])
      (r := 229) (root := 174) layout headroom reach
      (by simp [MachineKeySourceSites.required, MachineKeySourceCertificate.formula])
      (by simp [MachineKeyCopySource.slotRequired, MachineKeyCopySource.slotRoot])⟩

theorem third_member {x : LowerObservation.Input} {specs ixLen f fc saved ir env}
    {dst : Option VReg} {rest : List Stmt}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_1_" #[465,231] :: rest)) ir env) :
    MachineHelperBounds.Region x.initStackSp (ir.vregs 465) 32 ∧
    MachineHelperBounds.Region x.initStackSp (ir.vregs 231) 32 := by
  have scalar := MachineScalarSites.reached reach (formula 465)
    (by simp [MachineScalarSites.required])
  change ir.vregs 465 = ir.vregs 461 + Proofs.signExt32 66 at scalar
  rw [show Proofs.signExt32 66 = UInt64.ofNat 66 by decide] at scalar
  exact ⟨derived (r := 465) (offset := 66) layout headroom reach
      (Or.inr (Or.inr rfl)) (by simpa using scalar) (by omega),
    MachineKeyCopySource.source (name := "fn_1_") (args := #[465,231])
      (r := 231) (root := 175) layout headroom reach
      (by simp [MachineKeySourceSites.required, MachineKeySourceCertificate.formula])
      (by simp [MachineKeyCopySource.slotRequired, MachineKeyCopySource.slotRoot])⟩

end VaultV1.Proofs.MachineKeyEqConfigPolicyRegion
