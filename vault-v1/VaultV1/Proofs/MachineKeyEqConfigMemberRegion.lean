import VaultV1.Proofs.MachineKeyEq309Region

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineKeyEqConfigMemberRegion
open ArtifactMachine MachineScalarFacts MachineScalarCertificate

def slotRequired : Stmt → List VReg
  | .call _ "fn_1_" args =>
    if args == #[293,228] || args == #[300,229] ||
      args == #[307,231] then [177] else []
  | _ => []

theorem checked : program.entry.blocks.toList.all (fun b =>
    b.stmts.toList.all (fun s => (slotRequired s).all
      (fun r => (MachineSlotCertificate.facts b.id).contains r))) = true := by
  decide +kernel

private theorem derived {x : LowerObservation.Input} {specs ixLen f fc saved ir env}
    {dst : Option VReg} {args : Array VReg} {rest : List Stmt}
    {r : VReg} {imm : Int32} {offset : Nat}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_1_" args :: rest)) ir env)
    (selected : Formula.imm r .add64 287 imm ∈
      MachineScalarSites.required (.call dst "fn_1_" args))
    (shape : args = #[293,228] ∨ args = #[300,229] ∨ args = #[307,231])
    (rootSelected : 177 ∈ slotRequired (.call dst "fn_1_" args))
    (immediate : Proofs.signExt32 imm = UInt64.ofNat offset)
    (small : offset ≤ 166) :
    MachineHelperBounds.Region x.initStackSp (ir.vregs r) 32 := by
  have scalar := MachineScalarSites.reached reach
  have common (v : VReg) (member : v ∈ [261,273,275,287]) :
      formula v ∈ MachineScalarSites.required (.call dst "fn_1_" args) := by
    rcases shape with h | h | h <;> subst args <;>
      simp only [List.mem_cons, List.not_mem_nil] at member <;>
      rcases member with h | h | h | h | h <;>
      simp_all [MachineScalarSites.required]
  have a := scalar (formula 261) (by
    exact common 261 (by simp))
  have b := scalar (formula 273) (by
    exact common 273 (by simp))
  have c := scalar (formula 275) (by
    exact common 275 (by simp))
  have d := scalar (formula 287) (by
    exact common 287 (by simp))
  have e := scalar _ selected
  change ir.vregs 261 = ir.vregs 177 + 88 at a
  change (ir.vregs 273).toNat ≤ 65535 at b
  change ir.vregs 275 = ir.vregs 273 + 2 at c
  change ir.vregs 287 = ir.vregs 261 + ir.vregs 275 at d
  change ir.vregs r = ir.vregs 287 + Proofs.signExt32 imm at e
  rcases MachineSlotReach.reached layout reach with impossible |
    ⟨block,member,pre,equation,known⟩
  · exact False.elim (impossible rfl)
  · have statement : Stmt.call dst "fn_1_" args ∈ block.stmts.toList := by
      rw [equation]
      simp
    have allBlock := List.all_eq_true.mp checked block member
    have allStmt := List.all_eq_true.mp allBlock _ statement
    have selectedRoot := List.all_eq_true.mp allStmt 177 rootSelected
    have root := known 177 (List.contains_iff_mem.mp selectedRoot)
    let total : Nat := 88 + (ir.vregs 273).toNat + 2 + offset
    have fits : total + 32 ≤ 262144 := by dsimp [total]; omega
    have window := MachineKeySlotRegion.slot_key layout headroom
      (i := 7) (offset := total) (by
        have h := root.2
        simpa [MachineSlotSeeds.slotIndex] using Nat.le_of_lt h) fits
    have address : ir.vregs r = accPtr x.ptr specs 7 + UInt64.ofNat total := by
      rw [e,d,a,c,root.1,immediate]
      dsimp [total]
      simp only [MachineSlotSeeds.slotIndex, UInt64.ofNat_add,
        UInt64.ofNat_toNat, UInt64.add_assoc]
      rfl
    rw [address]
    exact window

theorem first_member {x : LowerObservation.Input} {specs ixLen f fc saved ir env}
    {dst : Option VReg} {rest : List Stmt}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_1_" #[293,228] :: rest)) ir env) :
    MachineHelperBounds.Region x.initStackSp (ir.vregs 293) 32 ∧
    MachineHelperBounds.Region x.initStackSp (ir.vregs 228) 32 := by
  exact ⟨derived (r := 293) (imm := 100) (offset := 100) layout headroom reach
      (by simp [MachineScalarSites.required]) (Or.inl rfl)
      (by simp [slotRequired]) (by decide) (by omega),
    MachineKeyCopySource.source (name := "fn_1_") (args := #[293,228])
      (r := 228) (root := 173) layout headroom reach
      (by simp [MachineKeySourceSites.required, MachineKeySourceCertificate.formula])
      (by simp [MachineKeyCopySource.slotRequired, MachineKeyCopySource.slotRoot])⟩

theorem second_member {x : LowerObservation.Input} {specs ixLen f fc saved ir env}
    {dst : Option VReg} {rest : List Stmt}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_1_" #[300,229] :: rest)) ir env) :
    MachineHelperBounds.Region x.initStackSp (ir.vregs 300) 32 ∧
    MachineHelperBounds.Region x.initStackSp (ir.vregs 229) 32 := by
  exact ⟨derived (r := 300) (imm := 133) (offset := 133) layout headroom reach
      (by simp [MachineScalarSites.required]) (Or.inr (Or.inl rfl))
      (by simp [slotRequired]) (by decide) (by omega),
    MachineKeyCopySource.source (name := "fn_1_") (args := #[300,229])
      (r := 229) (root := 174) layout headroom reach
      (by simp [MachineKeySourceSites.required, MachineKeySourceCertificate.formula])
      (by simp [MachineKeyCopySource.slotRequired, MachineKeyCopySource.slotRoot])⟩

theorem third_member {x : LowerObservation.Input} {specs ixLen f fc saved ir env}
    {dst : Option VReg} {rest : List Stmt}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_1_" #[307,231] :: rest)) ir env) :
    MachineHelperBounds.Region x.initStackSp (ir.vregs 307) 32 ∧
    MachineHelperBounds.Region x.initStackSp (ir.vregs 231) 32 := by
  exact ⟨derived (r := 307) (imm := 166) (offset := 166) layout headroom reach
      (by simp [MachineScalarSites.required]) (Or.inr (Or.inr rfl))
      (by simp [slotRequired]) (by decide) (by omega),
    MachineKeyCopySource.source (name := "fn_1_") (args := #[307,231])
      (r := 231) (root := 175) layout headroom reach
      (by simp [MachineKeySourceSites.required, MachineKeySourceCertificate.formula])
      (by simp [MachineKeyCopySource.slotRequired, MachineKeyCopySource.slotRoot])⟩

end VaultV1.Proofs.MachineKeyEqConfigMemberRegion
