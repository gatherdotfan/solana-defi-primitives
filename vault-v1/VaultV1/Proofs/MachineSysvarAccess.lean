import VaultV1.Proofs.MachineSysvarLength
open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineSysvarAccess
open ArtifactMachine MachineScalarFacts MachineScalarCertificate

def selected : Stmt → Bool
  | .load _ _ base _ => base == 264
  | _ => false

def checkSite (bid : BlockId) : Stmt → Bool
  | .load sz _ base off => if base == 264 then bid == 154 &&
      (MachineSlotCertificate.facts bid).contains 177 && decide (off = 0 ∧ memSizeNat sz ≤ 2) else true
  | _ => true

theorem checked : program.entry.blocks.toList.all
    (fun b => b.stmts.toList.all (checkSite b.id)) = true := by decide +kernel

private theorem current_length {x : LowerObservation.Input} {specs ixLen f fc saved ir env s rest}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (reach : Reach program entryCert helperCerts x f fc 0 saved (.stmts (s :: rest)) ir env)
    (chosen : selected s = true) : MachineSysvarLength.Facts specs ir := by
  rcases MachineSysvarLength.reached layout reach with impossible | ⟨b, member, pre, equation, known⟩
  · exact False.elim (impossible rfl)
  · have stmt : s ∈ b.stmts.toList := by rw [equation]; simp
    have check := List.all_eq_true.mp (List.all_eq_true.mp checked b member) s stmt
    cases s <;> simp only [selected, Bool.false_eq_true] at chosen
    simp only [checkSite, chosen, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at check
    exact known check.1.1

/-- The actual trailing-index read uses the original full sysvar account's
length, after the real minimum-length guard. Its two bytes lie inside the
original full slot, so this final entry access needs no enlarged headroom. -/
theorem reached_bounds {x : LowerObservation.Input} {specs ixLen f fc saved ir env s rest}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (reach : Reach program entryCert helperCerts x f fc 0 saved (.stmts (s :: rest)) ir env)
    (chosen : selected s = true) : MachineDynamicAccess.DynamicAccountBounds ir s := by
  have scalar := MachineScalarSites.reached reach
  obtain ⟨insideSlot, full, length, lower⟩ := current_length layout reach chosen
  rcases MachineSlotReach.reached layout reach with impossible | ⟨block, member, pre, equation, known⟩
  · exact False.elim (impossible rfl)
  · have stmt : s ∈ block.stmts.toList := by rw [equation]; simp
    have check := List.all_eq_true.mp (List.all_eq_true.mp checked block member) s stmt
    cases s <;> simp only [selected, Bool.false_eq_true] at chosen
    rename_i sz dst base off
    simp only [checkSite, chosen, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at check
    have baseEq : base = 264 := by simpa using chosen
    subst base
    obtain ⟨⟨_, slot⟩, rfl, width⟩ := check
    have root := known 177 (List.contains_iff_mem.mp slot)
    have a := scalar (formula 261) (by simp [MachineScalarSites.required])
    have b := scalar (formula 263) (by simp [MachineScalarSites.required])
    have c := scalar (formula 264) (by simp [MachineScalarSites.required])
    change ir.vregs 261 = ir.vregs 177 + 88 at a
    change ir.vregs 263 = ir.vregs 257 + -(2 : UInt64) at b
    change ir.vregs 264 = ir.vregs 261 + ir.vregs 263 at c
    rw [UInt64.add_neg_eq_sub, length] at b
    have subtraction : (specs[7]'insideSlot).dataLen - (2 : UInt64) =
        UInt64.ofNat ((specs[7]'insideSlot).dataLen.toNat - 2) := by
      rw [UInt64.ofNat_sub (by omega), UInt64.ofNat_toNat]
      rfl
    intro k byte
    change ACC_MEM_LO.toNat ≤ (ir.vregs 264 + Proofs.signExt16 0 + UInt64.ofNat k).toNat
    rw [c, a, b, root.1, subtraction]
    change ACC_MEM_LO.toNat ≤
      (accPtr x.ptr specs 7 + (88 : UInt64) + UInt64.ofNat ((specs[7]'insideSlot).dataLen.toNat - 2) + (0 : UInt64) + UInt64.ofNat k).toNat
    have address : accPtr x.ptr specs 7 + (88 : UInt64) + UInt64.ofNat ((specs[7]'insideSlot).dataLen.toNat - 2) + (0 : UInt64) + UInt64.ofNat k =
        accPtr x.ptr specs 7 + UInt64.ofNat (88 + ((specs[7]'insideSlot).dataLen.toNat - 2) + k) := by
      simp only [UInt64.add_zero, UInt64.ofNat_add, UInt64.add_assoc]
      rfl
    rw [address]
    exact MachineSerializedBounds.full_slot_bytes layout insideSlot full (by omega)

noncomputable def count : Nat := program.entry.blocks.toList.foldl
  (fun n b => n + (b.stmts.toList.filter selected).length) 0

theorem actual_count : count = 1 := by decide +kernel

end VaultV1.Proofs.MachineSysvarAccess
