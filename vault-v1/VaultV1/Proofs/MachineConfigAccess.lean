import VaultV1.Proofs.MachineConfigOffset
import VaultV1.Proofs.MachineSerializedHeadroom
open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineConfigAccess
open ArtifactMachine MachineScalarFacts MachineScalarCertificate

def selected : Stmt → Bool
  | .load _ _ base _ => [454,461,522].contains base
  | _ => false

def checkSite (bid : BlockId) : Stmt → Bool
  | .load sz _ base off => if [454,461,522].contains base then
      (MachineSlotCertificate.facts bid).contains 172 && MachineConfigOffset.active bid &&
      decide (0 ≤ off.toInt ∧ off.toInt + memSizeNat sz ≤ 99) else true
  | _ => true

theorem checked : program.entry.blocks.toList.all
    (fun b => b.stmts.toList.all (checkSite b.id)) = true := by decide +kernel

private theorem current_offset {x : LowerObservation.Input} {f fc saved ir env sz dst base off rest}
    (reach : Reach program entryCert helperCerts x f fc 0 saved (.stmts (.load sz dst base off :: rest)) ir env)
    (chosen : [454,461,522].contains base = true) : (ir.vregs 340).toNat ≤ 127 := by
  rcases MachineConfigOffset.reached reach with impossible | ⟨b, member, pre, equation, known⟩
  · exact False.elim (impossible rfl)
  · have stmt : .load sz dst base off ∈ b.stmts.toList := by rw [equation]; simp
    have check := List.all_eq_true.mp (List.all_eq_true.mp checked b member) _ stmt
    simp only [checkSite, chosen, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at check
    exact known check.1.2

private theorem scalar_pointer (ir : IRState) (sz : SBPF.MemSize) (dst base : VReg) (off : Int16)
    (chosen : [454,461,522].contains base = true)
    (small : (ir.vregs 340).toNat ≤ 127)
    (scalar : FactsHold (MachineScalarSites.required (.load sz dst base off)) ir) :
    ∃ n : Nat, n ≤ 220 ∧ ir.vregs base = ir.vregs 172 + UInt64.ofNat n := by
  have options : base = 454 ∨ base = 461 ∨ base = 522 := by
    simpa only [List.contains_iff_mem, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] using chosen
  rcases options with rfl | rfl | rfl
  · have a := scalar (formula 421) (by simp [MachineScalarSites.required])
    have b := scalar (formula 453) (by simp [MachineScalarSites.required])
    have c := scalar (formula 454) (by simp [MachineScalarSites.required])
    change ir.vregs 421 = ir.vregs 172 + 88 at a
    change ir.vregs 453 = ir.vregs 340 + 1 at b
    change ir.vregs 454 = ir.vregs 421 + ir.vregs 453 at c
    refine ⟨88 + (ir.vregs 340).toNat + 1, by omega, ?_⟩
    rw [c, a, b]
    simp only [UInt64.ofNat_add, UInt64.ofNat_toNat, UInt64.add_assoc]
    rfl
  · have a := scalar (formula 421) (by simp [MachineScalarSites.required])
    have b := scalar (formula 450) (by simp [MachineScalarSites.required])
    have c := scalar (formula 461) (by simp [MachineScalarSites.required])
    change ir.vregs 421 = ir.vregs 172 + 88 at a
    change ir.vregs 450 = ir.vregs 340 + 5 at b
    change ir.vregs 461 = ir.vregs 421 + ir.vregs 450 at c
    refine ⟨88 + (ir.vregs 340).toNat + 5, by omega, ?_⟩
    rw [c, a, b]
    simp only [UInt64.ofNat_add, UInt64.ofNat_toNat, UInt64.add_assoc]
    rfl
  · have a := scalar (formula 421) (by simp [MachineScalarSites.required])
    have b := scalar (formula 522) (by simp [MachineScalarSites.required])
    change ir.vregs 421 = ir.vregs 172 + 88 at a
    change ir.vregs 522 = ir.vregs 421 + ir.vregs 340 at b
    refine ⟨88 + (ir.vregs 340).toNat, by omega, ?_⟩
    rw [b, a]
    simp only [UInt64.ofNat_add, UInt64.ofNat_toNat, UInt64.add_assoc]
    rfl

/-- The five derived Squads configuration accesses are spill-disjoint on every
actual reachable path. Both layouts of rent_collector use their actual
95/127-byte configuration choice, transported through the IR phi argument. -/
theorem reached_bounds {x : LowerObservation.Input} {specs ixLen f fc saved ir env s rest}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineSerializedHeadroom.Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc 0 saved (.stmts (s :: rest)) ir env)
    (chosen : selected s = true) : MachineDynamicAccess.DynamicAccountBounds ir s := by
  have scalar := MachineScalarSites.reached reach
  rcases MachineSlotReach.reached layout reach with impossible | ⟨b, member, pre, equation, known⟩
  · exact False.elim (impossible rfl)
  · have memberStmt : s ∈ b.stmts.toList := by rw [equation]; simp
    have check := List.all_eq_true.mp (List.all_eq_true.mp checked b member) s memberStmt
    cases s <;> simp only [selected, Bool.false_eq_true] at chosen
    rename_i sz dst base off
    simp only [checkSite, chosen, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at check
    obtain ⟨⟨fact, _⟩, fit⟩ := check
    have root := known 172 (List.contains_iff_mem.mp fact)
    obtain ⟨n, bounded, pointer⟩ := scalar_pointer ir sz dst base off chosen
      (current_offset reach chosen) scalar
    intro k inside
    change ACC_MEM_LO.toNat ≤ (ir.vregs base + Proofs.signExt16 off + UInt64.ofNat k).toNat
    rw [pointer, root.1]
    have offsetInt : (off.toInt.toNat : Int) = off.toInt := by omega
    have address : accPtr x.ptr specs 2 + UInt64.ofNat n + Proofs.signExt16 off + UInt64.ofNat k =
        accPtr x.ptr specs 2 + UInt64.ofNat (n + off.toInt.toNat + k) := by
      rw [LowerHelperABI.signExt16_ofInt, ← offsetInt, MachineFrameGeometry.ofInt_nat]
      simp only [Int.toNat_natCast, UInt64.ofNat_add, UInt64.add_assoc]
    change ACC_MEM_LO.toNat ≤ (accPtr x.ptr specs 2 + UInt64.ofNat n + Proofs.signExt16 off + UInt64.ofNat k).toNat
    rw [address]
    exact MachineSerializedHeadroom.slot_byte layout headroom (Nat.le_of_lt root.2) (by omega)

noncomputable def count : Nat := program.entry.blocks.toList.foldl
  (fun n b => n + (b.stmts.toList.filter selected).length) 0

theorem actual_count : count = 5 := by decide +kernel

end VaultV1.Proofs.MachineConfigAccess
