import VaultV1.Proofs.MachineWideHeadroom
open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineU16Access
open ArtifactMachine MachineScalarFacts MachineScalarCertificate

def selected : Stmt → Bool
  | .load _ _ base _ => [272,277,287].contains base
  | _ => false

def checkSite (bid : BlockId) : Stmt → Bool
  | .load sz _ base off => if [272,277,287].contains base then
      (MachineSlotCertificate.facts bid).contains 177 &&
      decide (0 ≤ off.toInt ∧ off.toInt + memSizeNat sz ≤ 166) else true
  | _ => true

theorem checked : program.entry.blocks.toList.all
    (fun b => b.stmts.toList.all (checkSite b.id)) = true := by decide +kernel

private theorem scalar_pointer (ir : IRState) (sz : SBPF.MemSize) (dst base : VReg) (off : Int16)
    (chosen : [272,277,287].contains base = true)
    (scalar : FactsHold (MachineScalarSites.required (.load sz dst base off)) ir) :
    ∃ n : Nat, n ≤ 131160 ∧ ir.vregs base = ir.vregs 177 + UInt64.ofNat n := by
  have options : base = 272 ∨ base = 277 ∨ base = 287 := by
    simpa only [List.contains_iff_mem, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] using chosen
  rcases options with rfl | rfl | rfl
  · have a := scalar (formula 261) (by simp [MachineScalarSites.required])
    have b := scalar (formula 265) (by simp [MachineScalarSites.required])
    have c := scalar (formula 270) (by simp [MachineScalarSites.required])
    have d := scalar (formula 271) (by simp [MachineScalarSites.required])
    have e := scalar (formula 272) (by simp [MachineScalarSites.required])
    change ir.vregs 261 = ir.vregs 177 + 88 at a
    change (ir.vregs 265).toNat ≤ 65535 at b
    change ir.vregs 270 = ir.vregs 265 <<< 1 at c
    change ir.vregs 271 = ir.vregs 270 + 2 at d
    change ir.vregs 272 = ir.vregs 261 + ir.vregs 271 at e
    have shift : (ir.vregs 265 <<< 1).toNat = (ir.vregs 265).toNat * 2 := by
      rw [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq]
      change (_ * 2) % 2^64 = _
      exact Nat.mod_eq_of_lt (by omega)
    have sum : (ir.vregs 271).toNat = (ir.vregs 265).toNat * 2 + 2 := by
      rw [d, c, UInt64.toNat_add, shift]
      change (_ * 2 + 2) % 2^64 = _
      exact Nat.mod_eq_of_lt (by omega)
    refine ⟨88 + (ir.vregs 271).toNat, by omega, ?_⟩
    rw [e, a, UInt64.ofNat_add, UInt64.ofNat_toNat, UInt64.add_assoc]
    rfl
  · have a := scalar (formula 261) (by simp [MachineScalarSites.required])
    have b := scalar (formula 273) (by simp [MachineScalarSites.required])
    have c := scalar (formula 277) (by simp [MachineScalarSites.required])
    change ir.vregs 261 = ir.vregs 177 + 88 at a
    change (ir.vregs 273).toNat ≤ 65535 at b
    change ir.vregs 277 = ir.vregs 261 + ir.vregs 273 at c
    refine ⟨88 + (ir.vregs 273).toNat, by omega, ?_⟩
    rw [c, a, UInt64.ofNat_add, UInt64.ofNat_toNat, UInt64.add_assoc]
    rfl
  · have a := scalar (formula 261) (by simp [MachineScalarSites.required])
    have b := scalar (formula 273) (by simp [MachineScalarSites.required])
    have c := scalar (formula 275) (by simp [MachineScalarSites.required])
    have d := scalar (formula 287) (by simp [MachineScalarSites.required])
    change ir.vregs 261 = ir.vregs 177 + 88 at a
    change (ir.vregs 273).toNat ≤ 65535 at b
    change ir.vregs 275 = ir.vregs 273 + 2 at c
    change ir.vregs 287 = ir.vregs 261 + ir.vregs 275 at d
    have sum : (ir.vregs 275).toNat = (ir.vregs 273).toNat + 2 := by
      rw [c, UInt64.toNat_add]
      change (_ + 2) % 2^64 = _
      exact Nat.mod_eq_of_lt (by omega)
    refine ⟨88 + (ir.vregs 275).toNat, by omega, ?_⟩
    rw [d, a, UInt64.ofNat_add, UInt64.ofNat_toNat, UInt64.add_assoc]
    rfl

/-- Five actual instruction-sysvar accesses use authentic slot seven plus an
offset bounded by real u16 loads and executed arithmetic. No source-to-IR
memory correspondence or parser-success premise is assumed. -/
theorem reached_bounds {x : LowerObservation.Input} {specs ixLen f fc saved ir env s rest}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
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
    obtain ⟨fact, fit⟩ := check
    have root := known 177 (List.contains_iff_mem.mp fact)
    obtain ⟨n, bounded, pointer⟩ := scalar_pointer ir sz dst base off chosen scalar
    intro k inside
    change ACC_MEM_LO.toNat ≤ (ir.vregs base + Proofs.signExt16 off + UInt64.ofNat k).toNat
    rw [pointer, root.1]
    have offsetInt : (off.toInt.toNat : Int) = off.toInt := by omega
    have address : accPtr x.ptr specs 7 + UInt64.ofNat n + Proofs.signExt16 off + UInt64.ofNat k =
        accPtr x.ptr specs 7 + UInt64.ofNat (n + off.toInt.toNat + k) := by
      rw [LowerHelperABI.signExt16_ofInt, ← offsetInt, MachineFrameGeometry.ofInt_nat]
      simp only [Int.toNat_natCast, UInt64.ofNat_add, UInt64.add_assoc]
    change ACC_MEM_LO.toNat ≤ (accPtr x.ptr specs 7 + UInt64.ofNat n + Proofs.signExt16 off + UInt64.ofNat k).toNat
    rw [address]
    exact MachineWideHeadroom.slot_byte layout headroom (Nat.le_of_lt root.2) (by omega)

noncomputable def count : Nat := program.entry.blocks.toList.foldl
  (fun n b => n + (b.stmts.toList.filter selected).length) 0

theorem actual_count : count = 5 := by decide +kernel

end VaultV1.Proofs.MachineU16Access
