import VaultV1.Proofs.MachineSerializedHeadroom
open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineSlotAccess
open ArtifactMachine MachineSlotSeeds MachineSlotCertificate MachineSerializedHeadroom

def basedOnSlot : Stmt → Bool
  | .load _ _ base _ | .store _ base _ _ | .storeImm _ base _ _ => tracked.contains base
  | _ => false

def checkedSite (bid : BlockId) : Stmt → Bool
  | .load sz _ base off | .store sz base off _ | .storeImm sz base off _ =>
      if tracked.contains base then (facts bid).contains base &&
        decide (0 ≤ off.toInt ∧ off.toInt + memSizeNat sz ≤ 4096) else true
  | _ => true

/-- Every actual direct slot access has authenticated slot provenance and a
finite offset, including all accesses that precede duplicate rejection. -/
theorem checked : program.entry.blocks.toList.all
    (fun b => b.stmts.toList.all (checkedSite b.id)) = true := by decide +kernel

noncomputable def count : Nat := program.entry.blocks.toList.foldl
  (fun n b => n + (b.stmts.toList.filter basedOnSlot).length) 0

private theorem byte_bound {x : LowerObservation.Input} {specs ixLen}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : Headroom x.ptr specs) (i : Nat) (insideSlot : i < specs.length)
    (sz : SBPF.MemSize) (off : Int16)
    (fits : 0 ≤ off.toInt ∧ off.toInt + memSizeNat sz ≤ 4096)
    (k : Nat) (inside : k < memSizeNat sz) :
    ACC_MEM_LO.toNat ≤ (accPtr x.ptr specs i + Proofs.signExt16 off + UInt64.ofNat k).toNat := by
  have offsetInt : (off.toInt.toNat : Int) = off.toInt := by omega
  have address : accPtr x.ptr specs i + Proofs.signExt16 off + UInt64.ofNat k =
      accPtr x.ptr specs i + UInt64.ofNat (off.toInt.toNat + k) := by
    rw [LowerHelperABI.signExt16_ofInt, ← offsetInt, MachineFrameGeometry.ofInt_nat,
      UInt64.add_assoc, UInt64.ofNat_add]
    simp only [Int.toNat_natCast]
  rw [address]
  exact slot_byte layout headroom (Nat.le_of_lt insideSlot) (by omega)

/-- All direct slot accesses in the entry program are disjoint from spills.
Runtime slot identities and original-list membership are derived over Reach;
headroom is separately derived from authentic bounded serialization. -/
theorem reached_bounds {x : LowerObservation.Input} {specs ixLen f fc saved ir env s rest}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : Headroom x.ptr specs)
    (reach : Reach program entryCert helperCerts x f fc 0 saved (.stmts (s :: rest)) ir env)
    (slotBased : basedOnSlot s = true) : MachineDynamicAccess.DynamicAccountBounds ir s := by
  rcases MachineSlotReach.reached layout reach with impossible | ⟨b, member, pre, equation, known⟩
  · exact False.elim (impossible rfl)
  · have memberStmt : s ∈ b.stmts.toList := by rw [equation]; simp
    have check := List.all_eq_true.mp (List.all_eq_true.mp checked b member) s memberStmt
    cases s <;> simp only [basedOnSlot, Bool.false_eq_true] at slotBased
    all_goals
      simp only [checkedSite, slotBased, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at check
      obtain ⟨fact, fit⟩ := check
      have value := known _ (List.contains_iff_mem.mp fact)
      intro k inside
      change ACC_MEM_LO.toNat ≤ (ir.vregs _ + _ + UInt64.ofNat k).toNat
      rw [value.1]
      exact byte_bound layout headroom _ value.2 _ _ fit k inside

theorem actual_count : count = 60 := by decide +kernel

end VaultV1.Proofs.MachineSlotAccess
