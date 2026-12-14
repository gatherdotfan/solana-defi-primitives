import VaultV1.Proofs.MachineTrailerReach
open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineTrailerAccess
open ArtifactMachine MachineSlotCertificate MachineTrailerReach

def markerFor (base : VReg) : VReg := if base = 38 then 34 else 171

def basedOnTrailer : Stmt → Bool
  | .load _ _ base _ | .store _ base _ _ | .storeImm _ base _ _ => base == 38 || base == 180
  | _ => false

def checkedSite (bid : BlockId) : Stmt → Bool
  | .load sz _ base off | .store sz base off _ | .storeImm sz base off _ =>
      if base == 38 || base == 180 then (facts bid).contains (markerFor base) &&
        decide (0 ≤ off.toInt ∧ off.toInt + memSizeNat sz ≤ 40) else true
  | _ => true

theorem checked : program.entry.blocks.toList.all
    (fun b => b.stmts.toList.all (checkedSite b.id)) = true := by decide +kernel

noncomputable def count : Nat := program.entry.blocks.toList.foldl
  (fun n b => n + (b.stmts.toList.filter basedOnTrailer).length) 0

private theorem byte_bound {x : LowerObservation.Input} {specs ixLen}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (sz : SBPF.MemSize) (off : Int16)
    (fits : 0 ≤ off.toInt ∧ off.toInt + memSizeNat sz ≤ 40)
    (k : Nat) (inside : k < memSizeNat sz) :
    ACC_MEM_LO.toNat ≤ (afterAccsPtr x.ptr specs + Proofs.signExt16 off + UInt64.ofNat k).toNat := by
  have offsetInt : (off.toInt.toNat : Int) = off.toInt := by omega
  have address : afterAccsPtr x.ptr specs + Proofs.signExt16 off + UInt64.ofNat k =
      afterAccsPtr x.ptr specs + UInt64.ofNat (off.toInt.toNat + k) := by
    rw [LowerHelperABI.signExt16_ofInt, ← offsetInt, MachineFrameGeometry.ofInt_nat,
      UInt64.add_assoc, UInt64.ofNat_add]
    simp only [Int.toNat_natCast]
  rw [address]
  exact MachineSerializedBounds.trailer_bytes layout (by omega)

private theorem selected_value {x : LowerObservation.Input} {specs bid ir} (base : VReg)
    (based : (base == 38 || base == 180) = true)
    (known : Known x specs bid ir) (fact : (facts bid).contains (markerFor base) = true) :
    ir.vregs base = afterAccsPtr x.ptr specs := by
  have options : base = 38 ∨ base = 180 := by simpa only [Bool.or_eq_true, beq_iff_eq] using based
  rcases options with rfl | rfl
  · have value := known 34 (by simp) (List.contains_iff_mem.mp fact)
    simpa [pointerReg] using value
  · have value := known 171 (by simp) (List.contains_iff_mem.mp fact)
    simpa [pointerReg] using value

/-- The later withdrawal and creation parser accesses use their true original
trailer pointers, established by actual guarded IR reachability. -/
theorem reached_bounds {x : LowerObservation.Input} {specs ixLen f fc saved ir env s rest}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (reach : Reach program entryCert helperCerts x f fc 0 saved (.stmts (s :: rest)) ir env)
    (trailerBased : basedOnTrailer s = true) : MachineDynamicAccess.DynamicAccountBounds ir s := by
  rcases MachineTrailerReach.reached layout reach with impossible | ⟨b, member, pre, equation, known⟩
  · exact False.elim (impossible rfl)
  · have memberStmt : s ∈ b.stmts.toList := by rw [equation]; simp
    have check := List.all_eq_true.mp (List.all_eq_true.mp checked b member) s memberStmt
    cases s <;> simp only [basedOnTrailer, Bool.false_eq_true] at trailerBased
    all_goals
      simp only [checkedSite, trailerBased, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at check
      obtain ⟨fact, fit⟩ := check
      have value := selected_value _ trailerBased known fact
      intro k inside
      change ACC_MEM_LO.toNat ≤ (ir.vregs _ + _ + UInt64.ofNat k).toNat
      rw [value]
      exact byte_bound layout _ _ fit k inside

theorem actual_count : count = 6 := by decide +kernel

end VaultV1.Proofs.MachineTrailerAccess
