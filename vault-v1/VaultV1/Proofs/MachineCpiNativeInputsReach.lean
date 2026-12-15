import VaultV1.Proofs.MachineCpiSystemGuard
import VaultV1.Proofs.MachineCpiInputs
import VaultV1.Proofs.MachineKeySlotRegion

open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.CertifiedAdmissibility
namespace VaultV1.Proofs.MachineCpiNativeInputsReach
open ArtifactMachine MachineFrameGeometry

/-- The native memory windows come from the original serialized transaction
and reached account-slot registers, including the native Allocate output span. -/
theorem geometry {x : LowerObservation.Input} {specs ixLen f fc saved ir env bid}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (room : 568 ≤ x.initStackSp.toNat) (stackLow : x.initStackSp.toNat ≤ ACC_MEM_LO.toNat)
    (site : bid = 304 ∨ bid = 311)
    (reach : Reach program entryCert helperCerts x f fc 0 saved (.block bid) ir env) :
    MachineCpiInputs.Geometry x.initStackSp (x.initStackSp - 168)
      (accPtr x.ptr [] 0) (ir.vregs 176) := by
  have known : MachineSlotSeeds.Known x specs ir 176 := by
    rcases MachineSlotReach.reached layout reach with impossible | result
    · exact False.elim (impossible rfl)
    · exact result 176 (by rcases site with rfl | rfl <;> decide +kernel)
  obtain ⟨pointer,inside⟩ := known
  have slot := layout.accPtr_toNat (Nat.le_of_lt inside)
  have slotBound := accOffsetNat_le_total (Nat.le_of_lt inside)
  have first : (accPtr x.ptr [] 0).toNat = x.ptr.toNat + 8 := by
    have first := layout.accPtr_toNat (Nat.zero_le specs.length)
    have zero : accOffsetNat specs 0 = 0 := by cases specs <;> rfl
    simpa only [SourceLayout.first_account, zero, Nat.add_zero] using first
  have above := layout.aboveAccLo
  unfold MachineWideHeadroom.Headroom at headroom
  have keyOffset : (accPtr x.ptr specs (MachineSlotSeeds.slotIndex 176) + 8).toNat =
      (accPtr x.ptr specs (MachineSlotSeeds.slotIndex 176)).toNat + 8 := by
    simpa only [UInt64.reduceOfNat] using
      u64_add_ofNat_toNat_noWrap (a := accPtr x.ptr specs (MachineSlotSeeds.slotIndex 176))
        (k := 8) (by omega)
  refine ⟨room,stackLow,?_,?_,?_,?_,?_⟩
  · simp only [UInt64.sub_eq_add_neg, UInt64.add_assoc]
    rfl
  · omega
  · omega
  · change ACC_MEM_LO.toNat ≤ (ir.vregs 176 + 8).toNat
    rw [pointer, keyOffset]
    omega
  · change (ir.vregs 176 + 8).toNat + 32 ≤ 2 ^ 64
    rw [pointer, keyOffset]
    omega

private theorem allocation_meta (s : SvmState) (system vault seeds buffer : Ptr) :
    (Create.allocationState s system vault seeds buffer).toMeta = s.toMeta := by rfl

/-- Allocate's complete native-input relation now follows from operational
reachability and transaction/stack geometry. No live image, System key,
native-success or desired output premise is supplied. Seed privileges and
write-window decoding remain the other parts of the CPI admissibility gate. -/
theorem allocate_inputs {x : LowerObservation.Input} {specs ixLen f fc depth saved ir env args rest}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (room : 568 ≤ x.initStackSp.toNat) (stackLow : x.initStackSp.toNat ≤ ACC_MEM_LO.toNat)
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall (some 576) "sol_invoke_signed_c" args :: rest)) ir env) :
    CompilerNativeCpi.Inputs (privateRegion x.initStackSp) (privateRegion x.initStackSp)
      (SvmState.ofMemMeta ir.mem env)
      (Create.invocation (SvmState.ofMemMeta ir.mem env) (x.initStackSp - 168)) := by
  rcases MachineCpiPrefixReach.cpi_origin reach with ⟨start,host,_,_,origin,run⟩ |
      ⟨_,_,impossible,_⟩
  · have g := geometry layout headroom room stackLow (Or.inl rfl) origin
    have pin := MachineCpiSystemGuard.at_block (Or.inl rfl) origin
    have image := MachineCpiMarshallingReach.allocate_from_reached_block origin 0 ir env run
    let source := Create.allocationState (SvmState.ofMemMeta start.mem host) (start.vregs 176)
      (accPtr x.ptr [] 0) (start.vregs 534) (x.initStackSp - 168)
    have exactState : SvmState.ofMemMeta ir.mem env = source := by
      have metadata : source.toMeta = host := allocation_meta _ _ _ _ _
      calc
        SvmState.ofMemMeta ir.mem env = SvmState.ofMemMeta source.mem env :=
          congrArg (fun mem => SvmState.ofMemMeta mem env) image.1
        _ = SvmState.ofMemMeta source.mem source.toMeta :=
          congrArg (SvmState.ofMemMeta source.mem) (image.2.trans metadata.symm)
        _ = source := SvmState.ofMemMeta_toMeta source
    rw [exactState]
    exact MachineCpiInputs.allocation_inputs _ _ _ _ _ _ g pin
  · cases impossible

end VaultV1.Proofs.MachineCpiNativeInputsReach
