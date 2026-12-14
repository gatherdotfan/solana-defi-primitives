import VaultV1.Proofs.MachineProgramPointerReach
import VaultV1.Proofs.MachinePdaHost

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.LowerSyscallFraming
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineProgramKeyGeometry
open ArtifactMachine MachineCpiVisibility MachineFrameGeometry MachineRegisterSites

/-- The canonical program-ID tail of a valid serialized instruction is an
account-region 32-byte buffer with no modular pointer wrap. -/
theorem serialized_program_bounds {s : SvmState} {input : Ptr}
    {specs : List SerializedAccSpec} {ixLen : UInt64}
    (layout : ValidSerializedInput s input specs ixLen) :
    ACC_MEM_LO.toNat ≤ (afterAccsPtr input specs + 8 + ixLen).toNat ∧
    (afterAccsPtr input specs + 8 + ixLen).toNat + 32 ≤ 2 ^ 64 := by
  have after : (afterAccsPtr input specs).toNat =
      input.toNat + 8 + totalAccsBytes specs := by
    simpa only [afterAccsPtr, totalAccsBytes] using
      layout.accPtr_toNat (Nat.le_refl specs.length)
  have plus8 : (afterAccsPtr input specs + 8).toNat =
      input.toNat + 8 + totalAccsBytes specs + 8 := by
    rw [u64_add_toNat_noWrap (by
      simp only [UInt64.reduceToNat]
      rw [after]
      have := layout.noWrap
      omega), after]
    rfl
  have program : (afterAccsPtr input specs + 8 + ixLen).toNat =
      input.toNat + 8 + totalAccsBytes specs + 8 + ixLen.toNat := by
    rw [u64_add_toNat_noWrap (by rw [plus8]; have := layout.noWrap; omega), plus8]
  rw [program]
  have above := layout.aboveAccLo
  have bound := layout.noWrap
  constructor <;> omega

/-- Every reached PDA call reads its program key outside compiler spill memory.
The two Squads policy calls use a fixed source-workspace key; the Vault call
uses the original serialized program-ID tail through authenticated vreg 212. -/
theorem reached_pda_program_visible {x : LowerObservation.Input} {f : Func}
    {fc : FuncCert} {saved : List (UInt64 × Nat × Nat)} {ir : IRState}
    {env : SvmMeta} {dst : Option VReg} {args : Array VReg} {rest : List Stmt}
    {specs : List SerializedAccSpec} {ixLen : UInt64}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.syscall dst "sol_try_find_program_address" args :: rest)) ir env)
    (room : 568 ≤ x.initStackSp.toNat)
    (stackLow : x.initStackSp.toNat ≤ ACC_MEM_LO.toNat) :
    BytesVisible (privateRegion x.initStackSp) (evalCallArgs ir args).2.2.1 32 := by
  have workspace : BytesVisible (privateRegion x.initStackSp) (x.initStackSp - 424) 32 := by
    have offsets := workspace_offsets x.initStackSp room 24 32 (by decide)
    have constant : -(448 : UInt64) + UInt64.ofNat 24 = -(424 : UInt64) := by decide
    have addr : x.initStackSp - 448 + UInt64.ofNat 24 = x.initStackSp - 424 := by
      simpa only [UInt64.sub_eq_add_neg, UInt64.add_assoc, UInt64.reduceOfNat] using
        congrArg (fun t : UInt64 => x.initStackSp + t) constant
    apply bytes_of_offsets
    intro off inside
    have v := offsets off inside
    rw [addr] at v
    exact v
  obtain ⟨needs, req, sound⟩ := MachineRegisterSites.reached_requirements reach
  change (if args == #[503,323,445,505,501] then some
    [.stackBase 503 (-368), .reg (.eqImm 323 3), .stackBase 445 (-424),
     .stackBase 505 (-304), .stackBase 501 (-375)]
    else if args == #[503,258,445,505,501] then some
    [.stackBase 503 (-368), .reg (.eqImm 258 4), .stackBase 445 (-424),
     .stackBase 505 (-304), .stackBase 501 (-375)]
    else if args == #[534,209,212,535,536] then some
    [.stackBase 534 (-256), .reg (.eqImm 209 2),
     .stackBase 535 (-208), .stackBase 536 (-176)] else none) = some needs at req
  split at req
  · rename_i same
    have argsEq : args = #[503,323,445,505,501] := eq_of_beq same
    subst args; cases req
    have key := sound (.stackBase 445 (-424)) (by simp)
    change ir.vregs 445 = ir.stackPtr + LeanSVM.Compiler.Proofs.signExt16 (-424) at key
    have stack := (MachineReach.syscall_entry reach).2.2.2.2
    rw [stack, show LeanSVM.Compiler.Proofs.signExt16 (-424) = -(424 : UInt64) by decide,
      UInt64.add_neg_eq_sub] at key
    change BytesVisible (privateRegion x.initStackSp) (ir.vregs 445) 32
    rw [key]
    exact workspace
  · split at req
    · rename_i same
      have argsEq : args = #[503,258,445,505,501] := eq_of_beq same
      subst args; cases req
      have key := sound (.stackBase 445 (-424)) (by simp)
      change ir.vregs 445 = ir.stackPtr + LeanSVM.Compiler.Proofs.signExt16 (-424) at key
      have stack := (MachineReach.syscall_entry reach).2.2.2.2
      rw [stack, show LeanSVM.Compiler.Proofs.signExt16 (-424) = -(424 : UInt64) by decide,
        UInt64.add_neg_eq_sub] at key
      change BytesVisible (privateRegion x.initStackSp) (ir.vregs 445) 32
      rw [key]
      exact workspace
    · split at req
      · rename_i same
        have argsEq : args = #[534,209,212,535,536] := eq_of_beq same
        subst args; cases req
        have used : MachineProgramPointerReach.usesProgramPointer
            (.syscall dst "sol_try_find_program_address" #[534,209,212,535,536]) = true := by
          simp [MachineProgramPointerReach.usesProgramPointer]
        have value := MachineProgramPointerReach.reached_argument layout reach used
        have bounds := serialized_program_bounds layout
        have visible := bytes_of_offsets (privateRegion x.initStackSp)
          (afterAccsPtr x.ptr specs + 8 + ixLen) 32
          (account_offsets x.initStackSp (afterAccsPtr x.ptr specs + 8 + ixLen)
            32 room stackLow bounds.1 bounds.2)
        change BytesVisible (privateRegion x.initStackSp) (ir.vregs 212) 32
        rw [value]
        exact visible
      · cases req

/-- Reached PDA host agreement now needs only the live seed-descriptor and
referenced-byte visibility. The program key and output buffers are derived. -/
theorem reached_pda_frame_of_slices {x : LowerObservation.Input} {f : Func}
    {fc : FuncCert} {saved : List (UInt64 × Nat × Nat)} {ir : IRState}
    {env : SvmMeta} {dst : Option VReg} {args : Array VReg} {rest : List Stmt}
    {specs : List SerializedAccSpec} {ixLen : UInt64}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.syscall dst "sol_try_find_program_address" args :: rest)) ir env)
    (room : 568 ≤ x.initStackSp.toNat)
    (stackLow : x.initStackSp.toNat ≤ ACC_MEM_LO.toNat)
    (p n pid out bp : UInt64) (argsEq : evalCallArgs ir args = (p,n,pid,out,bp))
    (machMem : UInt64 → UInt8) (rv : UInt64) (post : UInt64 → UInt8)
    (env' : SvmMeta)
    (agree : MemAgreeOutside (privateRegion x.initStackSp) ir.mem machMem)
    (slices : SlicesVisible (privateRegion x.initStackSp)
      (SvmState.ofMemMeta ir.mem env) p n.toNat) :
    SpillFrame (privateRegion x.initStackSp) (privateRegion x.initStackSp)
      (fun m => solanaSyscallSem.call "sol_try_find_program_address" (evalCallArgs ir args) m env)
      ir.mem machMem rv post env' := by
  have visible := reached_pda_program_visible layout reach room stackLow
  rw [argsEq] at visible
  exact MachinePdaHost.reached_pda_spill_frame reach room p n pid out bp argsEq
    machMem rv post env' agree slices visible

end VaultV1.Proofs.MachineProgramKeyGeometry
