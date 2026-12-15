import VaultV1.Proofs.MachinePdaRouteExecution
import VaultV1.Proofs.MachinePdaLocalPointerWords
import VaultV1.Proofs.MachinePdaLocalLengths
import VaultV1.Proofs.MachinePdaFinalSeedVisibility

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerHelperABI
open LeanSVM.Compiler.LowerSyscallFraming
open LowerProofs ProgramRefinement ProgramCallRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachinePdaNamespaceVisibility
open ArtifactMachine MachineFrameGeometry MachineCpiVisibility

private theorem workspace_seed (sp : UInt64) (room : 568 ≤ sp.toNat)
    (off len : Nat) (fits : off + len ≤ 448) :
    BytesVisible (privateRegion sp) (sp - 448 + UInt64.ofNat off) len := by
  apply bytes_of_offsets
  intro i inside
  exact workspace_offsets sp room off len fits i inside

private theorem initial_namespace (sp : UInt64) (room : 568 ≤ sp.toNat) :
    BytesVisible (privateRegion sp) (sp - 392) 8 := by
  have visible := workspace_seed sp room 56 8 (by decide)
  have offset : -(448 : UInt64) + 56 = -392 := by decide
  simpa only [UInt64.sub_eq_add_neg, UInt64.add_assoc, UInt64.reduceOfNat,
    offset] using visible

private theorem vault_namespace (sp : UInt64) (room : 568 ≤ sp.toNat) :
    BytesVisible (privateRegion sp) (sp - 264) 8 := by
  have visible := workspace_seed sp room 184 8 (by decide)
  have offset : -(448 : UInt64) + 184 = -264 := by decide
  simpa only [UInt64.sub_eq_add_neg, UInt64.add_assoc, UInt64.reduceOfNat,
    offset] using visible

/-- The first Squads PDA reads its namespace from the actual source workspace. -/
theorem first_namespace {x : LowerObservation.Input} {f fc depth saved ir env dst rest}
    (room : 568 ≤ x.initStackSp.toNat)
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_try_find_program_address"
        #[503,323,445,505,501] :: rest)) ir env) :
    BytesVisible (privateRegion x.initStackSp)
      ((SvmState.ofMemMeta ir.mem env).readU64 (x.initStackSp - 368))
      ((SvmState.ofMemMeta ir.mem env).readU64 (x.initStackSp - 360)).toNat := by
  have pointer := MachinePdaLocalPointerWords.multisig_namespace_word reach
  have length := MachinePdaLocalLengths.reached_site
    MachinePdaLocalLengths.multisig_namespace_length reach
  have length' : loadBytes ir.mem (x.initStackSp - 360) .b8 = 8 := by
    simpa only [show signExt16 (-360) = -(360 : UInt64) by decide,
      UInt64.add_neg_eq_sub] using length
  simpa only [svmState_readU64_eq_loadBytes, SvmState.ofMemMeta, pointer,
    length', UInt64.reduceToNat] using initial_namespace x.initStackSp room

/-- The second Squads PDA still reads the namespace through the original
descriptor, after the first host call and the intervening blocks. -/
theorem second_namespace {x : LowerObservation.Input} {f fc depth saved ir env dst rest}
    (room : 568 ≤ x.initStackSp.toNat)
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_try_find_program_address"
        #[503,258,445,505,501] :: rest)) ir env) :
    BytesVisible (privateRegion x.initStackSp)
      ((SvmState.ofMemMeta ir.mem env).readU64 (x.initStackSp - 368))
      ((SvmState.ofMemMeta ir.mem env).readU64 (x.initStackSp - 360)).toNat := by
  have words := MachinePdaRouteExecution.second_pda_namespace_words room reach
  rcases words with ⟨pointer,length⟩
  simpa only [svmState_readU64_eq_loadBytes, SvmState.ofMemMeta, pointer,
    length, UInt64.reduceToNat] using initial_namespace x.initStackSp room

/-- The Vault PDA reads its namespace from the actual source workspace. -/
theorem vault_namespace_reached {x : LowerObservation.Input} {f fc depth saved ir env dst rest}
    (room : 568 ≤ x.initStackSp.toNat)
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_try_find_program_address"
        #[534,209,212,535,536] :: rest)) ir env) :
    BytesVisible (privateRegion x.initStackSp)
      ((SvmState.ofMemMeta ir.mem env).readU64 (x.initStackSp - 256))
      ((SvmState.ofMemMeta ir.mem env).readU64 (x.initStackSp - 248)).toNat := by
  have pointer := MachinePdaLocalPointerWords.vault_namespace_word reach
  have length := MachinePdaLocalLengths.reached_site
    MachinePdaLocalLengths.vault_namespace_length reach
  have length' : loadBytes ir.mem (x.initStackSp - 248) .b8 = 8 := by
    simpa only [show signExt16 (-248) = -(248 : UInt64) by decide,
      UInt64.add_neg_eq_sub] using length
  simpa only [svmState_readU64_eq_loadBytes, SvmState.ofMemMeta, pointer,
    length', UInt64.reduceToNat] using vault_namespace x.initStackSp room

/-- All three referenced seed windows of the first reached Squads PDA are
outside the compiler spill interval. -/
theorem first_references {x : LowerObservation.Input} {specs ixLen f fc depth saved ir env dst rest}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (room : 568 ≤ x.initStackSp.toNat)
    (stackLow : x.initStackSp.toNat ≤ ACC_MEM_LO.toNat)
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_try_find_program_address"
        #[503,323,445,505,501] :: rest)) ir env) :
    MachinePdaDescriptors.RefBytesVisible (privateRegion x.initStackSp)
      (SvmState.ofMemMeta ir.mem env) (x.initStackSp - 368) 3 := by
  have namespaceSeed := first_namespace room reach
  have finalSeed := MachinePdaFinalSeedVisibility.multisig_final_seed
    layout headroom room stackLow reach
  have second : BytesVisible (privateRegion x.initStackSp)
      ((SvmState.ofMemMeta ir.mem env).readU64 (x.initStackSp - 352))
      ((SvmState.ofMemMeta ir.mem env).readU64 (x.initStackSp - 344)).toNat := by
    have pointer := MachinePdaLocalPointerWords.multisig_creator_word reach
    have length := MachinePdaLocalLengths.reached_site
      MachinePdaLocalLengths.multisig_creator_length reach
    have length' : loadBytes ir.mem (x.initStackSp - 344) .b8 = 8 := by
      simpa only [show signExt16 (-344) = -(344 : UInt64) by decide,
        UInt64.add_neg_eq_sub] using length
    simpa only [svmState_readU64_eq_loadBytes, SvmState.ofMemMeta, pointer,
      length', UInt64.reduceToNat] using initial_namespace x.initStackSp room
  simpa only [MachinePdaDescriptors.RefBytesVisible, UInt64.sub_eq_add_neg,
    UInt64.add_assoc,
    show -(368 : UInt64) + 8 = -360 by decide,
    show -(368 : UInt64) + 16 = -352 by decide,
    show -(368 : UInt64) + 24 = -344 by decide,
    show -(368 : UInt64) + 32 = -336 by decide,
    show -(368 : UInt64) + 40 = -328 by decide,
    show -(352 : UInt64) + 8 = -344 by decide,
    show -(352 : UInt64) + 16 = -336 by decide,
    show (16 : UInt64) + 8 = 24 by decide,
    show -(352 : UInt64) + 24 = -328 by decide,
    show -(336 : UInt64) + 8 = -328 by decide] using
    (show BytesVisible (privateRegion x.initStackSp)
        ((SvmState.ofMemMeta ir.mem env).readU64 (x.initStackSp - 368))
        ((SvmState.ofMemMeta ir.mem env).readU64 (x.initStackSp - 360)).toNat ∧
      BytesVisible (privateRegion x.initStackSp)
        ((SvmState.ofMemMeta ir.mem env).readU64 (x.initStackSp - 352))
        ((SvmState.ofMemMeta ir.mem env).readU64 (x.initStackSp - 344)).toNat ∧
      BytesVisible (privateRegion x.initStackSp)
        ((SvmState.ofMemMeta ir.mem env).readU64 (x.initStackSp - 336))
        ((SvmState.ofMemMeta ir.mem env).readU64 (x.initStackSp - 328)).toNat ∧ True
      from ⟨namespaceSeed, second, finalSeed, trivial⟩)

/-- Both referenced seed windows of the reached Vault PDA are outside compiler spills. -/
theorem vault_references {x : LowerObservation.Input} {specs ixLen f fc depth saved ir env dst rest}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (room : 568 ≤ x.initStackSp.toNat)
    (stackLow : x.initStackSp.toNat ≤ ACC_MEM_LO.toNat)
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_try_find_program_address"
        #[534,209,212,535,536] :: rest)) ir env) :
    MachinePdaDescriptors.RefBytesVisible (privateRegion x.initStackSp)
      (SvmState.ofMemMeta ir.mem env) (x.initStackSp - 256) 2 := by
  have namespaceSeed := vault_namespace_reached room reach
  have finalSeed := MachinePdaFinalSeedVisibility.vault_final_seed
    layout headroom room stackLow reach
  simpa only [MachinePdaDescriptors.RefBytesVisible, UInt64.sub_eq_add_neg,
    UInt64.add_assoc,
    show -(256 : UInt64) + 8 = -248 by decide,
    show -(256 : UInt64) + 16 = -240 by decide,
    show -(256 : UInt64) + 24 = -232 by decide,
    show -(240 : UInt64) + 8 = -232 by decide] using
    (show BytesVisible (privateRegion x.initStackSp)
        ((SvmState.ofMemMeta ir.mem env).readU64 (x.initStackSp - 256))
        ((SvmState.ofMemMeta ir.mem env).readU64 (x.initStackSp - 248)).toNat ∧
      BytesVisible (privateRegion x.initStackSp)
        ((SvmState.ofMemMeta ir.mem env).readU64 (x.initStackSp - 240))
        ((SvmState.ofMemMeta ir.mem env).readU64 (x.initStackSp - 232)).toNat ∧ True
      from ⟨namespaceSeed, finalSeed, trivial⟩)

/-- The first reached PDA call has a proved compiler-spill frame without a
source/IR memory identity premise. -/
theorem first_host_frame {x : LowerObservation.Input} {specs ixLen f fc depth saved ir env dst rest}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (room : 568 ≤ x.initStackSp.toNat)
    (stackLow : x.initStackSp.toNat ≤ ACC_MEM_LO.toNat)
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_try_find_program_address"
        #[503,323,445,505,501] :: rest)) ir env)
    (machMem : UInt64 → UInt8) (rv : UInt64) (post : UInt64 → UInt8)
    (env' : SvmMeta)
    (agree : MemAgreeOutside (privateRegion x.initStackSp) ir.mem machMem) :
    SpillFrame (privateRegion x.initStackSp) (privateRegion x.initStackSp)
      (fun m => solanaSyscallSem.call "sol_try_find_program_address"
        (evalCallArgs ir #[503,323,445,505,501]) m env)
      ir.mem machMem rv post env' := by
  have zero := (MachineReach.syscall_entry reach).2.2.1
  subst depth
  exact MachinePdaDescriptors.reached_frame_of_ref_bytes layout reach room stackLow
    (x.initStackSp - 368) 3 (x.initStackSp - 424) (x.initStackSp - 304)
    (x.initStackSp - 375) (MachinePdaCpiArgs.reached_multisig_args reach)
    machMem rv post env' agree
    (first_references layout headroom room stackLow reach)

end VaultV1.Proofs.MachinePdaNamespaceVisibility
