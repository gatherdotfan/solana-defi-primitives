import VaultV1.Proofs.MachineVaultPdaSeedSource
import VaultV1.Proofs.SquadsAddressPreparation
import VaultV1.Proofs.SquadsAddressCustody

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.LowerSyscallFraming
open LowerProofs ProgramRefinement ProgramCallRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineSquadsPdaSeedSource
open MachineFrameGeometry MachineCpiVisibility MachinePdaDescriptors SquadsAddresses

/-- The first Squads PDA uses two workspace copies of the namespace and the
original multisig create key in authenticated account memory. -/
theorem multisig_source_references (sp buf : Ptr) (multisig : AccountView)
    (index : UInt8) (s : SvmState)
    (room : 568 ≤ sp.toNat) (stackLow : sp.toNat ≤ ACC_MEM_LO.toNat)
    (address : buf = sp - 448 + 24)
    (createAbove : ACC_MEM_LO.toNat ≤ (AccountView.dataPtr multisig + 8).toNat)
    (createBound : (AccountView.dataPtr multisig + 8).toNat + 32 ≤ 2 ^ 64) :
    RefBytesVisible (privateRegion sp) (prepared s buf multisig index) (buf + 56) 3 := by
  have bound : buf.toNat + 160 < 2 ^ 64 := by
    rw [address]
    have w := workspace_buffer sp room 24 160 (by decide)
    have upper : sp.toNat < 2 ^ 64 := sp.toNat_lt
    simp only [UInt64.reduceOfNat] at w
    omega
  have namespaceBuf : BytesVisible (privateRegion sp) (buf + 32) 8 := by
    apply bytes_of_offsets
    intro off inside
    have v := workspace_offsets sp room 56 8 (by decide) off inside
    rw [address]
    have constant : (24 : UInt64) + 32 = 56 := by decide
    rw [UInt64.add_assoc (sp - 448) 24 32, constant]
    simpa only [UInt64.reduceOfNat] using v
  have create : BytesVisible (privateRegion sp) (AccountView.dataPtr multisig + 8) 32 :=
    bytes_of_offsets _ _ _
      (account_offsets sp (AccountView.dataPtr multisig + 8) 32
        room stackLow createAbove createBound)
  simp only [RefBytesVisible, UInt64.add_assoc, UInt64.reduceAdd,
    prepared_word_56 s buf multisig index bound,
    prepared_word_64 s buf multisig index bound,
    prepared_word_72 s buf multisig index bound,
    prepared_word_80 s buf multisig index bound,
    prepared_word_88 s buf multisig index bound,
    prepared_word_96 s buf multisig index bound,
    UInt64.reduceToNat]
  exact ⟨namespaceBuf, namespaceBuf, create, trivial⟩

/-- The second Squads PDA refers only to the same namespace workspace, the
multisig account key, the literal Vault label and custody-index byte. -/
theorem custody_source_references (sp buf : Ptr) (multisig : AccountView)
    (index : UInt8) (s : SvmState) (digest : List UInt8) (bump : UInt8)
    (room : 568 ≤ sp.toNat) (stackLow : sp.toNat ≤ ACC_MEM_LO.toNat)
    (address : buf = sp - 448 + 24) (length : digest.length = 32)
    (keyAbove : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr multisig).toNat)
    (keyBound : (AccountView.keyPtr multisig).toNat + 32 ≤ 2 ^ 64) :
    RefBytesVisible (privateRegion sp)
      (secondInput s buf multisig index digest bump) (buf + 56) 4 := by
  have bound : buf.toNat + 160 < 2 ^ 64 := by
    rw [address]
    have w := workspace_buffer sp room 24 160 (by decide)
    have upper : sp.toNat < 2 ^ 64 := sp.toNat_lt
    simp only [UInt64.reduceOfNat] at w
    omega
  have workspace (off len : Nat) (fits : 24 + off + len ≤ 448) :
      BytesVisible (privateRegion sp) (buf + UInt64.ofNat off) len := by
    apply bytes_of_offsets
    intro i inside
    have v := workspace_offsets sp room (24 + off) len fits i inside
    rw [address]
    simpa only [UInt64.ofNat_add, UInt64.reduceOfNat, UInt64.add_assoc] using v
  have namespaceBuf := workspace 32 8 (by decide)
  have labelBuf := workspace 40 5 (by decide)
  have indexBuf := workspace 48 1 (by decide)
  have keyBuf : BytesVisible (privateRegion sp) (AccountView.keyPtr multisig) 32 :=
    bytes_of_offsets _ _ _
      (account_offsets sp (AccountView.keyPtr multisig) 32
        room stackLow keyAbove keyBound)
  have p0 : (secondInput s buf multisig index digest bump).readU64 (buf + 56) = buf + 32 := by
    unfold secondInput
    rw [custody_word_56 _ _ _ bound,
      pda_output_word _ _ _ _ _ bound length (by decide) (by decide),
      prepared_word_56 s buf multisig index bound]
  have n0 : (secondInput s buf multisig index digest bump).readU64 (buf + 64) = 8 := by
    unfold secondInput
    rw [custody_word_64 _ _ _ bound,
      pda_output_word _ _ _ _ _ bound length (by decide) (by decide),
      prepared_word_64 s buf multisig index bound]
  have p1 := custody_word_72 (pdaOutput (prepared s buf multisig index) buf digest bump)
    buf multisig bound
  have n1 := custody_word_80 (pdaOutput (prepared s buf multisig index) buf digest bump)
    buf multisig bound
  have p2 := custody_word_88 (pdaOutput (prepared s buf multisig index) buf digest bump)
    buf multisig bound
  have n2 := custody_word_96 (pdaOutput (prepared s buf multisig index) buf digest bump)
    buf multisig bound
  have p3 := custody_word_104 (pdaOutput (prepared s buf multisig index) buf digest bump)
    buf multisig bound
  have n3 := custody_word_112 (pdaOutput (prepared s buf multisig index) buf digest bump)
    buf multisig bound
  change (secondInput s buf multisig index digest bump).readU64 (buf + 72) =
    AccountView.keyPtr multisig at p1
  change (secondInput s buf multisig index digest bump).readU64 (buf + 80) = 32 at n1
  change (secondInput s buf multisig index digest bump).readU64 (buf + 88) = buf + 40 at p2
  change (secondInput s buf multisig index digest bump).readU64 (buf + 96) = 5 at n2
  change (secondInput s buf multisig index digest bump).readU64 (buf + 104) = buf + 48 at p3
  change (secondInput s buf multisig index digest bump).readU64 (buf + 112) = 1 at n3
  simp only [RefBytesVisible, UInt64.add_assoc, UInt64.reduceAdd,
    p0, n0, p1, n1, p2, n2, p3, n3, UInt64.reduceToNat]
  exact ⟨namespaceBuf, keyBuf, labelBuf, indexBuf, trivial⟩

/-- Source-to-IR memory equality at the first Squads PDA call transfers its
three proved source seed references into the live machine host input. -/
theorem multisig_reached_references_of_source_mem (sp buf : Ptr)
    (multisig : AccountView) (index : UInt8) (s : SvmState)
    (ir : IRState) (env : SvmMeta)
    (room : 568 ≤ sp.toNat) (stackLow : sp.toNat ≤ ACC_MEM_LO.toNat)
    (address : buf = sp - 448 + 24)
    (createAbove : ACC_MEM_LO.toNat ≤ (AccountView.dataPtr multisig + 8).toNat)
    (createBound : (AccountView.dataPtr multisig + 8).toNat + 32 ≤ 2 ^ 64)
    (same : ir.mem = (prepared s buf multisig index).mem) :
    RefBytesVisible (privateRegion sp) (SvmState.ofMemMeta ir.mem env) (buf + 56) 3 := by
  apply MachineVaultPdaSeedSource.refs_mem_ext _ (prepared s buf multisig index) _ _ _
  · simpa only [SvmState.ofMemMeta] using same.symm
  · exact multisig_source_references sp buf multisig index s room stackLow address
      createAbove createBound

/-- The same transfer for the four-seed custody PDA call, after the first
PDA result and the source's in-place descriptor update. -/
theorem custody_reached_references_of_source_mem (sp buf : Ptr)
    (multisig : AccountView) (index : UInt8) (s : SvmState)
    (digest : List UInt8) (bump : UInt8) (ir : IRState) (env : SvmMeta)
    (room : 568 ≤ sp.toNat) (stackLow : sp.toNat ≤ ACC_MEM_LO.toNat)
    (address : buf = sp - 448 + 24) (length : digest.length = 32)
    (keyAbove : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr multisig).toNat)
    (keyBound : (AccountView.keyPtr multisig).toNat + 32 ≤ 2 ^ 64)
    (same : ir.mem = (secondInput s buf multisig index digest bump).mem) :
    RefBytesVisible (privateRegion sp) (SvmState.ofMemMeta ir.mem env) (buf + 56) 4 := by
  apply MachineVaultPdaSeedSource.refs_mem_ext _
    (secondInput s buf multisig index digest bump) _ _ _
  · simpa only [SvmState.ofMemMeta] using same.symm
  · exact custody_source_references sp buf multisig index s digest bump
      room stackLow address length keyAbove keyBound

/-- Reached first Squads PDA host frame from the actual source seed state;
source/IR memory identity remains an explicit composition premise. -/
theorem multisig_reached_frame_of_source_mem {x : LowerObservation.Input} {f : Func}
    {fc : FuncCert} {saved : List (UInt64 × Nat × Nat)} {ir : IRState}
    {env : SvmMeta} {dst : Option VReg} {args : Array VReg} {rest : List Stmt}
    {specs : List SerializedAccSpec} {ixLen : UInt64}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (reach : Reach ArtifactMachine.program ArtifactMachine.entryCert
      ArtifactMachine.helperCerts x f fc 0 saved
      (.stmts (.syscall dst "sol_try_find_program_address" args :: rest)) ir env)
    (room : 568 ≤ x.initStackSp.toNat)
    (stackLow : x.initStackSp.toNat ≤ ACC_MEM_LO.toNat)
    (buf : Ptr) (multisig : AccountView) (index : UInt8) (s : SvmState)
    (address : buf = x.initStackSp - 448 + 24)
    (createAbove : ACC_MEM_LO.toNat ≤ (AccountView.dataPtr multisig + 8).toNat)
    (createBound : (AccountView.dataPtr multisig + 8).toNat + 32 ≤ 2 ^ 64)
    (argsEq : evalCallArgs ir args =
      (buf + 56, 3, x.initStackSp - 424, x.initStackSp - 304,
        x.initStackSp - 375))
    (same : ir.mem = (prepared s buf multisig index).mem)
    (machMem : UInt64 → UInt8) (rv : UInt64) (post : UInt64 → UInt8)
    (env' : SvmMeta)
    (agree : MemAgreeOutside (privateRegion x.initStackSp) ir.mem machMem) :
    SpillFrame (privateRegion x.initStackSp) (privateRegion x.initStackSp)
      (fun m => solanaSyscallSem.call "sol_try_find_program_address"
        (evalCallArgs ir args) m env) ir.mem machMem rv post env' := by
  have refs := multisig_reached_references_of_source_mem x.initStackSp buf
    multisig index s ir env room stackLow address createAbove createBound same
  exact MachinePdaDescriptors.reached_frame_of_ref_bytes layout reach room stackLow
    (buf + 56) 3 (x.initStackSp - 424) (x.initStackSp - 304)
    (x.initStackSp - 375) argsEq machMem rv post env' agree refs

/-- Reached custody PDA host frame from the source's updated four descriptors,
again conditional only on the pending source/IR memory correspondence. -/
theorem custody_reached_frame_of_source_mem {x : LowerObservation.Input} {f : Func}
    {fc : FuncCert} {saved : List (UInt64 × Nat × Nat)} {ir : IRState}
    {env : SvmMeta} {dst : Option VReg} {args : Array VReg} {rest : List Stmt}
    {specs : List SerializedAccSpec} {ixLen : UInt64}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (reach : Reach ArtifactMachine.program ArtifactMachine.entryCert
      ArtifactMachine.helperCerts x f fc 0 saved
      (.stmts (.syscall dst "sol_try_find_program_address" args :: rest)) ir env)
    (room : 568 ≤ x.initStackSp.toNat)
    (stackLow : x.initStackSp.toNat ≤ ACC_MEM_LO.toNat)
    (buf : Ptr) (multisig : AccountView) (index : UInt8) (s : SvmState)
    (digest : List UInt8) (bump : UInt8)
    (address : buf = x.initStackSp - 448 + 24) (length : digest.length = 32)
    (keyAbove : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr multisig).toNat)
    (keyBound : (AccountView.keyPtr multisig).toNat + 32 ≤ 2 ^ 64)
    (argsEq : evalCallArgs ir args =
      (buf + 56, 4, x.initStackSp - 424, x.initStackSp - 304,
        x.initStackSp - 375))
    (same : ir.mem = (secondInput s buf multisig index digest bump).mem)
    (machMem : UInt64 → UInt8) (rv : UInt64) (post : UInt64 → UInt8)
    (env' : SvmMeta)
    (agree : MemAgreeOutside (privateRegion x.initStackSp) ir.mem machMem) :
    SpillFrame (privateRegion x.initStackSp) (privateRegion x.initStackSp)
      (fun m => solanaSyscallSem.call "sol_try_find_program_address"
        (evalCallArgs ir args) m env) ir.mem machMem rv post env' := by
  have refs := custody_reached_references_of_source_mem x.initStackSp buf multisig
    index s digest bump ir env room stackLow address length keyAbove keyBound same
  exact MachinePdaDescriptors.reached_frame_of_ref_bytes layout reach room stackLow
    (buf + 56) 4 (x.initStackSp - 424) (x.initStackSp - 304)
    (x.initStackSp - 375) argsEq machMem rv post env' agree refs

end VaultV1.Proofs.MachineSquadsPdaSeedSource
