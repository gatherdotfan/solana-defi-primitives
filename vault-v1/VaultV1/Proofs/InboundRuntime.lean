import VaultV1.Proofs.InboundCpi
import VaultV1.Proofs.InboundWriteback

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.InboundRuntime

/-! Actual linked CPI syscall composition. The caller state, decoded descriptors
and their memory separation are explicit inputs. No callee success, writeback
result, signer bit or conservation equation is assumed. These lemmas concern
one actual syscall; the enclosing caller's later execution is a separate edge. -/

abbrev linked (caller : SvmState) (program : Pubkey) : SvmState :=
  withCalleeLinkedCpi caller program (calleeEntryOfProgram entrypoint)

abbrev invocation (s : SvmState) (ix infos count seeds groups : UInt64) : CpiInvocation :=
  decodeCpiInvocation s.mem ix infos count seeds groups
    s.callerProgramId s.txDataAllocated s.callerSlotPrivileges

/-- The SDK selects committed writeback for this actually installed callee. -/
theorem linked_mode {caller : SvmState} {program : Pubkey} {inv : CpiInvocation}
    (target : isProgInv program caller.mem inv) :
    cpiModeOf (linked caller program) inv = .committed := by
  have key := (isProgInv_iff_readPubkey program caller inv).mp target
  have bytes : memReadBytes caller.mem inv.progKeyPtr 32 = pubkeyToBytes program := by
    rw [memReadBytes_32_eq_pubkeyToBytes]
    exact congrArg pubkeyToBytes key
  simp only [cpiModeOf, linked, withCalleeLinkedCpi, bytes, List.contains_cons,
    beq_self_eq_true, Bool.true_or, ite_true]

/-- Successful real `sysInvokeSignedC` constructs the executed callee state and
its real filtered writeback. All input decoding and admission guards are still
those of the SDK runtime. -/
theorem syscall_success {caller after : SvmState} {program : Pubkey}
    {ix infos count seeds groups : UInt64}
    (target : isProgInv program caller.mem (invocation caller ix infos count seeds groups))
    (length : (invocation caller ix infos count seeds groups).dataLen = 9)
    (opcode : caller.mem (invocation caller ix infos count seeds groups).dataPtr = 1)
    (run : sysInvokeSignedC ix infos count seeds groups (linked caller program) = .ok 0 after) :
    let inv := invocation caller ix infos count seeds groups
    ∃ cs post, marshalCpiCalleeState program caller.mem inv = some cs ∧
      withdraw ACC_MEM_LO (mkCalleeState caller cs) = .ok () post ∧
      ∀ a, after.mem a =
        if cpiAddrWritable caller.mem (commitCpiCalleeWritable caller.mem inv post) inv a .committed
        then commitCpiCalleeWritable caller.mem inv post a else caller.mem a := by
  obtain ⟨_, _, _, proposed, called, _, _, _, _, frame, _⟩ :=
    sysInvokeSignedC_ok0_elim ix infos count seeds groups (linked caller program) after run
  obtain ⟨cs, post, marshaled, executed, writeback⟩ :=
    InboundCpi.full_vault_withdrawal_success target length opcode called
  refine ⟨cs, post, marshaled, executed, ?_⟩
  intro a
  have result := frame a
  change after.mem a = if cpiAddrWritable caller.mem proposed
    (invocation caller ix infos count seeds groups) a
    (cpiModeOf (linked caller program) (invocation caller ix infos count seeds groups))
    then proposed a else caller.mem a at result
  rwa [linked_mode target, writeback] at result

/-- Every balance byte of an admitted writable descriptor survives the committed
writeback filter. This follows from the actual window predicate. -/
theorem committed_lamport_writable {mem proposed : Ptr → UInt8} {inv : CpiInvocation}
    {info : CpiAccountInfo} (member : info ∈ inv.infos)
    (writable : cpiMetaAllowsWrite mem inv info = true) (k : Nat) (small : k < 8) :
    cpiAddrWritable mem proposed inv (info.lamportsPtr + UInt64.ofNat k) .committed = true := by
  unfold cpiAddrWritable
  apply List.any_eq_true.mpr
  refine ⟨info, member, ?_⟩
  have sub : info.lamportsPtr + UInt64.ofNat k - info.lamportsPtr = UInt64.ofNat k := by
    rw [UInt64.add_comm, UInt64.add_sub_cancel]
  have lt : UInt64.ofNat k < (8 : UInt64) := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat]
    change k % 2 ^ 64 < 8
    omega
  have mode : (CpiWritebackMode.committed == CpiWritebackMode.committed) = true := rfl
  simp [cpiAccountWritable, cpiWriteWindowOf, writable, mode, CpiWriteWindow.contains, sub, lt]

/-- The complete successful runtime call conserves both balance words. Writable
flags are derived from the actual Vault validation, not supplied as premises. -/
theorem syscall_conservation {caller after : SvmState} {program : Pubkey}
    {ix infos count seeds groups : UInt64} {authority vault recipient : CpiAccountInfo}
    (target : isProgInv program caller.mem (invocation caller ix infos count seeds groups))
    (length : (invocation caller ix infos count seeds groups).dataLen = 9)
    (opcode : caller.mem (invocation caller ix infos count seeds groups).dataPtr = 1)
    (resolved : resolveCpiInfos caller.mem (invocation caller ix infos count seeds groups) =
      some [authority, vault, recipient])
    (unique : ([authority, vault, recipient].map (cpiInfoKey caller.mem)).Nodup)
    (vaultBound : vault.lamportsPtr.toNat + 8 ≤ 2 ^ 64)
    (recipientBound : recipient.lamportsPtr.toNat + 8 ≤ 2 ^ 64)
    (separate : ∀ k : Nat, k < 8 → InboundWriteback.OutsideAccountWrites recipient
      (vault.lamportsPtr + UInt64.ofNat k))
    (run : sysInvokeSignedC ix infos count seeds groups (linked caller program) = .ok 0 after) :
    (after.readU64 vault.lamportsPtr).toNat + (after.readU64 recipient.lamportsPtr).toNat =
      (caller.readU64 vault.lamportsPtr).toNat + (caller.readU64 recipient.lamportsPtr).toNat := by
  obtain ⟨cs, post, marshaled, executed, frame⟩ := syscall_success target length opcode run
  have flags := InboundWriteback.withdrawal_writable marshaled resolved unique executed
  have vMember := resolveCpiInfos_mem_subset resolved vault (by simp)
  have rMember := resolveCpiInfos_mem_subset resolved recipient (by simp)
  have vWord := InboundWriteback.word_agree after.mem
    (commitCpiCalleeWritable caller.mem (invocation caller ix infos count seeds groups) post)
    vault.lamportsPtr (fun k hk => by rw [frame, committed_lamport_writable vMember flags.1 k hk]; rfl)
  have rWord := InboundWriteback.word_agree after.mem
    (commitCpiCalleeWritable caller.mem (invocation caller ix infos count seeds groups) post)
    recipient.lamportsPtr (fun k hk => by rw [frame, committed_lamport_writable rMember flags.2 k hk]; rfl)
  change (memReadU64 after.mem _).toNat + (memReadU64 after.mem _).toNat = _
  rw [vWord, rWord]
  exact InboundWriteback.withdrawal_conservation marshaled resolved unique vaultBound recipientBound separate executed

end VaultV1.Proofs.InboundRuntime
