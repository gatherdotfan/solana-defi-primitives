import VaultV1.Proofs.InboundTransfer
import VaultV1.Proofs.InboundRollback

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.InboundSite

/-! A fixed installed Vault handler for repeated calls in ONE enclosing VM
execution. The handler is not reinstalled between calls; captured sysvars and
the registered program are preserved by actual runtime transitions. -/

structure Installed (program : Pubkey) (environment : SvmState)
    (fallback : VerifyCpiFullHandler) (s : SvmState) : Prop where
  handler : s.cpiHandler = fun mem inv =>
    (calleeLinkedCpiFullHandler program (calleeEntryOfProgram entrypoint) environment fallback mem inv).1
  registered : pubkeyToBytes program ∈ s.linkedCalleeProgs
  rent : s.rent = environment.rent

theorem initial (caller : SvmState) (program : Pubkey) :
    Installed program caller (fun mem inv => (caller.cpiHandler mem inv, caller.cpiReturnDataHandler mem inv))
      (InboundRuntime.linked caller program) := by
  exact ⟨rfl, List.mem_cons_self, rfl⟩

private theorem metadata {s t : SvmState} {ix infos count seeds groups : UInt64}
    (run : sysInvokeSignedC ix infos count seeds groups s = .ok 0 t) :
    t.cpiHandler = s.cpiHandler ∧ t.linkedCalleeProgs = s.linkedCalleeProgs ∧
      t.rent = s.rent ∧ t.callerSlotPrivileges = s.callerSlotPrivileges := by
  unfold sysInvokeSignedC at run
  split at run
  · cases run
  · dsimp only at run
    split at run
    · cases run
    · split at run
      · cases run
      · split at run
        · cases run
        · split at run
          · cases run
          · split at run
            · cases run
            · split at run
              · cases run
              · cases run; exact ⟨rfl, rfl, rfl, rfl⟩

/-- The same handler/environment binding survives every successful runtime CPI,
including calls to other programs through its fallback. -/
theorem preserved {s t environment : SvmState} {program : Pubkey} {fallback : VerifyCpiFullHandler}
    (installed : Installed program environment fallback s) {ix infos count seeds groups : UInt64}
    (run : sysInvokeSignedC ix infos count seeds groups s = .ok 0 t) :
    Installed program environment fallback t := by
  obtain ⟨handler, registered, rent, _⟩ := metadata run
  exact ⟨handler.trans installed.handler, by rw [registered]; exact installed.registered, rent.trans installed.rent⟩

theorem committed_mode {s environment : SvmState} {program : Pubkey} {fallback : VerifyCpiFullHandler}
    (installed : Installed program environment fallback s) {inv : CpiInvocation}
    (target : isProgInv program s.mem inv) : cpiModeOf s inv = .committed := by
  have key := (isProgInv_iff_readPubkey program s inv).mp target
  have bytes : memReadBytes s.mem inv.progKeyPtr 32 = pubkeyToBytes program := by
    rw [memReadBytes_32_eq_pubkeyToBytes]
    exact congrArg pubkeyToBytes key
  have member : s.linkedCalleeProgs.contains (pubkeyToBytes program) = true :=
    List.contains_iff_mem.mpr installed.registered
  simp only [cpiModeOf, bytes, member, ite_true]

/-- Actual call-site execution under a fixed installed hook constructs the real
callee run and exact committed writeback. -/
theorem success {s t environment : SvmState} {program : Pubkey} {fallback : VerifyCpiFullHandler}
    (installed : Installed program environment fallback s) {ix infos count seeds groups : UInt64}
    (target : isProgInv program s.mem (InboundRuntime.invocation s ix infos count seeds groups))
    (length : (InboundRuntime.invocation s ix infos count seeds groups).dataLen = 9)
    (opcode : s.mem (InboundRuntime.invocation s ix infos count seeds groups).dataPtr = 1)
    (run : sysInvokeSignedC ix infos count seeds groups s = .ok 0 t) :
    let inv := InboundRuntime.invocation s ix infos count seeds groups
    ∃ cs post, marshalCpiCalleeState program s.mem inv = some cs ∧
      withdraw ACC_MEM_LO (mkCalleeState environment cs) = .ok () post ∧
      ∀ a, t.mem a =
        if cpiAddrWritable s.mem (commitCpiCalleeWritable s.mem inv post) inv a .committed
        then commitCpiCalleeWritable s.mem inv post a else s.mem a := by
  obtain ⟨_, _, _, proposed, called, _, _, _, _, frame, _⟩ :=
    sysInvokeSignedC_ok0_elim ix infos count seeds groups s t run
  rw [installed.handler] at called
  obtain ⟨cs, post, marshaled, executed, writeback⟩ :=
    InboundCpi.full_vault_withdrawal_success target length opcode called
  refine ⟨cs, post, marshaled, executed, ?_⟩
  intro a
  have actual := frame a
  change t.mem a = if cpiAddrWritable s.mem proposed
    (InboundRuntime.invocation s ix infos count seeds groups) a
    (cpiModeOf s (InboundRuntime.invocation s ix infos count seeds groups)) then proposed a else s.mem a at actual
  rwa [committed_mode installed target, writeback] at actual

/-- Exact debit, credit and reserve for actual calls through the same installed
handler, ready for induction over a VM trace with stable caller slot addresses. -/
theorem transfer {s t environment : SvmState} {program : Pubkey} {fallback : VerifyCpiFullHandler}
    (installed : Installed program environment fallback s) {ix infos count seeds groups : UInt64}
    {authority vault recipient : CpiAccountInfo}
    (target : isProgInv program s.mem (InboundRuntime.invocation s ix infos count seeds groups))
    (length : (InboundRuntime.invocation s ix infos count seeds groups).dataLen = 9)
    (opcode : s.mem (InboundRuntime.invocation s ix infos count seeds groups).dataPtr = 1)
    (resolved : resolveCpiInfos s.mem (InboundRuntime.invocation s ix infos count seeds groups) =
      some [authority, vault, recipient])
    (unique : ([authority, vault, recipient].map (cpiInfoKey s.mem)).Nodup)
    (vaultBound : vault.lamportsPtr.toNat + 8 ≤ 2 ^ 64)
    (recipientBound : recipient.lamportsPtr.toNat + 8 ≤ 2 ^ 64)
    (separate : ∀ k : Nat, k < 8 → InboundWriteback.OutsideAccountWrites recipient
      (vault.lamportsPtr + UInt64.ofNat k))
    (run : sysInvokeSignedC ix infos count seeds groups s = .ok 0 t) :
    let amount := (s.readU64 ((InboundRuntime.invocation s ix infos count seeds groups).dataPtr + 1)).toNat
    (t.readU64 vault.lamportsPtr).toNat + amount = (s.readU64 vault.lamportsPtr).toNat ∧
      (t.readU64 recipient.lamportsPtr).toNat = (s.readU64 recipient.lamportsPtr).toNat + amount ∧
      effectiveReserve s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits ≤
        (t.readU64 vault.lamportsPtr).toNat ∧ 0 < (t.readU64 vault.lamportsPtr).toNat := by
  obtain ⟨cs, post, marshaled, executed, frame⟩ := success installed target length opcode run
  have flags := InboundWriteback.withdrawal_writable marshaled resolved unique executed
  have vMember := resolveCpiInfos_mem_subset resolved vault (by simp)
  have rMember := resolveCpiInfos_mem_subset resolved recipient (by simp)
  have vWord := InboundWriteback.word_agree t.mem
    (commitCpiCalleeWritable s.mem (InboundRuntime.invocation s ix infos count seeds groups) post)
    vault.lamportsPtr (fun k hk => by
      rw [frame, InboundRuntime.committed_lamport_writable vMember flags.1 k hk]; rfl)
  have rWord := InboundWriteback.word_agree t.mem
    (commitCpiCalleeWritable s.mem (InboundRuntime.invocation s ix infos count seeds groups) post)
    recipient.lamportsPtr (fun k hk => by
      rw [frame, InboundRuntime.committed_lamport_writable rMember flags.2 k hk]; rfl)
  have proposal := InboundTransfer.proposal_transfer marshaled resolved unique vaultBound recipientBound separate executed
  change t.readU64 vault.lamportsPtr = _ at vWord
  change t.readU64 recipient.lamportsPtr = _ at rWord
  dsimp only
  rw [vWord, rWord, installed.rent]
  exact proposal

/-- Actual successful CPI keeps the original authenticated caller slot table. -/
theorem caller_slots_preserved {s t : SvmState} {ix infos count seeds groups : UInt64}
    (run : sysInvokeSignedC ix infos count seeds groups s = .ok 0 t) :
    t.callerSlotPrivileges = s.callerSlotPrivileges := (metadata run).2.2.2

end VaultV1.Proofs.InboundSite
