import VaultV1.Proofs.InboundRuntime

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.InboundTransfer

private theorem word_transport (m n : Ptr → UInt8) (p q : Ptr)
    (bytes : ∀ k : Nat, k < 8 → m (p + UInt64.ofNat k) = n (q + UInt64.ofNat k)) :
    memReadU64 m p = memReadU64 n q := by
  have h0 := bytes 0 (by decide)
  have h1 := bytes 1 (by decide)
  have h2 := bytes 2 (by decide)
  have h3 := bytes 3 (by decide)
  have h4 := bytes 4 (by decide)
  have h5 := bytes 5 (by decide)
  have h6 := bytes 6 (by decide)
  have h7 := bytes 7 (by decide)
  simp only [UInt64.reduceOfNat, UInt64.add_zero] at h0 h1 h2 h3 h4 h5 h6 h7
  simp only [memReadU64, memReadU32, UInt64.add_assoc, UInt64.reduceAdd,
    h0, h1, h2, h3, h4, h5, h6, h7]

/-- The caller's exact requested amount is transported through actual CPI
instruction serialization, byte for byte. -/
theorem instruction_amount {program : Pubkey} {mem : Ptr → UInt8} {inv : CpiInvocation}
    {cs : SvmState} (marshaled : marshalCpiCalleeState program mem inv = some cs)
    (length : inv.dataLen = 9) :
    cs.readU64 (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + 1) =
      memReadU64 mem (inv.dataPtr + 1) := by
  apply word_transport
  intro k hk
  have byte := marshalCpiCalleeState_ix_byte marshaled (off := 1 + k) (by rw [length]; change 1 + k < 9; omega)
  simpa only [UInt64.ofNat_add, UInt64.reduceOfNat, UInt64.add_assoc] using byte

/-- The real proposed writeback debits and credits exactly the caller-requested
amount and retains a positive effective reserve. No proposed effect is assumed. -/
theorem proposal_transfer {program : Pubkey} {caller cs post : SvmState}
    {mem : Ptr → UInt8} {inv : CpiInvocation} {authority vault recipient : CpiAccountInfo}
    (marshaled : marshalCpiCalleeState program mem inv = some cs)
    (resolved : resolveCpiInfos mem inv = some [authority, vault, recipient])
    (unique : ([authority, vault, recipient].map (cpiInfoKey mem)).Nodup)
    (vaultBound : vault.lamportsPtr.toNat + 8 ≤ 2 ^ 64)
    (recipientBound : recipient.lamportsPtr.toNat + 8 ≤ 2 ^ 64)
    (separate : ∀ k : Nat, k < 8 → InboundWriteback.OutsideAccountWrites recipient
      (vault.lamportsPtr + UInt64.ofNat k))
    (run : withdraw ACC_MEM_LO (mkCalleeState caller cs) = .ok () post) :
    let next := commitCpiCalleeWritable mem inv post
    let amount := (memReadU64 mem (inv.dataPtr + 1)).toNat
    (memReadU64 next vault.lamportsPtr).toNat + amount = (memReadU64 mem vault.lamportsPtr).toNat ∧
      (memReadU64 next recipient.lamportsPtr).toNat = (memReadU64 mem recipient.lamportsPtr).toNat + amount ∧
      effectiveReserve caller.rent.lamportsPerByteYear caller.rent.exemptionThresholdBits ≤
        (memReadU64 next vault.lamportsPtr).toNat ∧
      0 < (memReadU64 next vault.lamportsPtr).toNat := by
  have original := marshalCpiCalleeState_valid_input marshaled
  have layout : ValidSerializedInput (mkCalleeState caller cs) ACC_MEM_LO
      (cpiCalleeAccSpecs mem inv) inv.dataLen :=
    ⟨original.aboveAccLo, original.noWrap, original.lenLt64,
      original.numAccsEq, original.slotsValid, original.ixLenEq⟩
  have stack := (marshalCpiCalleeState_fields marshaled).2.2.1
  obtain ⟨_, length, _, _, _, debit, credit, reserve, positive, _⟩ := Withdrawal.successful layout
    (by change 448 < cs.stackSp.toNat; rw [stack]; decide)
    (by change cs.stackSp.toNat < ACC_MEM_LO.toNat; rw [stack]; decide)
    (by change cs.stackSp.toNat % 8 = 0; rw [stack]; decide) run
  have flags := InboundWriteback.withdrawal_writable marshaled resolved unique run
  have v := InboundWriteback.slot_fields marshaled resolved unique ⟨1, by decide⟩
  have r := InboundWriteback.slot_fields marshaled resolved unique ⟨2, by decide⟩
  simp only [ValidAccSlot, cpiCalleeAccSpec, Bool.false_eq_true, ite_false,
    List.getElem_cons_succ, List.getElem_cons_zero] at v r
  have vBefore : Transfer.balance (mkCalleeState caller cs)
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1) = memReadU64 mem vault.lamportsPtr := v.2.2.2.2.2.2.1
  have rBefore : Transfer.balance (mkCalleeState caller cs)
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 2) = memReadU64 mem recipient.lamportsPtr := r.2.2.2.2.2.2.1
  have amount := instruction_amount marshaled length
  change (mkCalleeState caller cs).readU64 _ = _ at amount
  rw [vBefore, amount] at debit
  rw [rBefore, amount] at credit
  dsimp only
  rw [InboundWriteback.vault_lamports resolved unique flags.1 vaultBound separate,
    InboundWriteback.recipient_lamports resolved unique flags.2 recipientBound]
  exact ⟨debit, credit, reserve, positive⟩

/-- Exact debit, recipient credit and retained reserve survive the actual
installed syscall's committed writeback filter. -/
theorem syscall_transfer {caller after : SvmState} {program : Pubkey}
    {ix infos count seeds groups : UInt64} {authority vault recipient : CpiAccountInfo}
    (target : isProgInv program caller.mem (InboundRuntime.invocation caller ix infos count seeds groups))
    (length : (InboundRuntime.invocation caller ix infos count seeds groups).dataLen = 9)
    (opcode : caller.mem (InboundRuntime.invocation caller ix infos count seeds groups).dataPtr = 1)
    (resolved : resolveCpiInfos caller.mem (InboundRuntime.invocation caller ix infos count seeds groups) =
      some [authority, vault, recipient])
    (unique : ([authority, vault, recipient].map (cpiInfoKey caller.mem)).Nodup)
    (vaultBound : vault.lamportsPtr.toNat + 8 ≤ 2 ^ 64)
    (recipientBound : recipient.lamportsPtr.toNat + 8 ≤ 2 ^ 64)
    (separate : ∀ k : Nat, k < 8 → InboundWriteback.OutsideAccountWrites recipient
      (vault.lamportsPtr + UInt64.ofNat k))
    (run : sysInvokeSignedC ix infos count seeds groups (InboundRuntime.linked caller program) = .ok 0 after) :
    let amount := (caller.readU64 ((InboundRuntime.invocation caller ix infos count seeds groups).dataPtr + 1)).toNat
    (after.readU64 vault.lamportsPtr).toNat + amount = (caller.readU64 vault.lamportsPtr).toNat ∧
      (after.readU64 recipient.lamportsPtr).toNat = (caller.readU64 recipient.lamportsPtr).toNat + amount ∧
      effectiveReserve caller.rent.lamportsPerByteYear caller.rent.exemptionThresholdBits ≤
        (after.readU64 vault.lamportsPtr).toNat ∧ 0 < (after.readU64 vault.lamportsPtr).toNat := by
  obtain ⟨cs, post, marshaled, executed, frame⟩ := InboundRuntime.syscall_success target length opcode run
  have flags := InboundWriteback.withdrawal_writable marshaled resolved unique executed
  have vMember := resolveCpiInfos_mem_subset resolved vault (by simp)
  have rMember := resolveCpiInfos_mem_subset resolved recipient (by simp)
  have vWord := InboundWriteback.word_agree after.mem
    (commitCpiCalleeWritable caller.mem (InboundRuntime.invocation caller ix infos count seeds groups) post)
    vault.lamportsPtr (fun k hk => by
      rw [frame, InboundRuntime.committed_lamport_writable vMember flags.1 k hk]; rfl)
  have rWord := InboundWriteback.word_agree after.mem
    (commitCpiCalleeWritable caller.mem (InboundRuntime.invocation caller ix infos count seeds groups) post)
    recipient.lamportsPtr (fun k hk => by
      rw [frame, InboundRuntime.committed_lamport_writable rMember flags.2 k hk]; rfl)
  have proposal := proposal_transfer marshaled resolved unique vaultBound recipientBound separate executed
  change memReadU64 after.mem vault.lamportsPtr = _ at vWord
  change after.readU64 vault.lamportsPtr = _ at vWord
  change after.readU64 recipient.lamportsPtr = _ at rWord
  dsimp only
  rw [vWord, rWord]
  exact proposal

end VaultV1.Proofs.InboundTransfer
