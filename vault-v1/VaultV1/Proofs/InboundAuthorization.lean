import VaultV1.Proofs.InboundAuthentication
import VaultV1.Proofs.InboundKeys

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.InboundAuthorization

/-- The actual callee's membership and fixed-destination checks refer to the
original caller Vault bytes, as transported by real CPI serialization. -/
theorem caller_bindings {program : Pubkey} {mem : Ptr → UInt8} {inv : CpiInvocation}
    {caller cs post : SvmState} {authority vault recipient : CpiAccountInfo}
    (marshaled : marshalCpiCalleeState program mem inv = some cs)
    (resolved : resolveCpiInfos mem inv = some [authority, vault, recipient])
    (unique : ([authority, vault, recipient].map (cpiInfoKey mem)).Nodup)
    (dataBound : vault.dataPtr.toNat + 144 ≤ 2 ^ 64)
    (run : withdraw ACC_MEM_LO (mkCalleeState caller cs) = .ok () post) :
    (memReadPubkey mem (vault.dataPtr + keyAOff) = memReadPubkey mem authority.keyPtr ∨
      memReadPubkey mem (vault.dataPtr + keyBOff) = memReadPubkey mem authority.keyPtr ∨
      memReadPubkey mem (vault.dataPtr + keyCOff) = memReadPubkey mem authority.keyPtr) ∧
      memReadPubkey mem (vault.dataPtr + ownerOff) = memReadPubkey mem recipient.keyPtr := by
  have original := marshalCpiCalleeState_valid_input marshaled
  have layout : ValidSerializedInput (mkCalleeState caller cs) ACC_MEM_LO
      (cpiCalleeAccSpecs mem inv) inv.dataLen :=
    ⟨original.aboveAccLo, original.noWrap, original.lenLt64,
      original.numAccsEq, original.slotsValid, original.ixLenEq⟩
  have stack := (marshalCpiCalleeState_fields marshaled).2.2.1
  obtain ⟨_, _, _, conditions, _⟩ := Withdrawal.successful layout
    (by change 448 < cs.stackSp.toNat; rw [stack]; decide)
    (by change cs.stackSp.toNat < ACC_MEM_LO.toNat; rw [stack]; decide)
    (by change cs.stackSp.toNat % 8 = 0; rw [stack]; decide) run
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, destination, member⟩ := conditions
  have length := InboundKeys.vault_length marshaled resolved unique run
  have stored (off : UInt64) (small : off.toNat + 32 ≤ 144) :
      readPubkey (mkCalleeState caller cs)
        (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1) + off) =
      memReadPubkey mem (vault.dataPtr + off) := by
    have read := InboundKeys.stored_key marshaled resolved unique off.toNat
      (by rw [length]; exact small) (by omega)
    change readPubkey cs _ = _
    simpa only [UInt64.ofNat_toNat] using read
  have aKey : readPubkey (mkCalleeState caller cs)
      (AccountView.keyPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0)) =
      memReadPubkey mem authority.keyPtr := InboundSigner.marshaled_first_key (cs := cs) marshaled resolved
  have r := InboundWriteback.slot_fields marshaled resolved unique ⟨2, by decide⟩
  simp only [ValidAccSlot, cpiCalleeAccSpec, Bool.false_eq_true, ite_false,
    List.getElem_cons_succ, List.getElem_cons_zero] at r
  have rKey : readPubkey (mkCalleeState caller cs)
      (AccountView.keyPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 2)) =
      memReadPubkey mem recipient.keyPtr := r.2.2.2.2.1
  rw [stored keyAOff (by decide), stored keyBOff (by decide), stored keyCOff (by decide), aKey] at member
  rw [stored ownerOff (by decide), rKey] at destination
  exact ⟨member, destination⟩

/-- Successful actual inbound withdrawal needs an ORIGINAL stored ordinary key
in the authenticated caller transaction signer set, and credits the stored
recipient. Input-key provenance is derived from serialization and the original
caller bytes, rather than assuming signer or destination checks succeeded. -/
theorem syscall_original_signer
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {outerIx : ByteArray} {callerProgram program : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas signers outerIx callerProgram n)
    (i : Fin n) (nondup : b.nonDup i = true)
    {caller after : SvmState} {authority vault recipient : CpiAccountInfo}
    {ix infos count seeds groups : UInt64}
    (privileges : caller.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (pointer : authority.lamportsPtr = b.slotPtr i.val + ABI.accLamportsOffset)
    (key : memReadPubkey caller.mem authority.keyPtr = b.key i)
    (ordinary : ∀ off, off = keyAOff ∨ off = keyBOff ∨ off = keyCOff →
      ¬ ConcreteIsOffCurvePda (memReadPubkey caller.mem (vault.dataPtr + off)))
    (target : isProgInv program caller.mem (InboundRuntime.invocation caller ix infos count seeds groups))
    (length : (InboundRuntime.invocation caller ix infos count seeds groups).dataLen = 9)
    (opcode : caller.mem (InboundRuntime.invocation caller ix infos count seeds groups).dataPtr = 1)
    (resolved : resolveCpiInfos caller.mem (InboundRuntime.invocation caller ix infos count seeds groups) =
      some [authority, vault, recipient])
    (unique : ([authority, vault, recipient].map (cpiInfoKey caller.mem)).Nodup)
    (dataBound : vault.dataPtr.toNat + 144 ≤ 2 ^ 64)
    (run : sysInvokeSignedC ix infos count seeds groups (InboundRuntime.linked caller program) = .ok 0 after) :
    b.key i ∈ signers ∧
      (memReadPubkey caller.mem (vault.dataPtr + keyAOff) = b.key i ∨
        memReadPubkey caller.mem (vault.dataPtr + keyBOff) = b.key i ∨
        memReadPubkey caller.mem (vault.dataPtr + keyCOff) = b.key i) ∧
      memReadPubkey caller.mem (vault.dataPtr + ownerOff) = memReadPubkey caller.mem recipient.keyPtr := by
  obtain ⟨cs, post, marshaled, executed, _⟩ := InboundRuntime.syscall_success target length opcode run
  obtain ⟨member, destination⟩ := caller_bindings marshaled resolved unique dataBound executed
  rw [key] at member
  have ordinaryAuthority : ¬ ConcreteIsOffCurvePda (b.key i) := by
    rcases member with a | b | c
    · rw [← a]; exact ordinary keyAOff (Or.inl rfl)
    · rw [← b]; exact ordinary keyBOff (Or.inr (Or.inl rfl))
    · rw [← c]; exact ordinary keyCOff (Or.inr (Or.inr rfl))
  have signed := InboundAuthentication.syscall_transaction_signer b i nondup privileges pointer key
    ordinaryAuthority target length opcode resolved run
  exact ⟨signed, member, destination⟩

end VaultV1.Proofs.InboundAuthorization
