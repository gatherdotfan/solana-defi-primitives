import VaultV1.Proofs.InboundWriteback

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.InboundKeys

/-- Actual CPI data serialization transports a complete stored public key. -/
theorem stored_key {program : Pubkey} {mem : Ptr → UInt8} {inv : CpiInvocation}
    {cs : SvmState} {authority vault recipient : CpiAccountInfo}
    (marshaled : marshalCpiCalleeState program mem inv = some cs)
    (resolved : resolveCpiInfos mem inv = some [authority, vault, recipient])
    (unique : ([authority, vault, recipient].map (cpiInfoKey mem)).Nodup)
    (off : Nat) (fits : off + 32 ≤ vault.dataLen.toNat)
    (bound : vault.dataPtr.toNat + off + 32 ≤ 2 ^ 64) :
    readPubkey cs (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1) + UInt64.ofNat off) =
      memReadPubkey mem (vault.dataPtr + UInt64.ofNat off) := by
  have count : 1 < (cpiCalleeAccSpecs mem inv).length := by
    rw [InboundWriteback.specs_three resolved unique]
    change 1 < 3
    decide
  have nondup : ((cpiCalleeAccSpecs mem inv)[1]'count).isDup = false := by
    simp only [InboundWriteback.specs_three resolved unique, List.getElem_cons_succ,
      List.getElem_cons_zero, cpiCalleeAccSpec]
  have word (delta : Nat) (small : delta ≤ 24) :
      cs.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1) +
        UInt64.ofNat off + UInt64.ofNat delta) =
      memReadU64 mem (vault.dataPtr + UInt64.ofNat off + UInt64.ofNat delta) := by
    have read := marshalCpiCalleeState_data_u64 marshaled resolved (k := 1) (by change 1 < 3; decide)
      nondup (off := off + delta) (by change off + delta + 8 ≤ vault.dataLen.toNat; omega)
      (by change vault.dataPtr.toNat + (off + delta) + 8 ≤ 2 ^ 64; omega)
    simpa only [UInt64.ofNat_add, UInt64.add_assoc, List.getElem_cons_succ, List.getElem_cons_zero] using read
  have w0 := word 0 (by decide)
  have w8 := word 8 (by decide)
  have w16 := word 16 (by decide)
  have w24 := word 24 (by decide)
  simp only [UInt64.reduceOfNat, UInt64.add_zero] at w0 w8 w16 w24
  unfold readPubkey memReadPubkey
  rw [w0, w8, w16, w24]

/-- Successful real withdrawal confirms the caller descriptor names exactly
144 Vault state bytes, because its actual serialized length is validated. -/
theorem vault_length {program : Pubkey} {mem : Ptr → UInt8} {inv : CpiInvocation}
    {caller cs post : SvmState} {authority vault recipient : CpiAccountInfo}
    (marshaled : marshalCpiCalleeState program mem inv = some cs)
    (resolved : resolveCpiInfos mem inv = some [authority, vault, recipient])
    (unique : ([authority, vault, recipient].map (cpiInfoKey mem)).Nodup)
    (run : withdraw ACC_MEM_LO (mkCalleeState caller cs) = .ok () post) :
    vault.dataLen = stateSize := by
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
  obtain ⟨_, _, _, _, _, _, _, _, length, _⟩ := conditions
  have fields := InboundWriteback.slot_fields marshaled resolved unique ⟨1, by decide⟩
  simp only [ValidAccSlot, cpiCalleeAccSpec, Bool.false_eq_true, ite_false,
    List.getElem_cons_succ, List.getElem_cons_zero] at fields
  exact fields.2.2.2.2.2.2.2.1.symm.trans length

end VaultV1.Proofs.InboundKeys
