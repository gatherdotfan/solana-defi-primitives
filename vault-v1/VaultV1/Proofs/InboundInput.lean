import VaultV1.Proofs.InboundCommit

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.InboundInput

/-- Construct the persistent input binding from real transaction serialization
and an untouched original account, for the descriptor emitted by the SDK's
actual CPI account-info writer. No desired callee output is assumed. -/
theorem from_expected_info
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {callerProgram : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas signers ix callerProgram n) (i : Fin n)
    (nondup : b.nonDup i = true) (caller : SvmState) (infoPtr : Ptr)
    (header : AccMemUnchanged b.sPre caller (b.slotPtr i.val) 88)
    (data : ∀ off : Nat, off < (b.acct i).data.size →
      caller.mem (b.dataPtr i.val + UInt64.ofNat off) = b.sPre.mem (b.dataPtr i.val + UInt64.ofNat off)) :
    InboundCommit.SlotInput b i caller (expectedCpiInfo caller infoPtr (b.slotPtr i.val)) := by
  have original := b.slot_info nondup
  have current := b.slot_hdr_info_of_unchanged nondup header
  have span : SpanValid (b.slotPtr i.val) 88 :=
    ⟨by
      have lower : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      exact Nat.le_trans lower original.1,
      by change (b.slotPtr i.val).toNat + 88 < 2 ^ 64; omega⟩
  refine ⟨nondup, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · change (caller.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat = _
    rw [current.2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
    have bound := original.2.1
    omega
  · change caller.readU64 (b.slotPtr i.val + ABI.accLamportsOffset + 8) =
      caller.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)
    rw [UInt64.add_assoc]
    rfl
  · exact current.2.1
  · change caller.readU64 (b.slotPtr i.val + ABI.accLamportsOffset) = _
    exact (header.readU64 span (off := ABI.accLamportsOffset) (by decide)).symm.trans
      original.2.2.2.2.2.1
  · intro off inside
    exact (data off inside).trans (original.2.2.2.2.2.2.2.2.2 off inside)

end VaultV1.Proofs.InboundInput
