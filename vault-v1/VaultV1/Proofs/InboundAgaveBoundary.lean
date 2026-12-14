import VaultV1.Proofs.InboundAuthoritativeTrace
import VaultV1.Proofs.InboundAgaveCommit

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.InboundAgaveBoundary
open AgaveAccountAdapter

/-! Compose descriptor synchronization, actual repeated callee executions and
separate final header deserialization. The runtime adapter is the reviewed
successful-state model, not an extracted Agave binary. Original protected data
and canonical pointer identity remain explicit runtime input provenance. -/

/-- Successful pre-CPI synchronization constructs the authoritative content/size
binding consumed by the real callee proof, without raw-header coherence. -/
theorem synchronized_input
    {budget : Nat → Nat → Bool} {callerProgram : Pubkey} {writable directMapping : Bool}
    {old paid : ChainAcct} {s : SvmState} {vault : CpiAccountInfo}
    (foreign : old.owner ≠ callerProgram)
    (data : ∀ off : Nat, off < old.data.size →
      s.mem (vault.dataPtr + UInt64.ofNat off) = byteArrayRead old.data off)
    (accepted : synchronize budget callerProgram writable directMapping old
      (descriptorObservation s.mem vault) = some paid) :
    InboundAuthoritative.Input paid s vault ∧ s.readU64 vault.lamportsPtr = paid.lamports ∧
      old.lamports.toNat ≤ paid.lamports.toNat ∧ paid.owner = old.owner ∧ paid.data = old.data := by
  obtain ⟨record, credit, length, owner⟩ := AgaveForeignAccount.synchronize_foreign foreign accepted
  rw [record]
  refine ⟨⟨owner, length, data⟩, ?_, credit, rfl, rfl⟩
  exact (memReadU64_eq_readU64 s vault.lamportsPtr).symm

/-- A complete checked adapter path around a restricted actual same-VM trace.
The final authoritative record is read from executed callees by the lifted
trace. Final raw-header coherence is a conclusion of deserialization acceptance.
Pre-CPI credits and callee withdrawals have exact separate accounting. -/
theorem synchronize_calls_finalize
    {program callerProgram : Pubkey} {vault recipient : CpiAccountInfo}
    {environment s t : SvmState} {fallback : VerifyCpiFullHandler} {amount : Nat}
    {budget : Nat → Nat → Bool} {writable directMapping : Bool}
    {old paid final : ChainAcct} {slot : Ptr} {originalLength maxLength : Nat}
    (geometry : InboundVmTrace.Geometry vault recipient)
    (installed : InboundSite.Installed program environment fallback s)
    (foreign : old.owner ≠ callerProgram)
    (pointer : vault.lamportsPtr = slot + ABI.accLamportsOffset)
    (data : ∀ off : Nat, off < old.data.size →
      s.mem (vault.dataPtr + UInt64.ofNat off) = byteArrayRead old.data off)
    (synchronized : synchronize budget callerProgram writable directMapping old
      (descriptorObservation s.mem vault) = some paid)
    (trace : InboundVmTrace.Trace program vault recipient s t amount)
    (deserialized : deserialize budget callerProgram writable directMapping originalLength maxLength
      { paid with lamports := t.readU64 vault.lamportsPtr }
      (headerObservation t slot) = some final) :
    InboundAuthoritativeTrace.Trace program environment vault recipient s paid t
      { paid with lamports := t.readU64 vault.lamportsPtr } amount ∧
      final = { paid with lamports := t.readU64 vault.lamportsPtr } ∧
      final.owner = old.owner ∧ final.data = old.data ∧
      final.lamports.toNat + amount = paid.lamports.toNat ∧
      old.lamports.toNat ≤ paid.lamports.toNat ∧
      (t.readU64 (slot + ABI.accDataLenOffset)).toNat = old.data.size := by
  obtain ⟨input, balance, credit, paidOwner, paidData⟩ := synchronized_input foreign data synchronized
  have actual := InboundAuthoritativeTrace.lift geometry installed input balance trace
  have currentForeign : ({ paid with lamports := t.readU64 vault.lamportsPtr } : ChainAcct).owner ≠ callerProgram := by
    change paid.owner ≠ callerProgram
    rw [paidOwner]
    exact foreign
  obtain ⟨finalRecord, _, headerLength, _⟩ := AgaveForeignAccount.deserialize_foreign currentForeign deserialized
  have finalEq : final = { paid with lamports := t.readU64 vault.lamportsPtr } := by
    simpa only [headerObservation, pointer] using finalRecord
  have effect := (InboundContentTrace.effects geometry installed trace).2
  have debit := effect.debit
  rw [balance] at debit
  refine ⟨actual, finalEq, ?_, ?_, ?_, credit, ?_⟩
  · rw [finalEq]; exact paidOwner
  · rw [finalEq]; exact paidData
  · rw [finalEq]; exact debit
  · simpa only [headerObservation, paidData] using headerLength

end VaultV1.Proofs.InboundAgaveBoundary
