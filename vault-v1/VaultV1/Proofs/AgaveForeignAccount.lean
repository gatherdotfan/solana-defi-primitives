import VaultV1.Proofs.AgaveAccountAdapter

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.AgaveForeignAccount
open AgaveAccountAdapter

/-- Successful pre-CPI synchronization derives the descriptor's authoritative
length and owner. No serialized raw-header equality is among the premises. -/
theorem synchronize_foreign
    {budget : Nat → Nat → Bool} {program : Pubkey} {writable directMapping : Bool}
    {a next : ChainAcct} {observed : Observation}
    (foreign : a.owner ≠ program)
    (accepted : synchronize budget program writable directMapping a observed = some next) :
    next = { a with lamports := observed.lamports } ∧
      a.lamports.toNat ≤ observed.lamports.toNat ∧
      observed.length = a.data.size ∧ observed.owner = a.owner := by
  cases lamp : syncLamports program writable a observed.lamports with
  | none => simp [synchronize, lamp] at accepted
  | some paid =>
    obtain ⟨paidEq, credit⟩ := syncLamports_foreign foreign lamp
    have length : observed.length = a.data.size := by
      by_cases equal : observed.length = a.data.size
      · exact equal
      · have reverse : a.data.size ≠ observed.length := Ne.symm equal
        simp [synchronize, lamp, paidEq, reverse, setDataLength, canChangeData, foreign] at accepted
    have owner : observed.owner = a.owner := by
      by_cases equal : observed.owner = a.owner
      · exact equal
      · simp [synchronize, lamp, paidEq, length, canChangeData, foreign, syncOwner, setOwner, equal] at accepted
    have result : next = { a with lamports := observed.lamports } := by
      simpa [synchronize, lamp, paidEq, length, canChangeData, foreign, syncOwner, owner] using accepted.symm
    exact ⟨result, credit, length, owner⟩

/-- Final successful deserialization independently validates the original-slot
header length against authoritative state. This is derived from the runtime
setter sequence rather than presumed coherent at all earlier VM points. -/
theorem deserialize_foreign
    {budget : Nat → Nat → Bool} {program : Pubkey} {writable directMapping : Bool}
    {originalLength maxLength : Nat} {a next : ChainAcct} {observed : Observation}
    (foreign : a.owner ≠ program)
    (accepted : deserialize budget program writable directMapping originalLength maxLength a observed = some next) :
    next = { a with lamports := observed.lamports } ∧
      a.lamports.toNat ≤ observed.lamports.toNat ∧
      observed.length = a.data.size ∧ observed.owner = a.owner := by
  cases lamp : syncLamports program writable a observed.lamports with
  | none => simp [deserialize, lamp] at accepted
  | some paid =>
    obtain ⟨paidEq, credit⟩ := syncLamports_foreign foreign lamp
    have bounds : ¬(observed.length - originalLength > ABI.maxPermittedDataIncrease.toNat ∨
        observed.length > maxLength) := by
      intro invalid
      simp [deserialize, lamp, invalid] at accepted
    have length : observed.length = a.data.size := by
      by_cases equal : observed.length = a.data.size
      · exact equal
      · have reverse : a.data.size ≠ observed.length := Ne.symm equal
        simp [deserialize, lamp, paidEq, bounds, reverse, setDataLength, canChangeData, foreign] at accepted
    have owner : observed.owner = a.owner := by
      by_cases equal : observed.owner = a.owner
      · exact equal
      · simp [deserialize, lamp, paidEq, length, canChangeData, foreign,
          syncOwner, setOwner, equal] at accepted
    have result : next = { a with lamports := observed.lamports } := by
      have result := accepted.symm
      simp [deserialize, lamp, paidEq, length, canChangeData, foreign, syncOwner, owner] at result
      exact result.2
    exact ⟨result, credit, length, owner⟩

/-- Decode actual descriptor observations: successful foreign-account admission
forces their size to equal authoritative size, irrespective of raw header bytes. -/
theorem descriptor_length
    {budget : Nat → Nat → Bool} {program : Pubkey} {writable directMapping : Bool}
    {a next : ChainAcct} {mem : Ptr → UInt8} {info : CpiAccountInfo}
    (foreign : a.owner ≠ program)
    (accepted : synchronize budget program writable directMapping a
      (descriptorObservation mem info) = some next) : info.dataLen.toNat = a.data.size :=
  (synchronize_foreign foreign accepted).2.2.1

/-- The final raw header is constrained only when the actual deserialization
adapter accepts it; no previous descriptor/header equality is needed. -/
theorem final_header_length
    {budget : Nat → Nat → Bool} {program : Pubkey} {writable directMapping : Bool}
    {originalLength maxLength : Nat} {a next : ChainAcct} {s : SvmState} {slot : Ptr}
    (foreign : a.owner ≠ program)
    (accepted : deserialize budget program writable directMapping originalLength maxLength a
      (headerObservation s slot) = some next) :
    (s.readU64 (slot + ABI.accDataLenOffset)).toNat = a.data.size :=
  (deserialize_foreign foreign accepted).2.2.1

/-- The modeled synchronization boundary is inhabited for every unchanged
foreign account, including read-only accounts and either mapping mode. -/
theorem synchronize_identity (budget : Nat → Nat → Bool) (program : Pubkey)
    (writable directMapping : Bool) (a : ChainAcct) (foreign : a.owner ≠ program) :
    synchronize budget program writable directMapping a
      ⟨a.lamports, a.owner, a.data.size, a.data⟩ = some a := by
  simp [synchronize, syncLamports, canChangeData, foreign, syncOwner]

/-- The final boundary is likewise inhabited when the original metadata bounds
admit the existing authoritative account. -/
theorem deserialize_identity (budget : Nat → Nat → Bool) (program : Pubkey)
    (writable directMapping : Bool) (originalLength maxLength : Nat) (a : ChainAcct)
    (foreign : a.owner ≠ program)
    (growth : a.data.size - originalLength ≤ ABI.maxPermittedDataIncrease.toNat)
    (maximum : a.data.size ≤ maxLength) :
    deserialize budget program writable directMapping originalLength maxLength a
      ⟨a.lamports, a.owner, a.data.size, a.data⟩ = some a := by
  simp [deserialize, syncLamports, canChangeData, foreign, syncOwner,
    Nat.not_lt.mpr growth, Nat.not_lt.mpr maximum]

/-- A foreign-account descriptor cannot change authoritative data length. -/
theorem descriptor_mismatch_rejected
    {budget : Nat → Nat → Bool} {program : Pubkey} {writable directMapping : Bool}
    {a : ChainAcct} {mem : Ptr → UInt8} {info : CpiAccountInfo}
    (foreign : a.owner ≠ program) (mismatch : info.dataLen.toNat ≠ a.data.size) :
    synchronize budget program writable directMapping a (descriptorObservation mem info) = none := by
  cases result : synchronize budget program writable directMapping a (descriptorObservation mem info) with
  | none => rfl
  | some next => exact False.elim (mismatch (descriptor_length foreign result))

/-- Dirty intermediate raw headers are not presumed coherent; a final foreign
header with the wrong length is rejected independently. -/
theorem final_header_mismatch_rejected
    {budget : Nat → Nat → Bool} {program : Pubkey} {writable directMapping : Bool}
    {originalLength maxLength : Nat} {a : ChainAcct} {s : SvmState} {slot : Ptr}
    (foreign : a.owner ≠ program)
    (mismatch : (s.readU64 (slot + ABI.accDataLenOffset)).toNat ≠ a.data.size) :
    deserialize budget program writable directMapping originalLength maxLength a (headerObservation s slot) = none := by
  cases result : deserialize budget program writable directMapping originalLength maxLength a (headerObservation s slot) with
  | none => rfl
  | some next => exact False.elim (mismatch (final_header_length foreign result))

end VaultV1.Proofs.AgaveForeignAccount
