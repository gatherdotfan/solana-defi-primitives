import VaultV1.Proofs.InboundCommit

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.AgaveAccountAdapter

/-! Reviewed successful-state projection of Agave a203300045b405f86c9c84308b2eae76af69ac3b,
program-runtime/cpi.rs update_callee_account and serialization.rs ABI-v1
final deserialization, under virtual_address_space_adjustments=true. Both direct
and copied data mappings are parameterized. Errors are erased to `none`.

This is a hand-formalized adapter, NOT an extraction or proof of the Rust binary.
Pointer translation, feature activation, authoritative account identity, global
resize-budget admission and direct-mapping memory protection are external
runtime boundaries. Foreign-account results below are uniform in the budget
predicate. Raw caller header length is deliberately absent from CPI observation;
final deserialization obtains it independently. -/

structure Observation where
  lamports : UInt64
  owner : Pubkey
  length : Nat
  data : ByteArray

/-- Read the actual decoded C AccountInfo values. The mutable serialized header
length is not used to invent a descriptor/header coherence assumption. -/
def descriptorObservation (mem : Ptr → UInt8) (info : CpiAccountInfo) : Observation :=
  ⟨memReadU64 mem info.lamportsPtr, memReadPubkey mem info.ownerPtr,
    info.dataLen.toNat, readByteArray { mem := mem } info.dataPtr info.dataLen.toNat⟩

/-- Final ABI-v1 deserialization reads the header at its original metadata-derived
slot address, rather than taking the AccountInfo descriptor length. -/
def headerObservation (s : SvmState) (slot : Ptr) : Observation :=
  let length := (s.readU64 (slot + ABI.accDataLenOffset)).toNat
  ⟨s.readU64 (slot + ABI.accLamportsOffset), readPubkey s (AccountView.ownerPtr slot),
    length, readByteArray s (AccountView.dataPtr slot) length⟩

def canChangeData (program : Pubkey) (writable : Bool) (a : ChainAcct) : Bool :=
  writable && a.owner == program

def setLamports (program : Pubkey) (writable : Bool) (a : ChainAcct) (value : UInt64) : Option ChainAcct :=
  if a.owner != program && value < a.lamports then none
  else if !writable then none else some { a with lamports := value }

def syncLamports (program : Pubkey) (writable : Bool) (a : ChainAcct) (value : UInt64) : Option ChainAcct :=
  if value == a.lamports then some a else setLamports program writable a value

def resizeData (bytes : ByteArray) (length : Nat) : ByteArray :=
  bytes.extract 0 length ++ ByteArray.mk (Array.replicate (length - bytes.size) 0)

/-- The budget predicate represents the authoritative global resize checker.
Ownership and writability checks are performed here, not passed as premises. -/
def setDataLength (budget : Nat → Nat → Bool) (program : Pubkey) (writable : Bool)
    (a : ChainAcct) (length : Nat) : Option ChainAcct :=
  if !budget a.data.size length then none
  else if !canChangeData program writable a then none
  else some { a with data := resizeData a.data length }

def setData (budget : Nat → Nat → Bool) (program : Pubkey) (writable : Bool)
    (a : ChainAcct) (data : ByteArray) : Option ChainAcct :=
  if !budget a.data.size data.size then none
  else if !canChangeData program writable a then none else some { a with data := data }

def setOwner (program : Pubkey) (writable : Bool) (a : ChainAcct) (owner : Pubkey) : Option ChainAcct :=
  if a.owner != program || !writable || !(a.data.data.all (· == 0)) then none
  else some { a with owner := owner }

def syncOwner (program : Pubkey) (writable : Bool) (a : ChainAcct) (owner : Pubkey) : Option ChainAcct :=
  if owner == a.owner then some a else setOwner program writable a owner

/-- Actual order in update_callee_account for the selected feature profile. -/
def synchronize (budget : Nat → Nat → Bool) (program : Pubkey) (writable directMapping : Bool)
    (a : ChainAcct) (observed : Observation) : Option ChainAcct := do
  let afterLamports ← syncLamports program writable a observed.lamports
  let afterLength ← if afterLamports.data.size == observed.length then some afterLamports
    else setDataLength budget program writable afterLamports observed.length
  let afterData ← if !directMapping && canChangeData program writable afterLength then
    setData budget program writable afterLength observed.data else some afterLength
  syncOwner program writable afterData observed.owner

/-- ABI-v1 deserialization has a distinct raw-header length and a realloc bound
against original serialization metadata. No equality to a preceding descriptor
is assumed. `maxLength` is the authoritative per-account maximum. -/
def deserialize (budget : Nat → Nat → Bool) (program : Pubkey) (writable directMapping : Bool)
    (originalLength maxLength : Nat) (a : ChainAcct) (observed : Observation) : Option ChainAcct := do
  let afterLamports ← syncLamports program writable a observed.lamports
  if observed.length - originalLength > ABI.maxPermittedDataIncrease.toNat || observed.length > maxLength then none
  else
    let afterData ← if !directMapping && canChangeData program writable afterLamports then
      setData budget program writable afterLamports observed.data
      else if afterLamports.data.size == observed.length then some afterLamports
      else setDataLength budget program writable afterLamports observed.length
    syncOwner program writable afterData observed.owner

private theorem canChangeData_foreign (program : Pubkey) (writable : Bool) (a : ChainAcct)
    (foreign : a.owner ≠ program) : canChangeData program writable a = false := by
  simp [canChangeData, foreign]

private theorem setDataLength_foreign (budget : Nat → Nat → Bool) (program : Pubkey)
    (writable : Bool) (a : ChainAcct) (length : Nat) (foreign : a.owner ≠ program) :
    setDataLength budget program writable a length = none := by
  simp [setDataLength, canChangeData_foreign _ _ _ foreign]

private theorem syncOwner_foreign (program : Pubkey) (writable : Bool) (a : ChainAcct)
    (owner : Pubkey) (foreign : a.owner ≠ program) :
    syncOwner program writable a owner = if owner == a.owner then some a else none := by
  simp [syncOwner, setOwner, foreign]

/-- Foreign caller lamport synchronization can only preserve or credit an
account. The result is derived from real comparison guards. -/
theorem syncLamports_foreign {program : Pubkey} {writable : Bool} {a next : ChainAcct} {value : UInt64}
    (foreign : a.owner ≠ program) (accepted : syncLamports program writable a value = some next) :
    next = { a with lamports := value } ∧ a.lamports.toNat ≤ value.toNat := by
  unfold syncLamports at accepted
  split at accepted
  · rename_i same
    have equal : value = a.lamports := by simpa using same
    cases accepted
    exact ⟨by rw [equal], by rw [equal]; exact Nat.le_refl _⟩
  · unfold setLamports at accepted
    split at accepted
    · cases accepted
    · rename_i notLess
      split at accepted
      · cases accepted
      · cases accepted
        have noDebit : ¬ value < a.lamports := by
          intro smaller
          apply notLess
          simp [foreign, smaller]
        exact ⟨rfl, by simpa only [UInt64.lt_iff_toNat_lt, Nat.not_lt] using noDebit⟩

end VaultV1.Proofs.AgaveAccountAdapter
