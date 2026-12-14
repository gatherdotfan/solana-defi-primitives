import VaultV1.Proofs.SourceLinkedCpiInput
import VaultV1.Proofs.MachineCpiHost
import VaultV1.Proofs.MachineSdkInput

open LeanSVM LeanSVM.Verify
open LeanSVM.Verify.LinkedCpiAuto
namespace VaultV1.Proofs.MachineAuthenticHost

/-- The default linked-CPI input is the same SDK state as the ordinary
transaction input, after setting the authentic machine stack pointer. -/
theorem default_input (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (programId : Pubkey) :
    SourceLinkedCpiInput.adjusted c metas signers ix programId defaultCpiHandler [] =
      MachineSdkInput.stackAdjusted c metas signers ix programId := by
  simp only [SourceLinkedCpiInput.adjusted, MachineSdkInput.stackAdjusted,
    serializeTxWithLinkedCpi_default]

/-- The actual top-level SDK serialization supplies the native System CPI
handler and the empty linked-program and return-data configuration. -/
theorem default_native_host (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (programId : Pubkey) :
    MachineCpiHost.NativeHost
      (SourceLinkedCpiInput.adjusted c metas signers ix programId defaultCpiHandler []) := by
  rw [default_input]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- A linked-callee input cannot satisfy the native-only System CPI premise:
its program list is retained by the serializer and the stack adjustment. -/
theorem linked_input_not_native (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (programId : Pubkey)
    (handler : VerifyCpiHandler) (callee : List UInt8)
    (rest : List (List UInt8)) :
    ¬ MachineCpiHost.NativeHost
      (SourceLinkedCpiInput.adjusted c metas signers ix programId handler
        (callee :: rest)) := by
  intro host
  have empty := host.linked
  simp only [SourceLinkedCpiInput.adjusted, serializeTxWithLinkedCpi] at empty
  cases empty

/-- A nonnative handler likewise fails the premise, even with no linked
programs. This prevents using the native frame theorem for arbitrary handlers. -/
theorem custom_handler_not_native (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (programId : Pubkey)
    (handler : VerifyCpiHandler) (linked : List (List UInt8))
    (custom : handler ≠ defaultCpiHandler) :
    ¬ MachineCpiHost.NativeHost
      (SourceLinkedCpiInput.adjusted c metas signers ix programId handler linked) := by
  intro host
  have native := host.native
  simp only [SourceLinkedCpiInput.adjusted, serializeTxWithLinkedCpi] at native
  exact custom native

/-- Exact eligibility condition for the native CPI theorem at transaction
serialization. A separate execution invariant is still needed at live sites. -/
theorem native_iff_default (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (programId : Pubkey)
    (handler : VerifyCpiHandler) (linked : List (List UInt8)) :
    MachineCpiHost.NativeHost
      (SourceLinkedCpiInput.adjusted c metas signers ix programId handler linked) ↔
      handler = defaultCpiHandler ∧ linked = [] := by
  constructor
  · intro host
    have native := host.native
    have empty := host.linked
    simp only [SourceLinkedCpiInput.adjusted, serializeTxWithLinkedCpi] at native empty
    exact ⟨native, empty⟩
  · rintro ⟨rfl, rfl⟩
    exact default_native_host c metas signers ix programId

end VaultV1.Proofs.MachineAuthenticHost
