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

end VaultV1.Proofs.MachineAuthenticHost
