import VaultV1.Proofs.CreationWitness
import VaultV1.Proofs.WithdrawalTrace

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.CreationTraceWitness
open CreationWitness

/-- Fixed three-account witness geometry for arbitrary signer sets and amounts;
only actual account-size bounds are needed, not handler outcomes. -/
theorem withdrawal_setup_for (c : Chain) (sg : List Pubkey) (amount : UInt64)
    (authoritySize : (c.acctOrEmpty keyA).data.size ≤ MAX_PERMITTED_DATA_LENGTH)
    (vaultSize : (c.acctOrEmpty vault).data.size = 144)
    (recipientSize : (c.acctOrEmpty custody).data.size ≤ MAX_PERMITTED_DATA_LENGTH) :
    WithdrawalTrace.Setup c program keyA vault custody sg (TxBuilderAuto.mkIxU8U64 1 amount) := by
  refine ⟨TxBuilderAuto.agaveTxBounds_of_slot_sizes (by decide) (by simp; decide) ?_, by decide⟩
  intro m member
  simp only [WithdrawalTrace.withdrawalMetas, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact authoritySize
  · rw [vaultSize]; decide
  · exact recipientSize


end VaultV1.Proofs.CreationTraceWitness
