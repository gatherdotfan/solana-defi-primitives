import VaultV1.Proofs.CreationGenesisWitness
import VaultV1.Proofs.WithdrawalWitnessSetup

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.CreationTraceWitness
open CreationWitness

def withdrawalInstruction : ByteArray := TxBuilderAuto.mkIxU8U64 1 1000000000

theorem withdrawal_setup : WithdrawalTrace.Setup created program keyA vault custody [keyA]
    withdrawalInstruction := by
  exact withdrawal_setup_for created [keyA] 1000000000
    (by rw [created_other_account keyA (by decide)]; decide)
    created_fields.length
    (by rw [created_other_account custody (by decide)]; decide)

/-- Concrete creation followed by an authorized partial withdrawal through the
real handler and public dispatch, with no supplied validation/success premise. -/
theorem partial_withdrawal_succeeds :
    ∃ post, withdraw ACC_MEM_LO
      (serializeTx created (WithdrawalTrace.withdrawalMetas keyA vault custody) [keyA]
        withdrawalInstruction program) = .ok () post ∧
      entrypoint ACC_MEM_LO
      (serializeTx created (WithdrawalTrace.withdrawalMetas keyA vault custody) [keyA]
        withdrawalInstruction program) = .ok () post := by
  apply CreatedWithdrawal.public_succeeds 1000000000 created_fields withdrawal_setup
  · simp
  · exact Or.inl rfl
  · rw [created_rent]
    unfold SupportedRent
    decide
  · decide
  · rw [created_rent]
    decide
  · rw [created_other_account custody (by decide)]
    decide

/-- A nonempty withdrawal trace is reachable from the actual creation result.
All original authorization signers are ordinary on-curve test keys. -/
theorem creation_then_partial_trace :
    ∃ post, WithdrawalTrace.Trace program vault custody ConcreteIsOffCurvePda
      (fun _ => False) (fun key => key ∈ signers) created
      (commitTx created (WithdrawalTrace.withdrawalMetas keyA vault custody) [keyA] post)
      (WithdrawalTrace.requestedAmount created program keyA vault custody [keyA] withdrawalInstruction) 0 := by
  obtain ⟨post, withdrawal, _⟩ := partial_withdrawal_succeeds
  apply WithdrawalTrace.single_withdrawal_trace withdrawal_setup
  · intro key member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    subst key
    have original : keyA ∈ signers := by decide
    exact ⟨original, signers_are_regular.2 keyA original⟩
  · exact ⟨post, withdrawal⟩

end VaultV1.Proofs.CreationTraceWitness
