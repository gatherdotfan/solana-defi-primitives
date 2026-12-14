import VaultV1.Proofs.Create
import VaultV1.Proofs.WithdrawalTrace

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.VaultLifecycle

/-! Persistent lifecycle consequences on the supported top-level trace model.
Creation is rejected on a nonempty first account even when the remaining account
metas contain duplicates, unauthorized signers, or arbitrary instruction bytes. -/

/-- The first serialized slot cannot be a duplicate of an earlier slot. -/
theorem first_nondup (c : Chain) (head : TxAccMeta) (rest : List TxAccMeta)
    (signers : List Pubkey) :
    ((txAccSpecs c (head :: rest) signers)[0]'(by rw [txAccSpecs_length]; simp)).isDup = false := rfl

/-- Any attempted public call outside the three-account withdrawal shape and
with a nonempty first account fails. No exact count, successful parse, or CPI
premise is assumed; duplicate later metas and arbitrary bytes are included. -/
theorem nonwithdrawal_public_rejects
    {c : Chain} {program vault : Pubkey} {writable : Bool} {rest : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {post : SvmState}
    (bounds : AgaveTxBounds c (⟨vault, writable⟩ :: rest) signers ix)
    (count : (⟨vault, writable⟩ :: rest : List TxAccMeta).length ≠ 3)
    (nonempty : (c.acctOrEmpty vault).data.size ≠ 0) :
    entrypoint ACC_MEM_LO (serializeTx c (⟨vault, writable⟩ :: rest) signers ix program) ≠ .ok () post := by
  have layout := serializeTx_valid_input_of_bounds c (⟨vault, writable⟩ :: rest) signers ix program bounds
  have slot := serializeTx_slot_info c (⟨vault, writable⟩ :: rest) signers ix program bounds
    (j := 0) (by simp) (first_nondup ..)
  have length := slot.2.2.2.2.2.2.1
  have sizeBound := slot.2.1
  have wordNonzero : (serializeTx c (⟨vault, writable⟩ :: rest) signers ix program).readU64
      (accPtr ACC_MEM_LO (txAccSpecs c (⟨vault, writable⟩ :: rest) signers) 0 + ABI.accDataLenOffset) ≠ 0 := by
    rw [length]
    intro zero
    have natZero := congrArg UInt64.toNat zero
    simp only [UInt64.toNat_ofNat', UInt64.reduceToNat, List.getElem_cons_zero] at natZero
    have small : (c.acctOrEmpty vault).data.size < 2 ^ 64 := by
      dsimp only [List.getElem_cons_zero] at sizeBound
      omega
    rw [Nat.mod_eq_of_lt small] at natZero
    exact nonempty natZero
  intro success
  obtain ⟨_, create | withdrawal⟩ := (Dispatch.success_iff layout).mp success
  · exact Create.no_reinitialization layout wordNonzero create.2
  · have arity := (Withdrawal.successful layout
      (by change 448 < STACK_MEM_HI.toNat; decide)
      (by change STACK_MEM_HI.toNat < ACC_MEM_LO.toNat; decide)
      (by change STACK_MEM_HI.toNat % 8 = 0; decide) withdrawal.2).1
    rw [txAccSpecs_length] at arity
    exact count arity

/-- The eight-account creation ABI is a specialization of the unrestricted
non-withdrawal rejection theorem. -/
theorem nonempty_public_rejects
    {c : Chain} {program vault : Pubkey} {writable : Bool} {rest : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {post : SvmState}
    (bounds : AgaveTxBounds c (⟨vault, writable⟩ :: rest) signers ix)
    (count : rest.length = 7) (nonempty : (c.acctOrEmpty vault).data.size ≠ 0) :
    entrypoint ACC_MEM_LO (serializeTx c (⟨vault, writable⟩ :: rest) signers ix program) ≠ .ok () post :=
  nonwithdrawal_public_rejects bounds (by simp [count]) nonempty

/-- Arbitrary non-withdrawal calls targeting the initialized first account roll
back in the actual serializer/run/commit semantics. -/
theorem nonwithdrawal_public_rolls_back
    {c : Chain} {program vault : Pubkey} {writable : Bool} {rest : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray}
    (bounds : AgaveTxBounds c (⟨vault, writable⟩ :: rest) signers ix)
    (count : (⟨vault, writable⟩ :: rest : List TxAccMeta).length ≠ 3)
    (nonempty : (c.acctOrEmpty vault).data.size ≠ 0) :
    executeChainTxn c program entrypoint (⟨vault, writable⟩ :: rest) signers ix = c := by
  unfold executeChainTxn
  cases run : entrypoint ACC_MEM_LO (serializeTx c (⟨vault, writable⟩ :: rest) signers ix program) with
  | ok value post =>
    cases value
    exact False.elim (nonwithdrawal_public_rejects bounds count nonempty run)
  | err code post => simp only [run]

/-- Actual transaction rollback follows from the rejection, for every byte
sequence and signer list with a valid eight-account serialized input. -/
theorem nonempty_public_rolls_back
    {c : Chain} {program vault : Pubkey} {writable : Bool} {rest : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray}
    (bounds : AgaveTxBounds c (⟨vault, writable⟩ :: rest) signers ix)
    (count : rest.length = 7) (nonempty : (c.acctOrEmpty vault).data.size ≠ 0) :
    executeChainTxn c program entrypoint (⟨vault, writable⟩ :: rest) signers ix = c := by
  unfold executeChainTxn
  cases run : entrypoint ACC_MEM_LO (serializeTx c (⟨vault, writable⟩ :: rest) signers ix program) with
  | ok value post =>
    cases value
    exact False.elim (nonempty_public_rejects bounds count nonempty run)
  | err code post => simp only [run]

/-- Repeated withdrawals, deposits, external operations and slot ticks cannot
make a previously initialized Vault eligible for creation again. The supported
trace model preserves its original data, and the real creation attempt reverts. -/
theorem after_trace_no_reinitialization
    {program vault recipient : Pubkey} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners : Pubkey → Prop} {c₀ cN : Chain} {spent credits : Nat}
    (trace : WithdrawalTrace.Trace program vault recipient isOffCurve isProgPda allowedSigners
      c₀ cN spent credits)
    {initial : ChainAcct} (present : c₀.accts vault = some initial)
    (owner : initial.owner = program) (size : initial.data.size = 144)
    (positive : 0 < initial.lamports.toNat)
    {writable : Bool} {rest : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (bounds : AgaveTxBounds cN (⟨vault, writable⟩ :: rest) signers ix) (count : rest.length = 7) :
    executeChainTxn cN program entrypoint (⟨vault, writable⟩ :: rest) signers ix = cN := by
  obtain ⟨final, lookup, _, _, finalSize, _⟩ :=
    WithdrawalTrace.trace_preserves_and_accounts trace present owner size positive
  apply nonempty_public_rolls_back bounds count
  simp only [Chain.acctOrEmpty, lookup, finalSize]
  decide

end VaultV1.Proofs.VaultLifecycle
