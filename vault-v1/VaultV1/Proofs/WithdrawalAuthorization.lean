import VaultV1.Proofs.WithdrawalTrace
import LeanSVM.Verify.TypedStruct

open LeanSVM LeanSVM.Verify
open VaultV1.Proofs.WithdrawalTrace

namespace VaultV1.Proofs.WithdrawalAuthorization

/-! Authorization over authenticated transaction serialization and persistent
account bytes. Membership in `signers` is derived from the actual handler, not
assumed in its execution premise. The runtime verifies these transaction signers;
this module does not implement or prove the external Ed25519 verifier. -/

def OriginalKey (data : ByteArray) (key : Pubkey) : Prop :=
  byteArrayReadPubkey data 8 = key ∨
  byteArrayReadPubkey data 40 = key ∨
  byteArrayReadPubkey data 72 = key

/-- Every successful serialized withdrawal uses a transaction signer equal to
one of the three stored keys and pays the stored destination. -/
theorem successful
    {c : Chain} {program authority vault recipient : Pubkey}
    {signers : List Pubkey} {ix : ByteArray} {post : SvmState}
    (setup : Setup c program authority vault recipient signers ix)
    (run : withdraw ACC_MEM_LO (serializeTx c (withdrawalMetas authority vault recipient)
      signers ix program) = .ok () post) :
    authority ∈ signers ∧ OriginalKey (c.acctOrEmpty vault).data authority ∧
      byteArrayReadPubkey (c.acctOrEmpty vault).data 104 = recipient := by
  let b := setup.slots
  obtain ⟨_, _, _, policy, _⟩ := Withdrawal.successful b.validInput
    (by change 448 < STACK_MEM_HI.toNat; decide)
    (by change STACK_MEM_HI.toNat < ACC_MEM_LO.toNat; decide)
    (by change STACK_MEM_HI.toNat % 8 = 0; decide) run
  obtain ⟨_, _, _, signer, _, _, _, _, size, _, _, destination, keys⟩ := policy
  have ai := b.slot_info (i := ⟨0, by decide⟩) (by rfl)
  have vi := b.slot_info (i := ⟨1, by decide⟩) (by rfl)
  have ri := b.slot_info (i := ⟨2, by decide⟩) (by rfl)
  have signed : authority ∈ signers := ai.2.2.2.2.2.2.2.1.mp signer
  have keyAuthority : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) = authority :=
    ai.2.2.2.1
  have keyRecipient : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 2)) = recipient :=
    ri.2.2.2.1
  have sizeExact : (b.acct ⟨1, by decide⟩).data.size = 144 := by
    have serializedSize := vi.2.2.2.2.2.2.1
    have bound := vi.2.1
    have h : UInt64.ofNat (b.acct ⟨1, by decide⟩).data.size = 144 :=
      serializedSize.symm.trans size
    have hn := congrArg UInt64.toNat h
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hn
    exact hn
  have field (off : UInt64) (fits : off.toNat + 32 ≤ 144) :
      byteArrayReadPubkey (c.acctOrEmpty vault).data off.toNat =
        readPubkey b.sPre (b.dataPtr 1 + off) := by
    exact pre_pubkey_eq b (i := ⟨1, by decide⟩) (by rfl) (by rw [sizeExact]; exact fits)
  have f8 := field 8 (by decide)
  have f40 := field 40 (by decide)
  have f72 := field 72 (by decide)
  have f104 := field 104 (by decide)
  simp only [UInt64.reduceToNat] at f8 f40 f72 f104
  refine ⟨signed, ?_, ?_⟩
  · unfold OriginalKey
    rw [f8, f40, f72]
    change (readPubkey b.sPre (b.dataPtr 1 + 8) = readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) ∨
      readPubkey b.sPre (b.dataPtr 1 + 40) = readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) ∨
      readPubkey b.sPre (b.dataPtr 1 + 72) = readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0))) at keys
    simpa only [keyAuthority] using keys
  · rw [f104]
    exact destination.trans keyRecipient

/-- A request with no original key in the authenticated signer set cannot
successfully execute the withdrawal handler, including a zero-amount request. -/
theorem no_original_signer_rejects
    {c : Chain} {program authority vault recipient : Pubkey}
    {signers : List Pubkey} {ix : ByteArray} {post : SvmState}
    (setup : Setup c program authority vault recipient signers ix)
    (absent : ∀ key ∈ signers, ¬ OriginalKey (c.acctOrEmpty vault).data key) :
    withdraw ACC_MEM_LO (serializeTx c (withdrawalMetas authority vault recipient)
      signers ix program) ≠ .ok () post := by
  intro run
  obtain ⟨signed, original, _⟩ := successful setup run
  exact absent authority signed original



private theorem bind_ok_run {α β : Type} (m : SolanaM α) (f : α → SolanaM β)
    (s u : SvmState) (a : α) (run : m s = .ok a u) : (m >>= f) s = f a u := by
  simp only [Bind.bind, SolanaM.bind, run]

private theorem bind_err_run {α β : Type} (m : SolanaM α) (f : α → SolanaM β)
    (s u : SvmState) (code : UInt64) (run : m s = .err code u) :
    (m >>= f) s = .err code u := by
  simp only [Bind.bind, SolanaM.bind, run]

private theorem createAt_three_rejected (s : SvmState) (buffer input : Ptr)
    (count : s.readU64 input = 3) :
    createVaultAt buffer input s = .err Err.notEnoughAccountKeys s := by
  have read : Input.numAccounts input s = .ok 3 s := by
    change SvmStep.ok (s.readU64 input) s = _
    rw [count]
  unfold createVaultAt
  rw [bind_ok_run _ _ _ _ _ read]
  apply bind_err_run
  rfl

private theorem create_three_rejected (s : SvmState) (input : Ptr)
    (count : s.readU64 input = 3) :
    createVault input s = .err Err.notEnoughAccountKeys (Withdrawal.workspaceState s) := by
  change createVaultAt (Withdrawal.workspacePointer s) input (Withdrawal.workspaceState s) = _
  exact createAt_three_rejected _ _ _ count

/-- The creation opcode cannot bypass withdrawal authorization when this
three-account withdrawal ABI is supplied, regardless of instruction bytes. -/
theorem creation_rejected
    {c : Chain} {program authority vault recipient : Pubkey}
    {signers : List Pubkey} {ix : ByteArray}
    (setup : Setup c program authority vault recipient signers ix) :
    createVault ACC_MEM_LO setup.slots.sPre =
      .err Err.notEnoughAccountKeys (Withdrawal.workspaceState setup.slots.sPre) := by
  have count : setup.slots.sPre.readU64 ACC_MEM_LO = 3 := by
    have h := setup.slots.validInput.numAccsEq
    simpa [TxSlotBundle.specs, txAccSpecs_length, withdrawalMetas] using h
  exact create_three_rejected _ _ count

/-- Every public-entrypoint success with withdrawal account metas is a
withdrawal success and therefore proves the signer/original-key linkage. This
also covers malformed or deliberately changed opcode bytes. -/
theorem public_successful
    {c : Chain} {program authority vault recipient : Pubkey}
    {signers : List Pubkey} {ix : ByteArray} {post : SvmState}
    (setup : Setup c program authority vault recipient signers ix)
    (run : entrypoint ACC_MEM_LO (serializeTx c (withdrawalMetas authority vault recipient)
      signers ix program) = .ok () post) :
    authority ∈ signers ∧ OriginalKey (c.acctOrEmpty vault).data authority ∧
      byteArrayReadPubkey (c.acctOrEmpty vault).data 104 = recipient := by
  obtain ⟨_, create | withdraw⟩ := (Dispatch.success_iff setup.slots.validInput).mp run
  · have rejected := creation_rejected setup
    rw [rejected] at create
    cases create.2
  · exact successful setup withdraw.2

theorem no_original_signer_public_rejects
    {c : Chain} {program authority vault recipient : Pubkey}
    {signers : List Pubkey} {ix : ByteArray} {post : SvmState}
    (setup : Setup c program authority vault recipient signers ix)
    (absent : ∀ key ∈ signers, ¬ OriginalKey (c.acctOrEmpty vault).data key) :
    entrypoint ACC_MEM_LO (serializeTx c (withdrawalMetas authority vault recipient)
      signers ix program) ≠ .ok () post := by
  intro run
  obtain ⟨signed, original, _⟩ := public_successful setup run
  exact absent authority signed original

/-- Rejection is linked to the SDK transaction's actual rollback behavior,
not merely to the absence of an `.ok` result. -/
theorem no_original_signer_public_rolls_back
    {c : Chain} {program authority vault recipient : Pubkey}
    {signers : List Pubkey} {ix : ByteArray}
    (setup : Setup c program authority vault recipient signers ix)
    (absent : ∀ key ∈ signers, ¬ OriginalKey (c.acctOrEmpty vault).data key) :
    executeChainTxn c program entrypoint (withdrawalMetas authority vault recipient) signers ix = c := by
  unfold executeChainTxn
  cases run : entrypoint ACC_MEM_LO (serializeTx c (withdrawalMetas authority vault recipient)
      signers ix program) with
  | ok value post =>
    cases value
    exact False.elim (no_original_signer_public_rejects setup absent run)
  | err code post => simp only [run]



/-- The signer flag is now linked to the runtime's allowed regular signers.
The external signature-verification rule applies to the whole signer set; the
identity of the authorizing original key is derived from actual execution. -/
theorem authenticated_original_signer
    {c : Chain} {program authority vault recipient : Pubkey}
    {signers : List Pubkey} {ix : ByteArray} {post : SvmState}
    {allowed : Pubkey → Prop} {isOffCurve : IsOffCurvePda}
    (setup : Setup c program authority vault recipient signers ix)
    (authenticated : ∀ key ∈ signers, allowed key ∧ ¬ isOffCurve key)
    (run : entrypoint ACC_MEM_LO (serializeTx c (withdrawalMetas authority vault recipient)
      signers ix program) = .ok () post) :
    allowed authority ∧ ¬ isOffCurve authority ∧
      OriginalKey (c.acctOrEmpty vault).data authority := by
  obtain ⟨signed, original, _⟩ := public_successful setup run
  obtain ⟨allowedKey, regular⟩ := authenticated authority signed
  exact ⟨allowedKey, regular, original⟩

/-- The immutable-data trace theorem preserves the concrete original-key and
recipient fields over arbitrary actual withdrawals, rejections, unsolicited
credits and ownership-constrained external steps. The initial account must be
an authenticated existing Vault; this is not a genesis-creation theorem. -/
theorem trace_original_data
    {program vault recipient : Pubkey} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners : Pubkey → Prop} {c₀ cN : Chain} {spent credits : Nat}
    (trace : Trace program vault recipient isOffCurve isProgPda allowedSigners c₀ cN spent credits)
    {initial : ChainAcct} (present : c₀.accts vault = some initial)
    (owner : initial.owner = program) (size : initial.data.size = 144)
    (positive : 0 < initial.lamports.toNat) :
    (cN.acctOrEmpty vault).data = initial.data := by
  obtain ⟨final, lookup, _, data, _⟩ := trace_preserves_and_accounts trace present owner size positive
  simpa only [Chain.acctOrEmpty, lookup] using data

theorem trace_original_keys
    {program vault recipient : Pubkey} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners : Pubkey → Prop} {c₀ cN : Chain} {spent credits : Nat}
    (trace : Trace program vault recipient isOffCurve isProgPda allowedSigners c₀ cN spent credits)
    {initial : ChainAcct} (present : c₀.accts vault = some initial)
    (owner : initial.owner = program) (size : initial.data.size = 144)
    (positive : 0 < initial.lamports.toNat) :
    (∀ key, OriginalKey (cN.acctOrEmpty vault).data key ↔ OriginalKey initial.data key) ∧
      byteArrayReadPubkey (cN.acctOrEmpty vault).data 104 = byteArrayReadPubkey initial.data 104 := by
  rw [trace_original_data trace present owner size positive]
  exact ⟨fun _ => Iff.rfl, rfl⟩

/-- After any supported finite trace, a successful public withdrawal still
requires one of the ORIGINAL keys in the authenticated transaction signer set,
and still pays the original stored destination. -/
theorem public_successful_after_trace
    {program authority vault recipient : Pubkey} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners : Pubkey → Prop} {c₀ cN : Chain} {spent credits : Nat}
    {signers : List Pubkey} {ix : ByteArray} {post : SvmState}
    (trace : Trace program vault recipient isOffCurve isProgPda allowedSigners c₀ cN spent credits)
    {initial : ChainAcct} (present : c₀.accts vault = some initial)
    (owner : initial.owner = program) (size : initial.data.size = 144)
    (positive : 0 < initial.lamports.toNat)
    (setup : Setup cN program authority vault recipient signers ix)
    (run : entrypoint ACC_MEM_LO (serializeTx cN (withdrawalMetas authority vault recipient)
      signers ix program) = .ok () post) :
    authority ∈ signers ∧ OriginalKey initial.data authority ∧
      byteArrayReadPubkey initial.data 104 = recipient := by
  have facts := public_successful setup run
  rw [trace_original_data trace present owner size positive] at facts
  exact facts

/-- Without an original signer, an attempted public withdrawal after any such
trace rolls back the persistent chain, even if its opcode/amount is malformed. -/
theorem no_original_signer_after_trace_rolls_back
    {program authority vault recipient : Pubkey} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners : Pubkey → Prop} {c₀ cN : Chain} {spent credits : Nat}
    {signers : List Pubkey} {ix : ByteArray}
    (trace : Trace program vault recipient isOffCurve isProgPda allowedSigners c₀ cN spent credits)
    {initial : ChainAcct} (present : c₀.accts vault = some initial)
    (owner : initial.owner = program) (size : initial.data.size = 144)
    (positive : 0 < initial.lamports.toNat)
    (setup : Setup cN program authority vault recipient signers ix)
    (absent : ∀ key ∈ signers, ¬ OriginalKey initial.data key) :
    executeChainTxn cN program entrypoint (withdrawalMetas authority vault recipient) signers ix = cN := by
  apply no_original_signer_public_rolls_back setup
  rw [trace_original_data trace present owner size positive]
  exact absent

end VaultV1.Proofs.WithdrawalAuthorization
