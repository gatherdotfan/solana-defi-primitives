import VaultV1.Proofs.Withdrawal
import VaultV1.Proofs.Dispatch
import LeanSVM.Verify.TxCommitFrame

open LeanSVM LeanSVM.Verify
open LeanSVM.Verify.TxCommitFrame

namespace VaultV1.Proofs.WithdrawalTrace

/-!
Persistent account-database traces beginning with an already-created, authenticated
Vault. Withdrawal edges execute the actual handler on fresh canonical serialized
input and commit its actual post-state. External edges use the SDK's Solana account
ownership law; that runtime provenance is an explicit assumption, not a local
proof of arbitrary external binaries. Deposits are the observed nonnegative
lamport change, derived after the transition, never a pre-assumed Vault delta.

This slice does not establish creation/genesis, the signature verifier, fees,
the deployed binary, inbound CPI traces, or unsupported future rent-policy
liveness. External edges are effects satisfying the SDK ownership rule, not
transactions that include an invocation of the Vault itself.
-/

def withdrawalMetas (authority vault recipient : Pubkey) : List TxAccMeta :=
  [⟨authority, false⟩, ⟨vault, true⟩, ⟨recipient, true⟩]

structure Setup (c : Chain) (program authority vault recipient : Pubkey)
    (signers : List Pubkey) (ix : ByteArray) : Prop where
  bounds : AgaveTxBounds c (withdrawalMetas authority vault recipient) signers ix
  keys : ((withdrawalMetas authority vault recipient).map TxAccMeta.key).Nodup

def Setup.slots {c : Chain} {program authority vault recipient : Pubkey}
    {signers : List Pubkey} {ix : ByteArray}
    (s : Setup c program authority vault recipient signers ix) :
    TxSlotBundle c (withdrawalMetas authority vault recipient) signers ix program 3 :=
  AgaveConstructiveStep.ofBounds s.bounds s.keys

private theorem mutable_word_outside_field {p q x : Ptr} {sz : Nat}
    (pFit : p.toNat + 88 + sz < 2 ^ 64)
    (qFit : q.toNat + 88 < 2 ^ 64)
    (separate : p.toNat + 88 + sz ≤ q.toNat ∨ q.toNat + 88 ≤ p.toNat)
    (field : (p.toNat + 40 ≤ x.toNat ∧ x.toNat < p.toNat + 72) ∨
      (p.toNat + 80 ≤ x.toNat ∧ x.toNat < p.toNat + 88 + sz)) :
    ¬ inSpan (Transfer.lamportPtr p) 8 x ∧ ¬ inSpan (Transfer.lamportPtr q) 8 x := by
  have hp : (Transfer.lamportPtr p).toNat = p.toNat + 72 := by
    unfold Transfer.lamportPtr
    rw [u64_add_toNat_noWrap (by change p.toNat + 72 < 2 ^ 64; omega)]
    rfl
  have hq : (Transfer.lamportPtr q).toNat = q.toNat + 72 := by
    unfold Transfer.lamportPtr
    rw [u64_add_toNat_noWrap (by change q.toNat + 72 < 2 ^ 64; omega)]
    rfl
  simp only [inSpan, hp, hq]
  change ¬ (p.toNat + 72 ≤ x.toNat ∧ x.toNat < p.toNat + 72 + 8) ∧
    ¬ (q.toNat + 72 ≤ x.toNat ∧ x.toNat < q.toNat + 72 + 8)
  omega

/-- Lift a lamport-only successful withdrawal to exact persistent Vault data,
owner, executable flag and lamport readback. The input is a real serialized run. -/
theorem withdrawal_commit
    {c : Chain} {program authority vault recipient : Pubkey}
    {signers : List Pubkey} {ix : ByteArray} {post : SvmState}
    (setup : Setup c program authority vault recipient signers ix)
    (run : withdraw ACC_MEM_LO (serializeTx c (withdrawalMetas authority vault recipient)
      signers ix program) = .ok () post) :
    let c' := commitTx c (withdrawalMetas authority vault recipient) signers post
    let amount := (setup.slots.sPre.readU64
      (afterAccsPtr ACC_MEM_LO setup.slots.specs + 8 + 1)).toNat
    c'.accts vault = some (c'.acctOrEmpty vault) ∧
    (c'.acctOrEmpty vault).owner = (c.acctOrEmpty vault).owner ∧
    (c'.acctOrEmpty vault).data = (c.acctOrEmpty vault).data ∧
    (c'.acctOrEmpty vault).executable = (c.acctOrEmpty vault).executable ∧
    (c'.acctOrEmpty vault).lamports.toNat + amount = (c.acctOrEmpty vault).lamports.toNat ∧
    0 < (c'.acctOrEmpty vault).lamports.toNat := by
  let b := setup.slots
  have nv : b.nonDup ⟨1, by decide⟩ = true := rfl
  have nr : b.nonDup ⟨2, by decide⟩ = true := rfl
  have vInfo := b.slot_info nv
  have rInfo := b.slot_info nr
  dsimp only at vInfo rInfo
  have hSeparate := TxCommitFrame.slotDisjoint (b := b)
    (i := ⟨1, by decide⟩) (j := ⟨2, by decide⟩) (by decide) nv nr
  dsimp only [SlotDisjoint] at hSeparate
  obtain ⟨_, _, _, _, _, debit, _, _, positive, frame⟩ :=
    Withdrawal.successful setup.slots.validInput
      (by change 448 < STACK_MEM_HI.toNat; decide)
      (by change STACK_MEM_HI.toNat < ACC_MEM_LO.toNat; decide)
      (by change STACK_MEM_HI.toNat % 8 = 0; decide) run
  have dataFrame (x : Ptr)
      (field : ((b.slotPtr 1).toNat + 40 ≤ x.toNat ∧ x.toNat < (b.slotPtr 1).toNat + 72) ∨
        ((b.slotPtr 1).toNat + 80 ≤ x.toNat ∧
          x.toNat < (b.slotPtr 1).toNat + 88 + (b.acct ⟨1, by decide⟩).data.size)) :
      post.mem x = b.sPre.mem x := by
    have outside := mutable_word_outside_field
      (p := b.slotPtr 1) (q := b.slotPtr 2) (sz := (b.acct ⟨1, by decide⟩).data.size)
      (by have bound := vInfo.2.1; omega) (by have bound := rInfo.2.1; omega)
      (by omega) field
    exact frame x (by have lower := vInfo.1; omega) outside.1 outside.2
  have ownerNat : (AccountView.ownerPtr (b.slotPtr 1)).toNat = (b.slotPtr 1).toNat + 40 :=
    ownerPtr_toNat_of_lt (by have bound := vInfo.2.1; omega)
  have lenNat : (b.slotPtr 1 + ABI.accDataLenOffset).toNat = (b.slotPtr 1).toNat + 80 := by
    rw [u64_add_toNat_noWrap (by change (b.slotPtr 1).toNat + 80 < 2 ^ 64; have bound := vInfo.2.1; omega)]
    rfl
  have ownerSame : readPubkey post (AccountView.ownerPtr (b.slotPtr 1)) =
      readPubkey b.sPre (AccountView.ownerPtr (b.slotPtr 1)) := by
    apply readPubkey_eq_of_memEqRange
    · rw [ownerNat]
      have bound := vInfo.2.1
      omega
    · intro x inside
      apply dataFrame
      left
      unfold inSpan at inside
      change (AccountView.ownerPtr (b.slotPtr 1)).toNat ≤ x.toNat ∧
        x.toNat < (AccountView.ownerPtr (b.slotPtr 1)).toNat + 32 at inside
      rw [ownerNat] at inside
      omega
  have lenSame : post.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) =
      b.sPre.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) := by
    apply readU64_eq_of_memEqRange
    · rw [lenNat]
      have bound := vInfo.2.1
      omega
    · intro x inside
      apply dataFrame
      right
      unfold inSpan at inside
      change (b.slotPtr 1 + ABI.accDataLenOffset).toNat ≤ x.toNat ∧
        x.toNat < (b.slotPtr 1 + ABI.accDataLenOffset).toNat + 8 at inside
      rw [lenNat] at inside
      omega
  have writable : WritableSlot b ⟨1, by decide⟩ := by
    constructor
    · exact nv
    · simp [TxSlotBundle.key, TxSlotBundle.accMeta, withdrawalMetas, metaIsWritable]
  have readback := readback_of_fields writable
    (ownerSame.trans vInfo.2.2.2.2.1)
    (by rw [lenSame, vInfo.2.2.2.2.2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
        have bound := vInfo.2.1
        omega)
  have dataNat : (b.dataPtr 1).toNat = (b.slotPtr 1).toNat + 88 :=
    dataPtr_toNat_of_lt (by have bound := vInfo.2.1; omega)
  have dataSame : readByteArray post (b.dataPtr 1) (b.acct ⟨1, by decide⟩).data.size =
      (b.acct ⟨1, by decide⟩).data := by
    apply byteArray_ext_of_read_eq (readByteArray_size _ _ _)
    intro off inside
    rw [readByteArray_size] at inside
    rw [byteArrayRead_readByteArray _ _ _ _ inside]
    have addrNat : (b.dataPtr 1 + UInt64.ofNat off).toNat = (b.slotPtr 1).toNat + 88 + off := by
      rw [u64_add_ofNat_toNat_noWrap (by rw [dataNat]; have bound := vInfo.2.1; omega), dataNat]
    rw [dataFrame _ (Or.inr (by rw [addrNat]; omega))]
    exact vInfo.2.2.2.2.2.2.2.2.2 off inside
  have oldBalance : Transfer.balance b.sPre (b.slotPtr 1) = (b.acct ⟨1, by decide⟩).lamports :=
    vInfo.2.2.2.2.2.1
  change (Transfer.balance post (b.slotPtr 1)).toNat + _ =
    (Transfer.balance b.sPre (b.slotPtr 1)).toNat at debit
  rw [oldBalance] at debit
  have readLamports : ((commitTx c (withdrawalMetas authority vault recipient) signers post).acctOrEmpty vault).lamports =
      post.readU64 (b.slotPtr 1 + ABI.accLamportsOffset) := readback.lamports_eq_read
  refine ⟨readback.lookup, readback.owner_eq, readback.data_eq.trans dataSame,
    readback.executable_eq, ?_, ?_⟩
  · rw [readLamports]
    exact debit
  · rw [readLamports]
    exact positive

def requestedAmount (c : Chain) (program authority vault recipient : Pubkey)
    (signers : List Pubkey) (ix : ByteArray) : Nat :=
  ((serializeTx c (withdrawalMetas authority vault recipient) signers ix program).readU64
    (afterAccsPtr ACC_MEM_LO (txAccSpecs c (withdrawalMetas authority vault recipient) signers) + 8 + 1)).toNat

def vaultBalance (c : Chain) (vault : Pubkey) : Nat := (c.acctOrEmpty vault).lamports.toNat

/-- Operational edges. Only actual successful withdrawal executions contribute
debits; failures use transaction rollback. External account effects are the
pinned SDK's generic Agave ownership semantics, including unsolicited credits. -/
inductive Step (program vault recipient : Pubkey) (isOffCurve : IsOffCurvePda)
    (isProgPda allowedSigners : Pubkey → Prop) : Chain → Chain → Nat → Nat → Prop where
  | withdrawal {c : Chain} (authority : Pubkey) (signers : List Pubkey) (ix : ByteArray)
      (setup : Setup c program authority vault recipient signers ix)
      (signed : ∀ key ∈ signers, allowedSigners key ∧ ¬ isOffCurve key)
      (post : SvmState)
      (run : withdraw ACC_MEM_LO (serializeTx c (withdrawalMetas authority vault recipient)
        signers ix program) = .ok () post) :
      Step program vault recipient isOffCurve isProgPda allowedSigners c
        (commitTx c (withdrawalMetas authority vault recipient) signers post)
        (requestedAmount c program authority vault recipient signers ix) 0
  | rejected {c : Chain} (authority : Pubkey) (signers : List Pubkey) (ix : ByteArray)
      (setup : Setup c program authority vault recipient signers ix)
      (signed : ∀ key ∈ signers, allowedSigners key ∧ ¬ isOffCurve key)
      (length : ix.size = 9)
      (opcode : setup.slots.sPre.readU8 (afterAccsPtr ACC_MEM_LO setup.slots.specs + 8) = 1)
      (code : UInt64) (post : SvmState)
      (run : withdraw ACC_MEM_LO (serializeTx c (withdrawalMetas authority vault recipient)
        signers ix program) = .err code post) :
      Step program vault recipient isOffCurve isProgPda allowedSigners c c 0 0
  | external {c c' : Chain} (externalProgram : Pubkey) (different : externalProgram ≠ program)
      (runtime : AgaveExternalIxStep externalProgram isOffCurve isProgPda allowedSigners c c') :
      Step program vault recipient isOffCurve isProgPda allowedSigners c c' 0
        (vaultBalance c' vault - vaultBalance c vault)
  | tick {c c' : Chain} (monotone : c.slot.toNat ≤ c'.slot.toNat) (accounts : c'.accts = c.accts) :
      Step program vault recipient isOffCurve isProgPda allowedSigners c c' 0 0

/-- Witness that successful edges coincide with the SDK's real serialize/run/
commit transaction, rather than a second balance-update implementation. -/
theorem withdrawal_edge_executes
    {c : Chain} {program authority vault recipient : Pubkey}
    {signers : List Pubkey} {ix : ByteArray} {post : SvmState}
    (run : withdraw ACC_MEM_LO (serializeTx c (withdrawalMetas authority vault recipient)
      signers ix program) = .ok () post) :
    executeChainTxn c program withdraw (withdrawalMetas authority vault recipient) signers ix =
      commitTx c (withdrawalMetas authority vault recipient) signers post := by
  simp only [executeChainTxn, run]

/-- Successful trace withdrawals also execute the sole public program entrypoint;
its dispatch prefix is linked through the actual successful opcode/length checks. -/
theorem withdrawal_edge_public_entrypoint
    {c : Chain} {program authority vault recipient : Pubkey}
    {signers : List Pubkey} {ix : ByteArray} {post : SvmState}
    (setup : Setup c program authority vault recipient signers ix)
    (run : withdraw ACC_MEM_LO (serializeTx c (withdrawalMetas authority vault recipient)
      signers ix program) = .ok () post) :
    executeChainTxn c program entrypoint (withdrawalMetas authority vault recipient) signers ix =
      commitTx c (withdrawalMetas authority vault recipient) signers post := by
  obtain ⟨_, length, opcode, _⟩ := Withdrawal.successful setup.slots.validInput
    (by change 448 < STACK_MEM_HI.toNat; decide)
    (by change STACK_MEM_HI.toNat < ACC_MEM_LO.toNat; decide)
    (by change STACK_MEM_HI.toNat % 8 = 0; decide) run
  have publicRun := (Dispatch.success_iff setup.slots.validInput).mpr
    ⟨by rw [length]; decide, Or.inr ⟨opcode, run⟩⟩
  simp only [TxSlotBundle.sPre] at publicRun
  simp only [executeChainTxn, publicRun]

theorem rejected_edge_rolls_back
    {c : Chain} {program authority vault recipient : Pubkey}
    {signers : List Pubkey} {ix : ByteArray} {post : SvmState} {code : UInt64}
    (run : withdraw ACC_MEM_LO (serializeTx c (withdrawalMetas authority vault recipient)
      signers ix program) = .err code post) :
    executeChainTxn c program withdraw (withdrawalMetas authority vault recipient) signers ix = c := by
  simp only [executeChainTxn, run]

theorem rejected_edge_public_entrypoint
    {c : Chain} {program authority vault recipient : Pubkey}
    {signers : List Pubkey} {ix : ByteArray} {post : SvmState} {code : UInt64}
    (setup : Setup c program authority vault recipient signers ix) (length : ix.size = 9)
    (opcode : setup.slots.sPre.readU8 (afterAccsPtr ACC_MEM_LO setup.slots.specs + 8) = 1)
    (run : withdraw ACC_MEM_LO (serializeTx c (withdrawalMetas authority vault recipient)
      signers ix program) = .err code post) :
    executeChainTxn c program entrypoint (withdrawalMetas authority vault recipient) signers ix = c := by
  have layout : ValidSerializedInput setup.slots.sPre ACC_MEM_LO setup.slots.specs 9 := by
    simpa [length] using setup.slots.validInput
  have publicRun := (Dispatch.withdrawal layout opcode).trans run
  simp only [TxSlotBundle.sPre] at publicRun
  simp only [executeChainTxn, publicRun]

/-- Every real edge preserves all account state except lamports, and derives
the exact natural-number debit/credit equation. No balance effect is an edge
premise. The account must already exist and belong to this immutable program. -/
theorem step_effect
    {program vault recipient : Pubkey} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners : Pubkey → Prop} {c c' : Chain} {spent credited : Nat}
    (step : Step program vault recipient isOffCurve isProgPda allowedSigners c c' spent credited)
    {a : ChainAcct} (present : c.accts vault = some a) (owner : a.owner = program)
    (positive : 0 < a.lamports.toNat) :
    ∃ a', c'.accts vault = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data ∧
      a'.executable = a.executable ∧ 0 < a'.lamports.toNat ∧
      a'.lamports.toNat + spent = a.lamports.toNat + credited := by
  cases step with
  | withdrawal authority signers ix setup signed post run =>
    obtain ⟨lookup, sameOwner, sameData, sameExecutable, debit, nonzero⟩ := withdrawal_commit setup run
    have old : c.acctOrEmpty vault = a := by simp only [Chain.acctOrEmpty, present]
    rw [old] at sameOwner sameData sameExecutable debit
    exact ⟨_, lookup, sameOwner, sameData, sameExecutable, nonzero,
      by simpa only [requestedAmount, Nat.add_zero, TxSlotBundle.sPre, TxSlotBundle.specs] using debit⟩
  | rejected => exact ⟨a, present, rfl, rfl, rfl, positive, by omega⟩
  | external ext different runtime =>
    obtain ⟨lamports, nondecreasing, lookup⟩ := runtime.ownerRule vault a present
      (by rw [owner]; exact different.symm)
    have old : c.acctOrEmpty vault = a := by simp only [Chain.acctOrEmpty, present]
    have new : c'.acctOrEmpty vault = { a with lamports := lamports } := by
      simp only [Chain.acctOrEmpty, lookup]
    refine ⟨{ a with lamports := lamports }, lookup, rfl, rfl, rfl, ?_, ?_⟩
    · change 0 < lamports.toNat
      omega
    · simp only [vaultBalance, old, new]
      omega
  | tick monotone accounts =>
    exact ⟨a, by rw [accounts]; exact present, rfl, rfl, rfl, positive, by omega⟩

/-- Arbitrary finite interleavings. Counters are sums of actual requests and
observed external credits, with no invariant or balance equation in constructors. -/
inductive Trace (program vault recipient : Pubkey) (isOffCurve : IsOffCurvePda)
    (isProgPda allowedSigners : Pubkey → Prop) : Chain → Chain → Nat → Nat → Prop where
  | refl (c : Chain) : Trace program vault recipient isOffCurve isProgPda allowedSigners c c 0 0
  | step {c₀ c₁ c₂ : Chain} {spent credits debit credit : Nat}
      (prior : Trace program vault recipient isOffCurve isProgPda allowedSigners c₀ c₁ spent credits)
      (next : Step program vault recipient isOffCurve isProgPda allowedSigners c₁ c₂ debit credit) :
      Trace program vault recipient isOffCurve isProgPda allowedSigners c₀ c₂
        (spent + debit) (credits + credit)

/-- The complete persistent Vault data buffer is identical after any finite
trace. In particular every byte of its 144-byte initialized state is immutable.
Final balance plus all actual withdrawals equals initial balance plus deposits. -/
theorem trace_preserves_and_accounts
    {program vault recipient : Pubkey} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners : Pubkey → Prop} {c₀ cN : Chain} {spent credits : Nat}
    (trace : Trace program vault recipient isOffCurve isProgPda allowedSigners c₀ cN spent credits)
    {initial : ChainAcct} (present : c₀.accts vault = some initial)
    (owner : initial.owner = program) (size : initial.data.size = 144)
    (positive : 0 < initial.lamports.toNat) :
    ∃ final, cN.accts vault = some final ∧ final.owner = initial.owner ∧
      final.data = initial.data ∧ final.data.size = 144 ∧
      final.executable = initial.executable ∧ 0 < final.lamports.toNat ∧
      final.lamports.toNat + spent = initial.lamports.toNat + credits := by
  induction trace with
  | refl => exact ⟨initial, present, rfl, rfl, size, rfl, positive, by omega⟩
  | step prior next ih =>
    obtain ⟨middle, hMiddle, middleOwner, middleData, _, middleExec, middlePositive, ledger⟩ := ih
    obtain ⟨final, hFinal, finalOwner, finalData, finalExec, finalPositive, delta⟩ :=
      step_effect next hMiddle (middleOwner.trans owner) middlePositive
    refine ⟨final, hFinal, finalOwner.trans middleOwner, finalData.trans middleData,
      ?_, finalExec.trans middleExec, finalPositive, ?_⟩
    · rw [finalData, middleData, size]
    · omega

/-- An arbitrary successful real transaction yields a nonempty trace. This is
usable directly with `Withdrawal.succeeds`; the trace relation is not restricted
to the reflexive case or to a particular concrete amount. -/
theorem single_withdrawal_trace
    {c : Chain} {program authority vault recipient : Pubkey}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}
    {signers : List Pubkey} {ix : ByteArray}
    (setup : Setup c program authority vault recipient signers ix)
    (signed : ∀ key ∈ signers, allowedSigners key ∧ ¬ isOffCurve key)
    (success : ∃ post, withdraw ACC_MEM_LO
      (serializeTx c (withdrawalMetas authority vault recipient) signers ix program) = .ok () post) :
    ∃ post, Trace program vault recipient isOffCurve isProgPda allowedSigners c
      (commitTx c (withdrawalMetas authority vault recipient) signers post)
      (requestedAmount c program authority vault recipient signers ix) 0 := by
  obtain ⟨post, run⟩ := success
  refine ⟨post, ?_⟩
  simpa only [Nat.zero_add] using Trace.step (Trace.refl c)
    (Step.withdrawal (isProgPda := isProgPda) authority signers ix setup signed post run)

/-- Constructive nonempty persistent trace from concrete serialized-input and
affordability conditions. No execution-success or balance-effect premise is
used: the complete actual withdrawal is constructed by `Withdrawal.succeeds`.
This covers zero, partial and full spendable withdrawal requests alike. -/
theorem constructive_withdrawal_trace
    {c : Chain} {program authority vault recipient : Pubkey}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}
    {signers : List Pubkey} {ix : ByteArray}
    (setup : Setup c program authority vault recipient signers ix)
    (signed : ∀ key ∈ signers, allowedSigners key ∧ ¬ isOffCurve key)
    (length : ix.size = 9)
    (opcode : setup.slots.sPre.readU8 (afterAccsPtr ACC_MEM_LO setup.slots.specs + 8) = 1)
    (policy : WithdrawalValidation.Conditions setup.slots.sPre
      (setup.slots.slotPtr 0) (setup.slots.slotPtr 1) (setup.slots.slotPtr 2)
      (afterAccsPtr ACC_MEM_LO setup.slots.specs + 8 + 9))
    (supported : SupportedRent c.rent.lamportsPerByteYear c.rent.exemptionThresholdBits)
    (enough : (setup.slots.sPre.readU64 (afterAccsPtr ACC_MEM_LO setup.slots.specs + 8 + 1)).toNat ≤
      (Transfer.balance setup.slots.sPre (setup.slots.slotPtr 1)).toNat)
    (storage : effectiveReserve c.rent.lamportsPerByteYear c.rent.exemptionThresholdBits ≤
      (Transfer.balance setup.slots.sPre (setup.slots.slotPtr 1)).toNat -
        (setup.slots.sPre.readU64 (afterAccsPtr ACC_MEM_LO setup.slots.specs + 8 + 1)).toNat)
    (room : (Transfer.balance setup.slots.sPre (setup.slots.slotPtr 2)).toNat +
      (setup.slots.sPre.readU64 (afterAccsPtr ACC_MEM_LO setup.slots.specs + 8 + 1)).toNat < 2 ^ 64) :
    ∃ post, Trace program vault recipient isOffCurve isProgPda allowedSigners c
      (commitTx c (withdrawalMetas authority vault recipient) signers post)
      (requestedAmount c program authority vault recipient signers ix) 0 := by
  apply single_withdrawal_trace setup signed
  apply Withdrawal.succeeds setup.slots.sPre ACC_MEM_LO setup.slots.specs
  · simpa [length] using setup.slots.validInput
  · change (txAccSpecs c (withdrawalMetas authority vault recipient) signers).length = 3
    rw [txAccSpecs_length]
    rfl
  · exact opcode
  · exact policy
  · change 448 < STACK_MEM_HI.toNat
    decide
  · change STACK_MEM_HI.toNat < ACC_MEM_LO.toNat
    decide
  · change STACK_MEM_HI.toNat % 8 = 0
    decide
  · exact supported
  · exact enough
  · exact storage
  · exact room

/-- Every externally permitted deposit is admitted after any already-proved
prefix; no new recipient signature, fresh multisig, or fixed deposit amount is
required by this trace relation. The runtime rule still governs external code. -/
theorem append_external_credit
    {program vault recipient externalProgram : Pubkey} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners : Pubkey → Prop} {c₀ c₁ c₂ : Chain} {spent credits : Nat}
    (prior : Trace program vault recipient isOffCurve isProgPda allowedSigners c₀ c₁ spent credits)
    (different : externalProgram ≠ program)
    (runtime : AgaveExternalIxStep externalProgram isOffCurve isProgPda allowedSigners c₁ c₂) :
    Trace program vault recipient isOffCurve isProgPda allowedSigners c₀ c₂ spent
      (credits + (vaultBalance c₂ vault - vaultBalance c₁ vault)) := by
  simpa only [Nat.add_zero] using Trace.step prior (Step.external externalProgram different runtime)

end VaultV1.Proofs.WithdrawalTrace
