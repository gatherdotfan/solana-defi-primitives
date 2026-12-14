import VaultV1.Proofs.SourceWithdrawalComplete
import VaultV1.Proofs.AgaveNestedTrace

open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
namespace VaultV1.Proofs.AgaveWithdrawalBoundary

/-! Per-invocation ABI-v1 boundary for the actual withdrawal program.

The input is an actual field-valid memory image, not equality with `serializeTx`.
In particular neither `rent_epoch`, padding, nor a caller's old raw length header
is constrained here. Agave's authoritative callee serialization must supply the
stated fields/data and authenticated signer provenance. This is not a proof of
Rust serialization, the Agave interpreter, deployed feature activation, or final
runtime writeback. Source execution is the checked actual extracted Mono source.
-/

/-- Complete successful handler conclusions, stated over the actual ABI fields.
The frame covers all account memory except the two proved lamport updates. -/
def Success (s t : SvmState) (input : Ptr) (specs : List SerializedAccSpec)
    (ixLen : UInt64) : Prop :=
  let authority := accPtr input specs 0
  let vault := accPtr input specs 1
  let recipient := accPtr input specs 2
  let instruction := afterAccsPtr input specs + 8
  let amount := s.readU64 (instruction + 1)
  specs.length = 3 ∧ ixLen = 9 ∧
  WithdrawalValidation.Conditions s authority vault recipient (instruction + ixLen) ∧
  SupportedRent s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits ∧
  (Transfer.balance t vault).toNat + amount.toNat = (Transfer.balance s vault).toNat ∧
  (Transfer.balance t recipient).toNat = (Transfer.balance s recipient).toNat + amount.toNat ∧
  effectiveReserve s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits ≤
    (Transfer.balance t vault).toNat ∧
  0 < (Transfer.balance t vault).toNat ∧
  (∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ inSpan (Transfer.lamportPtr vault) 8 x →
    ¬ inSpan (Transfer.lamportPtr recipient) 8 x → t.mem x = s.mem x)

/-- Every actual successful public invocation has the complete withdrawal effect.
No SDK serializer equality is required. -/
theorem success {s t : SvmState} {input : Ptr} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (layout : ValidSerializedInput s input specs ixLen)
    (opcode : s.readU8 (afterAccsPtr input specs + 8) = 1)
    (room : 448 < s.stackSp.toNat) (low : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (aligned : s.stackSp.toNat % 8 = 0)
    (run : entrypoint input s = .ok () t) : Success s t input specs ixLen := by
  obtain ⟨_, create | withdrawal⟩ := (Dispatch.success_iff layout).mp run
  · have impossible : (0 : UInt8) = 1 := create.1.symm.trans opcode
    contradiction
  · obtain ⟨count, length, _, policy, rent, debit, credit, reserve, positive, frame⟩ :=
      Withdrawal.successful layout room low aligned withdrawal.2
    exact ⟨count, length, policy, rent, debit, credit, reserve, positive, frame⟩

/-- Every actual rejected public withdrawal request preserves all account bytes,
including empty data, wrong account count/length, and all policy/Rent failures. -/
theorem failure {s t : SvmState} {input code : UInt64} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (layout : ValidSerializedInput s input specs ixLen)
    (opcode : s.readU8 (afterAccsPtr input specs + 8) = 1)
    (room : 448 < s.stackSp.toNat) (low : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (aligned : s.stackSp.toNat % 8 = 0)
    (run : entrypoint input s = .err code t) :
    ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → t.mem x = s.mem x := by
  have actual := Dispatch.run_eq layout
  rw [opcode] at actual
  by_cases length : ixLen >= 1
  · simp only [length, ite_true] at actual
    change entrypoint input s = withdraw input s at actual
    exact Withdrawal.error_frame layout room low aligned (actual.symm.trans run)
  · simp only [length, ite_false] at actual
    have equal := actual.symm.trans run
    cases equal
    intro x _
    rfl

/-- A single package for all outcomes: actual extracted source halts with the
public Lean program's exact status/memory/meta, and that actual result satisfies
success effects or the rejection frame. There is no success or halting premise. -/
theorem invocation (s : SvmState) (input : Ptr) (specs : List SerializedAccSpec) (ixLen : UInt64)
    (layout : ValidSerializedInput s input specs ixLen)
    (opcode : s.readU8 (afterAccsPtr input specs + 8) = 1)
    (room : 448 < s.stackSp.toNat) (low : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (aligned : s.stackSp.toNat % 8 = 0) :
    (let result := SolanaM.runEntry (entrypoint input) s;
      MonoHalts ArtifactFrontier.source ArtifactFrontier.rodata
        (Input.ofSvmState input s s.stackSp 0 (fun _ => False))
        ⟨result.1, result.2.mem, result.2.toMeta⟩) ∧
    (match entrypoint input s with
      | .ok _ t => Success s t input specs ixLen
      | .err _ t => ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → t.mem x = s.mem x) := by
  refine ⟨SourceWithdrawalComplete.all_with_layout s input specs ixLen layout opcode room low aligned, ?_⟩
  cases run : entrypoint input s with
  | ok value t =>
    have unitEq : value = () := Subsingleton.elim _ _
    subst value
    exact success layout opcode room low aligned run
  | err code t => exact failure layout opcode room low aligned run

/-- The runtime's authoritative account snapshot at a freshly serialized callee
slot. This concerns actual key/owner/balance/length/data fields only. It does not
assert any equality with the caller VM or with a complete SDK input buffer. -/
structure AccountSnapshot (s : SvmState) (slot : Ptr) (account : ChainAcct) : Prop where
  key : readPubkey s (AccountView.keyPtr slot) = account.key
  owner : readPubkey s (AccountView.ownerPtr slot) = account.owner
  lamports : s.readU64 (slot + ABI.accLamportsOffset) = account.lamports
  length : (s.readU64 (slot + ABI.accDataLenOffset)).toNat = account.data.size
  data : readByteArray s (AccountView.dataPtr slot) account.data.size = account.data
  dataBound : (AccountView.dataPtr slot).toNat + account.data.size < 2 ^ 64

/-- Authoritative stored keys, rather than raw caller pointers, determine both
transaction authorization and the fixed destination. The source of a nonzero
callee signer flag is an explicit runtime provenance premise; actual original
membership and the need for a transaction signature are derived by the proof. -/
theorem authoritative_authorization
    {s t : SvmState} {input : Ptr} {specs : List SerializedAccSpec} {ixLen : UInt64}
    {authority vault recipient : ChainAcct} {transactionSigners : List Pubkey}
    (effect : Success s t input specs ixLen)
    (authoritySnapshot : AccountSnapshot s (accPtr input specs 0) authority)
    (vaultSnapshot : AccountSnapshot s (accPtr input specs 1) vault)
    (recipientSnapshot : AccountSnapshot s (accPtr input specs 2) recipient)
    (signerSource : s.readU8 (accPtr input specs 0 + ABI.accIsSignerOffset) ≠ 0 →
      AgaveNestedTrace.Signer transactionSigners authority.key)
    (ordinary : ∀ key, WithdrawalAuthorization.OriginalKey vault.data key →
      ¬ ConcreteIsOffCurvePda key) :
    vault.data.size = 144 ∧ authority.key ∈ transactionSigners ∧
      WithdrawalAuthorization.OriginalKey vault.data authority.key ∧
      byteArrayReadPubkey vault.data 104 = recipient.key ∧
      (Transfer.balance t (accPtr input specs 1)).toNat +
        (s.readU64 (afterAccsPtr input specs + 8 + 1)).toNat = vault.lamports.toNat ∧
      (Transfer.balance t (accPtr input specs 2)).toNat = recipient.lamports.toNat +
        (s.readU64 (afterAccsPtr input specs + 8 + 1)).toNat := by
  obtain ⟨_, _, policy, _, debit, credit, _⟩ := effect
  obtain ⟨_, _, _, signer, _, _, _, _, size, _, _, destination, keys⟩ := policy
  have dataSize : vault.data.size = 144 := by
    rw [← vaultSnapshot.length, size]
    rfl
  have field (off : Nat) (fits : off + 32 ≤ 144) :
      byteArrayReadPubkey vault.data off =
        readPubkey s (AccountView.dataPtr (accPtr input specs 1) + UInt64.ofNat off) := by
    rw [← vaultSnapshot.data]
    exact byteArrayReadPubkey_readByteArray s _ _ off (by rwa [dataSize]) vaultSnapshot.dataBound
  have f8 := field 8 (by decide)
  have f40 := field 40 (by decide)
  have f72 := field 72 (by decide)
  have f104 := field 104 (by decide)
  have original : WithdrawalAuthorization.OriginalKey vault.data authority.key := by
    unfold WithdrawalAuthorization.OriginalKey
    rw [f8, f40, f72]
    simpa only [keyAOff, keyBOff, keyCOff, UInt64.reduceOfNat, authoritySnapshot.key] using keys
  refine ⟨dataSize, AgaveNestedTrace.ordinary_signer (signerSource signer) (ordinary _ original),
    original, ?_, ?_, ?_⟩
  · rw [f104]
    exact destination.trans recipientSnapshot.key
  · simpa only [Transfer.balance, Transfer.lamportPtr, vaultSnapshot.lamports] using debit
  · simpa only [Transfer.balance, Transfer.lamportPtr, recipientSnapshot.lamports] using credit

/-- Actual public execution, authoritative field/data snapshots and runtime signer
provenance compose directly; callers need not assume any `Success` postcondition.
The checked source theorem `invocation` applies to this same input and execution. -/
theorem public_authoritative_success
    {s t : SvmState} {input : Ptr} {specs : List SerializedAccSpec} {ixLen : UInt64}
    {authority vault recipient : ChainAcct} {transactionSigners : List Pubkey}
    (layout : ValidSerializedInput s input specs ixLen)
    (opcode : s.readU8 (afterAccsPtr input specs + 8) = 1)
    (room : 448 < s.stackSp.toNat) (low : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (aligned : s.stackSp.toNat % 8 = 0)
    (authoritySnapshot : AccountSnapshot s (accPtr input specs 0) authority)
    (vaultSnapshot : AccountSnapshot s (accPtr input specs 1) vault)
    (recipientSnapshot : AccountSnapshot s (accPtr input specs 2) recipient)
    (signerSource : s.readU8 (accPtr input specs 0 + ABI.accIsSignerOffset) ≠ 0 →
      AgaveNestedTrace.Signer transactionSigners authority.key)
    (ordinary : ∀ key, WithdrawalAuthorization.OriginalKey vault.data key →
      ¬ ConcreteIsOffCurvePda key)
    (run : entrypoint input s = .ok () t) :
    Success s t input specs ixLen ∧
      vault.data.size = 144 ∧ authority.key ∈ transactionSigners ∧
      WithdrawalAuthorization.OriginalKey vault.data authority.key ∧
      byteArrayReadPubkey vault.data 104 = recipient.key ∧
      (Transfer.balance t (accPtr input specs 1)).toNat +
        (s.readU64 (afterAccsPtr input specs + 8 + 1)).toNat = vault.lamports.toNat ∧
      (Transfer.balance t (accPtr input specs 2)).toNat = recipient.lamports.toNat +
        (s.readU64 (afterAccsPtr input specs + 8 + 1)).toNat := by
  have effect := success layout opcode room low aligned run
  exact ⟨effect, authoritative_authorization effect authoritySnapshot vaultSnapshot
    recipientSnapshot signerSource ordinary⟩

end VaultV1.Proofs.AgaveWithdrawalBoundary
