import VaultV1.Withdraw
import LeanSVM.Verify.Specs

open LeanSVM LeanSVM.Verify

namespace VaultV1.Proofs.WithdrawalValidation

/-! This module characterizes the actual read-only validation helper. Signer and
writable flags are authenticated by the runtime, not by these memory semantics.
Key membership is the original one-of-three policy, independent of the recipient. -/

private theorem unit_eq (u : Unit) : u = () := Subsingleton.elim _ _

/-- The concrete input-memory conditions checked by withdrawal validation. -/
def Conditions (s : SvmState) (authority vault recipient : AccountView) (programId : Ptr) : Prop :=
  s.mem authority = ABI.nonDupMarker ∧
  s.mem vault = ABI.nonDupMarker ∧
  s.mem recipient = ABI.nonDupMarker ∧
  s.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
  s.readU8 (vault + ABI.accIsWritableOffset) ≠ 0 ∧
  s.readU8 (recipient + ABI.accIsWritableOffset) ≠ 0 ∧
  readPubkey s (AccountView.ownerPtr vault) = readPubkey s programId ∧
  s.readU8 (vault + ABI.accIsExecutableOffset) = 0 ∧
  s.readU64 (vault + ABI.accDataLenOffset) = stateSize ∧
  s.readU64 (AccountView.dataPtr vault) = magic ∧
  readPubkey s (AccountView.keyPtr vault) ≠ readPubkey s (AccountView.keyPtr recipient) ∧
  readPubkey s (AccountView.dataPtr vault + ownerOff) = readPubkey s (AccountView.keyPtr recipient) ∧
  (readPubkey s (AccountView.dataPtr vault + keyAOff) = readPubkey s (AccountView.keyPtr authority) ∨
    readPubkey s (AccountView.dataPtr vault + keyBOff) = readPubkey s (AccountView.keyPtr authority) ∨
    readPubkey s (AccountView.dataPtr vault + keyCOff) = readPubkey s (AccountView.keyPtr authority))

/-- The helper succeeds exactly for its explicit policy and never changes state on success. -/
theorem ok_iff (authority vault recipient : AccountView) (programId : Ptr) (s t : SvmState) :
    validateWithdrawal authority vault recipient programId s = .ok () t ↔
      Conditions s authority vault recipient programId ∧ t = s := by
  simp [validateWithdrawal, bind_ok_iff, unit_eq, requireNonDup_ok_iff, requireSigner_ok_iff,
    requireWritable_ok_iff, requireKeyEq_ok_iff, requireKeyNe_ok_iff, pubkeyEq_ok_iff,
    AccountView.isExecutable, AccountView.dataLen, AccountView.readDataU64,
    rawLoadU8_ok_iff, rawLoadU64_ok_iff, require_ok_iff,
    Conditions, AccountView.dataPtr, and_assoc, or_assoc]

/-- Valid concrete inputs constructively execute validation without writes. -/
theorem succeeds (authority vault recipient : AccountView) (programId : Ptr) (s : SvmState)
    (valid : Conditions s authority vault recipient programId) :
    validateWithdrawal authority vault recipient programId s = .ok () s :=
  (ok_iff ..).mpr ⟨valid, rfl⟩

/-- Invalid concrete policy cannot produce a successful result. -/
theorem rejects {authority vault recipient : AccountView} {programId : Ptr} {s t : SvmState}
    (invalid : ¬ Conditions s authority vault recipient programId) :
    validateWithdrawal authority vault recipient programId s ≠ .ok () t := by
  intro run
  exact invalid ((ok_iff ..).mp run).1

private def PreservesState {α : Type} (m : SolanaM α) : Prop :=
  ∀ s, match m s with
    | .ok _ t => t = s
    | .err _ t => t = s

private theorem bind_preserves {α β : Type} (m : SolanaM α) (f : α → SolanaM β)
    (first : PreservesState m) (next : ∀ a, PreservesState (f a)) :
    PreservesState (m >>= f) := by
  intro s
  simp only [Bind.bind, SolanaM.bind]
  cases run : m s with
  | ok a t =>
    have ht := first s
    rw [run] at ht
    subst t
    exact next a s
  | err code t =>
    have ht := first s
    rw [run] at ht
    exact ht

private theorem pure_preserves {α : Type} (a : α) : PreservesState (pure a) := by
  intro s
  rfl

private theorem load8_preserves (p : Ptr) : PreservesState (rawLoadU8 p) := by
  intro s
  rfl

private theorem load64_preserves (p : Ptr) : PreservesState (rawLoadU64 p) := by
  intro s
  rfl

private theorem require_preserves (b : Bool) (code : UInt64) :
    PreservesState (SolanaM.require b code) := by
  intro s
  cases b
  all_goals rfl

private theorem pubkey_preserves (p q : Ptr) : PreservesState (pubkeyEq p q) := by
  intro s
  have run := (pubkeyEq_ok_iff p q (decide (readPubkey s p = readPubkey s q)) s s).mpr ⟨rfl, rfl⟩
  rw [run]

private theorem validation_preserves (authority vault recipient : AccountView) (programId : Ptr) :
    PreservesState (validateWithdrawal authority vault recipient programId) := by
  unfold validateWithdrawal requireNonDup AccountView.requireNonDup
    requireSigner AccountView.requireSigner AccountView.isSigner
    requireWritable AccountView.requireWritable AccountView.isWritable
    requireKeyEq requireKeyNe AccountView.isExecutable AccountView.dataLen AccountView.readDataU64
  repeat first
    | exact pure_preserves _
    | exact load8_preserves _
    | exact load64_preserves _
    | exact require_preserves _ _
    | exact pubkey_preserves _ _
    | apply bind_preserves
    | intro a

/-- Rejected validation also leaves the entire state unchanged, before any withdrawal write. -/
theorem error_unchanged {authority vault recipient : AccountView} {programId code : UInt64}
    {s t : SvmState}
    (run : validateWithdrawal authority vault recipient programId s = .err code t) : t = s := by
  have unchanged := validation_preserves authority vault recipient programId s
  rw [run] at unchanged
  exact unchanged

end VaultV1.Proofs.WithdrawalValidation
