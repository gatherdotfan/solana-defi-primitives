import VaultV1.Proofs.InboundContent
import VaultV1.Proofs.InboundVmTrace

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.InboundContentTrace

/-! Same actual repeated-CPI trace, now with no raw-header coherence condition.
Authoritative final deserialization is composed separately. -/

structure Effect (vault recipient : CpiAccountInfo) (s t : SvmState) (amount : Nat) : Prop where
  owner : memReadPubkey t.mem vault.ownerPtr = memReadPubkey s.mem vault.ownerPtr
  data : ∀ off : Nat, off < vault.dataLen.toNat →
    t.mem (vault.dataPtr + UInt64.ofNat off) = s.mem (vault.dataPtr + UInt64.ofNat off)
  debit : (t.readU64 vault.lamportsPtr).toNat + amount = (s.readU64 vault.lamportsPtr).toNat
  credit : (t.readU64 recipient.lamportsPtr).toNat = (s.readU64 recipient.lamportsPtr).toNat + amount

theorem step_effect {program : Pubkey} {vault recipient : CpiAccountInfo}
    {environment s t : SvmState} {fallback : VerifyCpiFullHandler} {amount : Nat}
    (geometry : InboundVmTrace.Geometry vault recipient)
    (installed : InboundSite.Installed program environment fallback s)
    (step : InboundVmTrace.Step program vault recipient s t amount) :
    InboundSite.Installed program environment fallback t ∧ Effect vault recipient s t amount := by
  cases step with
  | withdrawal target length opcode resolved run =>
    obtain ⟨cs, post, marshaled, executed, _⟩ := InboundSite.success installed target length opcode run
    have unique := InboundNormalization.withdrawal_distinct marshaled resolved executed
    have frame := InboundContent.actual installed target length opcode resolved geometry.immutable run
    have balance := InboundSite.transfer installed target length opcode resolved unique
      geometry.immutable.lamportsBound geometry.recipientBound geometry.separate run
    exact ⟨InboundSite.preserved installed run, ⟨frame.1, frame.2, balance.1, balance.2.1⟩⟩
  | rejected run =>
    have unchanged := InboundRollback.syscall_error_state _ _ _ _ _ _ _ _ run
    subst t
    exact ⟨installed, ⟨rfl, fun _ _ => rfl, by omega, by omega⟩⟩

/-- Actual syscall induction needs no serialized-header equality at any point. -/
theorem effects {program : Pubkey} {vault recipient : CpiAccountInfo}
    {environment s t : SvmState} {fallback : VerifyCpiFullHandler} {amount : Nat}
    (geometry : InboundVmTrace.Geometry vault recipient)
    (installed : InboundSite.Installed program environment fallback s)
    (trace : InboundVmTrace.Trace program vault recipient s t amount) :
    InboundSite.Installed program environment fallback t ∧ Effect vault recipient s t amount := by
  induction trace with
  | nil => exact ⟨installed, ⟨rfl, fun _ _ => rfl, by omega, by omega⟩⟩
  | cons step _ ih =>
    obtain ⟨middleInstalled, first⟩ := step_effect geometry installed step
    obtain ⟨lastInstalled, last⟩ := ih middleInstalled
    exact ⟨lastInstalled, ⟨last.owner.trans first.owner,
      fun off inside => (last.data off inside).trans (first.data off inside),
      by have := first.debit; have := last.debit; omega,
      by have := first.credit; have := last.credit; omega⟩⟩

end VaultV1.Proofs.InboundContentTrace
