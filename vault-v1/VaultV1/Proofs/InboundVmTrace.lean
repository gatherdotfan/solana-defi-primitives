import VaultV1.Proofs.InboundSiteFrame

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.InboundVmTrace

/-! Repeated actual CPI calls in ONE enclosing VM, with one installed handler
and stable caller account addresses. This restricted trace contains withdrawal
calls and rejected syscalls. It does not model arbitrary intervening caller
instructions, fallback programs, or Agave final deserialization. Input geometry
and initial raw-header coherence remain explicit integration conditions. -/

structure Geometry (vault recipient : CpiAccountInfo) : Prop where
  immutable : InboundData.Geometry vault recipient
  recipientBound : recipient.lamportsPtr.toNat + 8 ≤ 2 ^ 64
  separate : ∀ k : Nat, k < 8 → InboundWriteback.OutsideAccountWrites recipient
    (vault.lamportsPtr + UInt64.ofNat k)

/-- The transition relation contains real runtime executions. It assumes no
balance delta, immutable post-state, signer flag or desired callee outcome. -/
inductive Step (program : Pubkey) (vault recipient : CpiAccountInfo) :
    SvmState → SvmState → Nat → Prop where
  | withdrawal {s t : SvmState} {ix infos count seeds groups : UInt64}
      {authority : CpiAccountInfo}
      (target : isProgInv program s.mem (InboundRuntime.invocation s ix infos count seeds groups))
      (length : (InboundRuntime.invocation s ix infos count seeds groups).dataLen = 9)
      (opcode : s.mem (InboundRuntime.invocation s ix infos count seeds groups).dataPtr = 1)
      (resolved : resolveCpiInfos s.mem (InboundRuntime.invocation s ix infos count seeds groups) =
        some [authority, vault, recipient])
      (run : sysInvokeSignedC ix infos count seeds groups s = .ok 0 t) :
      Step program vault recipient s t
        (s.readU64 ((InboundRuntime.invocation s ix infos count seeds groups).dataPtr + 1)).toNat
  | rejected {s t : SvmState} {ix infos count seeds groups code : UInt64}
      (run : sysInvokeSignedC ix infos count seeds groups s = .err code t) :
      Step program vault recipient s t 0

inductive Trace (program : Pubkey) (vault recipient : CpiAccountInfo) :
    SvmState → SvmState → Nat → Prop where
  | nil (s : SvmState) : Trace program vault recipient s s 0
  | cons {s m t : SvmState} {amount rest : Nat}
      (step : Step program vault recipient s m amount)
      (tail : Trace program vault recipient m t rest) :
      Trace program vault recipient s t (amount + rest)

structure Effect (vault recipient : CpiAccountInfo) (s t : SvmState) (amount : Nat) : Prop where
  owner : memReadPubkey t.mem vault.ownerPtr = memReadPubkey s.mem vault.ownerPtr
  header : memReadU64 t.mem (vault.lamportsPtr + 8) = memReadU64 s.mem (vault.lamportsPtr + 8)
  data : ∀ off : Nat, off < vault.dataLen.toNat →
    t.mem (vault.dataPtr + UInt64.ofNat off) = s.mem (vault.dataPtr + UInt64.ofNat off)
  debit : (t.readU64 vault.lamportsPtr).toNat + amount = (s.readU64 vault.lamportsPtr).toNat
  credit : (t.readU64 recipient.lamportsPtr).toNat = (s.readU64 recipient.lamportsPtr).toNat + amount

/-- One successful or rejected actual syscall preserves the same installed
handler and derives its complete tracked-account effect. -/
theorem step_effect {program : Pubkey} {vault recipient : CpiAccountInfo}
    {environment s t : SvmState} {fallback : VerifyCpiFullHandler} {amount : Nat}
    (geometry : Geometry vault recipient)
    (installed : InboundSite.Installed program environment fallback s)
    (header : memReadU64 s.mem (vault.lamportsPtr + 8) = vault.dataLen)
    (step : Step program vault recipient s t amount) :
    InboundSite.Installed program environment fallback t ∧ Effect vault recipient s t amount := by
  cases step with
  | withdrawal target length opcode resolved run =>
    obtain ⟨cs, post, marshaled, executed, _⟩ := InboundSite.success installed target length opcode run
    have unique := InboundNormalization.withdrawal_distinct marshaled resolved executed
    have frame := InboundSiteFrame.immutable installed target length opcode resolved geometry.immutable header run
    have balance := InboundSite.transfer installed target length opcode resolved unique
      geometry.immutable.lamportsBound geometry.recipientBound geometry.separate run
    exact ⟨InboundSite.preserved installed run,
      ⟨frame.1, frame.2.1.trans header.symm, frame.2.2, balance.1, balance.2.1⟩⟩
  | rejected run =>
    have unchanged := InboundRollback.syscall_error_state _ _ _ _ _ _ _ _ run
    subst t
    exact ⟨installed, ⟨rfl, rfl, fun _ _ => rfl, by omega, by omega⟩⟩

/-- Induction over real repeated syscalls: immutable state and exact cumulative
accounting. No Chain is reserialized between calls, and failures contribute zero. -/
theorem effects {program : Pubkey} {vault recipient : CpiAccountInfo}
    {environment s t : SvmState} {fallback : VerifyCpiFullHandler} {amount : Nat}
    (geometry : Geometry vault recipient)
    (installed : InboundSite.Installed program environment fallback s)
    (header : memReadU64 s.mem (vault.lamportsPtr + 8) = vault.dataLen)
    (trace : Trace program vault recipient s t amount) :
    InboundSite.Installed program environment fallback t ∧ Effect vault recipient s t amount := by
  induction trace with
  | nil => exact ⟨installed, ⟨rfl, rfl, fun _ _ => rfl, by omega, by omega⟩⟩
  | cons step tail ih =>
    obtain ⟨middleInstalled, first⟩ := step_effect geometry installed header step
    obtain ⟨lastInstalled, last⟩ := ih middleInstalled (first.header.trans header)
    exact ⟨lastInstalled, ⟨last.owner.trans first.owner, last.header.trans first.header,
      fun off inside => (last.data off inside).trans (first.data off inside),
      by have := first.debit; have := last.debit; omega,
      by have := first.credit; have := last.credit; omega⟩⟩

/-- The actual runtime preserves the transaction-authenticated privilege table
across every syscall in this trace, including rejected calls. -/
theorem caller_slots {program : Pubkey} {vault recipient : CpiAccountInfo}
    {s t : SvmState} {amount : Nat}
    (trace : Trace program vault recipient s t amount) :
    t.callerSlotPrivileges = s.callerSlotPrivileges := by
  induction trace with
  | nil => rfl
  | cons step _ ih =>
    apply ih.trans
    cases step with
    | withdrawal _ _ _ _ run => exact InboundSite.caller_slots_preserved run
    | rejected run => rw [InboundRollback.syscall_error_state _ _ _ _ _ _ _ _ run]

/-- Byte immutability transports every complete stored public key to the
original trace input; it is not limited to the currently authorized key. -/
theorem stored_key {vault recipient : CpiAccountInfo} {s t : SvmState} {amount : Nat}
    (effect : Effect vault recipient s t amount) (off : UInt64)
    (fits : off.toNat + 32 ≤ vault.dataLen.toNat) :
    memReadPubkey t.mem (vault.dataPtr + off) = memReadPubkey s.mem (vault.dataPtr + off) := by
  apply InboundCommit.key_agree
  intro k hk
  have address : vault.dataPtr + off + UInt64.ofNat k =
      vault.dataPtr + UInt64.ofNat (off.toNat + k) := by
    rw [UInt64.ofNat_add, UInt64.ofNat_toNat, UInt64.add_assoc]
  rw [address]
  exact effect.data (off.toNat + k) (by omega)

end VaultV1.Proofs.InboundVmTrace
