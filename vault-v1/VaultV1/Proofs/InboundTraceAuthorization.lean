import VaultV1.Proofs.InboundContentTrace
import VaultV1.Proofs.InboundSiteAuthorization

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.InboundTraceAuthorization

/-- Runtime account-identity provenance for successful calls; signature status
is deliberately absent and will be derived from the runtime privilege table. -/
inductive StepBound {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {caller : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas signers ix caller n)
    {program : Pubkey} {vault recipient : CpiAccountInfo} :
    {s t : SvmState} → {amount : Nat} →
      InboundVmTrace.Step program vault recipient s t amount → Prop where
  | withdrawal {s t : SvmState} {ix infos count seeds groups : UInt64} {authority : CpiAccountInfo}
      {target length opcode resolved run}
      (i : Fin n) (nondup : b.nonDup i = true)
      (pointer : authority.lamportsPtr = b.slotPtr i.val + ABI.accLamportsOffset)
      (key : memReadPubkey s.mem authority.keyPtr = b.key i) :
      StepBound b (InboundVmTrace.Step.withdrawal (s := s) (t := t) (ix := ix)
        (infos := infos) (count := count) (seeds := seeds) (groups := groups)
        (authority := authority) target length opcode resolved run)
  | rejected {s t : SvmState} {ix infos count seeds groups code : UInt64} {run} :
      StepBound b (InboundVmTrace.Step.rejected (s := s) (t := t) (ix := ix)
        (infos := infos) (count := count) (seeds := seeds) (groups := groups) (code := code) run)

inductive Bound {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {caller : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas signers ix caller n)
    {program : Pubkey} {vault recipient : CpiAccountInfo} :
    {s t : SvmState} → {amount : Nat} →
      InboundVmTrace.Trace program vault recipient s t amount → Prop where
  | nil (s : SvmState) : Bound b (.nil s)
  | cons {s m t : SvmState} {amount rest : Nat}
      {step : InboundVmTrace.Step program vault recipient s m amount}
      {tail : InboundVmTrace.Trace program vault recipient m t rest}
      (first : StepBound b step) (following : Bound b tail) : Bound b (.cons step tail)

private theorem stored_key {vault recipient : CpiAccountInfo} {s t : SvmState} {amount : Nat}
    (effect : InboundContentTrace.Effect vault recipient s t amount)
    (off : UInt64) (fits : off.toNat + 32 ≤ vault.dataLen.toNat) :
    memReadPubkey t.mem (vault.dataPtr + off) = memReadPubkey s.mem (vault.dataPtr + off) := by
  apply InboundCommit.key_agree
  intro k hk
  have address : vault.dataPtr + off + UInt64.ofNat k =
      vault.dataPtr + UInt64.ofNat (off.toNat + k) := by
    rw [UInt64.ofNat_add, UInt64.ofNat_toNat, UInt64.add_assoc]
  rw [address]
  exact effect.data (off.toNat + k) (by omega)

/-- Any positive debit in the complete actual VM trace requires a transaction
signature from an original stored key. No caller raw-header coherence is used. -/
theorem authorized
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {caller program : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas signers ix caller n)
    {vault recipient : CpiAccountInfo} {s t environment : SvmState}
    {fallback : VerifyCpiFullHandler} {amount : Nat}
    (geometry : InboundVmTrace.Geometry vault recipient)
    (installed : InboundSite.Installed program environment fallback s)
    (length : vault.dataLen = 144)
    (privileges : s.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (ordinary : ∀ off, off = keyAOff ∨ off = keyBOff ∨ off = keyCOff →
      ¬ ConcreteIsOffCurvePda (memReadPubkey s.mem (vault.dataPtr + off)))
    (trace : InboundVmTrace.Trace program vault recipient s t amount)
    (binding : Bound b trace) :
    0 < amount → ∃ key ∈ signers,
      memReadPubkey s.mem (vault.dataPtr + keyAOff) = key ∨
      memReadPubkey s.mem (vault.dataPtr + keyBOff) = key ∨
      memReadPubkey s.mem (vault.dataPtr + keyCOff) = key := by
  induction binding with
  | nil => omega
  | @cons s m t first rest step tail stepBinding tailBinding ih =>
    intro positive
    by_cases debit : 0 < first
    · cases stepBinding with
      | @withdrawal ix infos count seeds groups authority target len opcode resolved run i nondup pointer key =>
        have bound : vault.dataPtr.toNat + 144 ≤ 2 ^ 64 := by
          have bound := geometry.immutable.dataBound
          rwa [length] at bound
        obtain ⟨signed,member,_⟩ := InboundSiteAuthorization.original_signer b i nondup
          installed privileges pointer key ordinary target len opcode resolved bound run
        exact ⟨b.key i,signed,member⟩
      | rejected => omega
    · obtain ⟨middleInstalled,effect⟩ := InboundContentTrace.step_effect geometry installed step
      have same (off : UInt64) (fits : off.toNat + 32 ≤ 144) :=
        stored_key effect off (by rw [length]; exact fits)
      have middleOrdinary : ∀ off, off = keyAOff ∨ off = keyBOff ∨ off = keyCOff →
          ¬ ConcreteIsOffCurvePda (memReadPubkey m.mem (vault.dataPtr + off)) := by
        intro off selected
        have fits : off.toNat + 32 ≤ 144 := by
          rcases selected with rfl | rfl | rfl <;> decide
        rw [same off fits]
        exact ordinary off selected
      have slots : m.callerSlotPrivileges = s.callerSlotPrivileges :=
        InboundVmTrace.caller_slots (.cons step (.nil m))
      obtain ⟨key,signed,member⟩ := ih middleInstalled (slots.trans privileges)
        middleOrdinary (by omega)
      refine ⟨key,signed,?_⟩
      simpa only [same keyAOff (by decide), same keyBOff (by decide),
        same keyCOff (by decide)] using member

/-- A trace with no original transaction signer has no successful debit. -/
theorem no_original_signer_no_debit
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {caller program : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas signers ix caller n)
    {vault recipient : CpiAccountInfo} {s t environment : SvmState}
    {fallback : VerifyCpiFullHandler} {amount : Nat}
    (geometry : InboundVmTrace.Geometry vault recipient)
    (installed : InboundSite.Installed program environment fallback s)
    (length : vault.dataLen = 144)
    (privileges : s.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (ordinary : ∀ off, off = keyAOff ∨ off = keyBOff ∨ off = keyCOff →
      ¬ ConcreteIsOffCurvePda (memReadPubkey s.mem (vault.dataPtr + off)))
    (trace : InboundVmTrace.Trace program vault recipient s t amount)
    (binding : Bound b trace)
    (absent : ∀ key ∈ signers, ¬ (memReadPubkey s.mem (vault.dataPtr + keyAOff) = key ∨
      memReadPubkey s.mem (vault.dataPtr + keyBOff) = key ∨
      memReadPubkey s.mem (vault.dataPtr + keyCOff) = key)) : amount = 0 := by
  by_cases zero : amount = 0
  · exact zero
  · obtain ⟨key,signed,member⟩ := authorized b geometry installed length privileges ordinary trace binding (by omega)
    exact False.elim (absent key signed member)

end VaultV1.Proofs.InboundTraceAuthorization
