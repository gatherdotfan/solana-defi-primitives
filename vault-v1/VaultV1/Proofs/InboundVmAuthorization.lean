import VaultV1.Proofs.InboundVmTrace
import VaultV1.Proofs.InboundSiteAuthorization

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.InboundVmAuthorization

/-- After any actual same-VM trace prefix, another successful withdrawal still
requires an original stored transaction signer and the original stored
recipient. The authenticated slot table is transported by the runtime; original
Vault keys are transported by proved immutable writeback. Caller account-key
identity is an explicit integration boundary, not a mutable signer-bit premise. -/
theorem after_trace
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {outerIx : ByteArray} {callerProgram program : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas signers outerIx callerProgram n)
    (ai ri : Fin n) (nondup : b.nonDup ai = true)
    {s m t environment : SvmState} {fallback : VerifyCpiFullHandler}
    {authority vault recipient : CpiAccountInfo} {total : Nat}
    {ix infos count seeds groups : UInt64}
    (installed : InboundSite.Installed program environment fallback s)
    (geometry : InboundVmTrace.Geometry vault recipient)
    (header : memReadU64 s.mem (vault.lamportsPtr + 8) = vault.dataLen)
    (vaultLength : vault.dataLen = 144)
    (privileges : s.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (ordinary : ∀ off, off = keyAOff ∨ off = keyBOff ∨ off = keyCOff →
      ¬ ConcreteIsOffCurvePda (memReadPubkey s.mem (vault.dataPtr + off)))
    (trace : InboundVmTrace.Trace program vault recipient s m total)
    (authorityPointer : authority.lamportsPtr = b.slotPtr ai.val + ABI.accLamportsOffset)
    (authorityKey : memReadPubkey m.mem authority.keyPtr = b.key ai)
    (recipientKey : memReadPubkey m.mem recipient.keyPtr = b.key ri)
    (target : isProgInv program m.mem (InboundRuntime.invocation m ix infos count seeds groups))
    (length : (InboundRuntime.invocation m ix infos count seeds groups).dataLen = 9)
    (opcode : m.mem (InboundRuntime.invocation m ix infos count seeds groups).dataPtr = 1)
    (resolved : resolveCpiInfos m.mem (InboundRuntime.invocation m ix infos count seeds groups) =
      some [authority, vault, recipient])
    (run : sysInvokeSignedC ix infos count seeds groups m = .ok 0 t) :
    b.key ai ∈ signers ∧
      (memReadPubkey s.mem (vault.dataPtr + keyAOff) = b.key ai ∨
        memReadPubkey s.mem (vault.dataPtr + keyBOff) = b.key ai ∨
        memReadPubkey s.mem (vault.dataPtr + keyCOff) = b.key ai) ∧
      memReadPubkey s.mem (vault.dataPtr + ownerOff) = b.key ri := by
  obtain ⟨middleInstalled, effect⟩ := InboundVmTrace.effects geometry installed header trace
  have same (off : UInt64) (fits : off.toNat + 32 ≤ 144) :
      memReadPubkey m.mem (vault.dataPtr + off) = memReadPubkey s.mem (vault.dataPtr + off) :=
    InboundVmTrace.stored_key effect off (by rw [vaultLength]; exact fits)
  have middleOrdinary : ∀ off, off = keyAOff ∨ off = keyBOff ∨ off = keyCOff →
      ¬ ConcreteIsOffCurvePda (memReadPubkey m.mem (vault.dataPtr + off)) := by
    intro off selected
    have fits : off.toNat + 32 ≤ 144 := by
      rcases selected with a | b | c
      · subst off; decide
      · subst off; decide
      · subst off; decide
    rw [same off fits]
    exact ordinary off selected
  have bounds : vault.dataPtr.toNat + 144 ≤ 2 ^ 64 := by
    have bound := geometry.immutable.dataBound
    rw [vaultLength] at bound
    exact bound
  obtain ⟨signed, member, destination⟩ := InboundSiteAuthorization.original_signer b ai nondup
    middleInstalled ((InboundVmTrace.caller_slots trace).trans privileges)
    authorityPointer authorityKey middleOrdinary target length opcode resolved bounds run
  rw [same keyAOff (by decide), same keyBOff (by decide), same keyCOff (by decide)] at member
  rw [same ownerOff (by decide), recipientKey] at destination
  exact ⟨signed, member, destination⟩

end VaultV1.Proofs.InboundVmAuthorization
