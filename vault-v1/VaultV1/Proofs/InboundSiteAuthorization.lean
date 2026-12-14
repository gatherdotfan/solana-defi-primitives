import VaultV1.Proofs.InboundSiteFrame
import VaultV1.Proofs.InboundAuthorization

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.InboundSiteAuthorization

/-- A real call through a fixed installed handler inherits an ordinary signer
from the original transaction serializer's pinned privilege table. -/
theorem transaction_signer
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {outerIx : ByteArray} {callerProgram program : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas signers outerIx callerProgram n)
    (i : Fin n) (nondup : b.nonDup i = true)
    {s t environment : SvmState} {fallback : VerifyCpiFullHandler}
    {authority : CpiAccountInfo} {rest : List CpiAccountInfo}
    {ix infos count seeds groups : UInt64}
    (installed : InboundSite.Installed program environment fallback s)
    (privileges : s.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (pointer : authority.lamportsPtr = b.slotPtr i.val + ABI.accLamportsOffset)
    (key : memReadPubkey s.mem authority.keyPtr = b.key i)
    (ordinary : ¬ ConcreteIsOffCurvePda (b.key i))
    (target : isProgInv program s.mem (InboundRuntime.invocation s ix infos count seeds groups))
    (length : (InboundRuntime.invocation s ix infos count seeds groups).dataLen = 9)
    (opcode : s.mem (InboundRuntime.invocation s ix infos count seeds groups).dataPtr = 1)
    (resolved : resolveCpiInfos s.mem (InboundRuntime.invocation s ix infos count seeds groups) =
      some (authority :: rest))
    (run : sysInvokeSignedC ix infos count seeds groups s = .ok 0 t) :
    b.key i ∈ signers := by
  obtain ⟨cs, post, marshaled, executed, _⟩ := InboundSite.success installed target length opcode run
  have layout := marshalCpiCalleeState_valid_input marshaled
  have layout' : ValidSerializedInput (mkCalleeState environment cs) ACC_MEM_LO
      (cpiCalleeAccSpecs s.mem (InboundRuntime.invocation s ix infos count seeds groups))
      (InboundRuntime.invocation s ix infos count seeds groups).dataLen :=
    ⟨layout.aboveAccLo, layout.noWrap, layout.lenLt64, layout.numAccsEq, layout.slotsValid, layout.ixLenEq⟩
  have stack := (marshalCpiCalleeState_fields marshaled).2.2.1
  obtain ⟨_, _, _, conditions, _⟩ := Withdrawal.successful layout'
    (by change 448 < cs.stackSp.toNat; rw [stack]; decide)
    (by change cs.stackSp.toNat < ACC_MEM_LO.toNat; rw [stack]; decide)
    (by change cs.stackSp.toNat % 8 = 0; rw [stack]; decide) executed
  obtain ⟨_, _, _, signed, _⟩ := conditions
  have pinned := InboundAuthentication.caller_mapping b i nondup privileges pointer key
  have ordinaryKey : ¬ ConcreteIsOffCurvePda (memReadPubkey s.mem authority.keyPtr) := by
    rw [key]; exact ordinary
  have actual := InboundSigner.marshaled_ordinary_transaction_signer
    (program := program) (mem := s.mem)
    (inv := InboundRuntime.invocation s ix infos count seeds groups) (cs := cs)
    (transactionSigners := signers) (writable := metaIsWritable metas (b.key i))
    marshaled resolved ordinaryKey pinned signed
  rwa [key] at actual

/-- Original-key membership and fixed destination are derived from actual callee
execution and the real caller Vault bytes, including inherited transaction
signature authentication. No successful signer check is assumed. -/
theorem original_signer
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {outerIx : ByteArray} {callerProgram program : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas signers outerIx callerProgram n)
    (i : Fin n) (nondup : b.nonDup i = true)
    {s t environment : SvmState} {fallback : VerifyCpiFullHandler}
    {authority vault recipient : CpiAccountInfo} {ix infos count seeds groups : UInt64}
    (installed : InboundSite.Installed program environment fallback s)
    (privileges : s.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (pointer : authority.lamportsPtr = b.slotPtr i.val + ABI.accLamportsOffset)
    (key : memReadPubkey s.mem authority.keyPtr = b.key i)
    (ordinary : ∀ off, off = keyAOff ∨ off = keyBOff ∨ off = keyCOff →
      ¬ ConcreteIsOffCurvePda (memReadPubkey s.mem (vault.dataPtr + off)))
    (target : isProgInv program s.mem (InboundRuntime.invocation s ix infos count seeds groups))
    (length : (InboundRuntime.invocation s ix infos count seeds groups).dataLen = 9)
    (opcode : s.mem (InboundRuntime.invocation s ix infos count seeds groups).dataPtr = 1)
    (resolved : resolveCpiInfos s.mem (InboundRuntime.invocation s ix infos count seeds groups) =
      some [authority, vault, recipient])
    (dataBound : vault.dataPtr.toNat + 144 ≤ 2 ^ 64)
    (run : sysInvokeSignedC ix infos count seeds groups s = .ok 0 t) :
    b.key i ∈ signers ∧
      (memReadPubkey s.mem (vault.dataPtr + keyAOff) = b.key i ∨
        memReadPubkey s.mem (vault.dataPtr + keyBOff) = b.key i ∨
        memReadPubkey s.mem (vault.dataPtr + keyCOff) = b.key i) ∧
      memReadPubkey s.mem (vault.dataPtr + ownerOff) = memReadPubkey s.mem recipient.keyPtr := by
  obtain ⟨cs, post, marshaled, executed, _⟩ := InboundSite.success installed target length opcode run
  have unique := InboundNormalization.withdrawal_distinct marshaled resolved executed
  obtain ⟨member, destination⟩ := InboundAuthorization.caller_bindings marshaled resolved unique dataBound executed
  rw [key] at member
  have ordinaryAuthority : ¬ ConcreteIsOffCurvePda (b.key i) := by
    rcases member with a | b | c
    · rw [← a]; exact ordinary keyAOff (Or.inl rfl)
    · rw [← b]; exact ordinary keyBOff (Or.inr (Or.inl rfl))
    · rw [← c]; exact ordinary keyCOff (Or.inr (Or.inr rfl))
  exact ⟨transaction_signer b i nondup installed privileges pointer key ordinaryAuthority
    target length opcode resolved run, member, destination⟩

end VaultV1.Proofs.InboundSiteAuthorization
