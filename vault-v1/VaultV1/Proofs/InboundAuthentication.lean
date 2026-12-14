import VaultV1.Proofs.InboundRuntime
import LeanSVM.Verify.TypedCpiExt

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.InboundAuthentication

/-! Caller authentication comes from the actual transaction serializer's pinned
slot table, not a supplied true signer flag. Account identity at the call site
is an explicit read-only header provenance condition; arbitrary external caller
programs and their memory-safety histories are not verified here. -/

/-- The serialized privilege table and an authenticated caller slot construct
the exact signer-membership mapping. This does not assume the account signed. -/
theorem caller_mapping
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {callerProgram : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas signers ix callerProgram n)
    (i : Fin n) (nondup : b.nonDup i = true)
    {caller : SvmState} {info : CpiAccountInfo}
    (privileges : caller.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (pointer : info.lamportsPtr = b.slotPtr i.val + ABI.accLamportsOffset)
    (key : memReadPubkey caller.mem info.keyPtr = b.key i) :
    caller.callerSlotPrivileges info.lamportsPtr =
      some (decide (memReadPubkey caller.mem info.keyPtr ∈ signers), metaIsWritable metas (b.key i)) := by
  rw [privileges, pointer, b.bundle_callerSlotPrivileges_at nondup, key]

/-- An actual successful linked Vault syscall inherits an ordinary authority's
transaction signature from that caller's serialized slot table. The callee run
and its signer validation are derived from the syscall, not premises. -/
theorem syscall_transaction_signer
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {outerIx : ByteArray} {callerProgram program : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas signers outerIx callerProgram n)
    (i : Fin n) (nondup : b.nonDup i = true)
    {caller after : SvmState} {authority : CpiAccountInfo} {rest : List CpiAccountInfo}
    {ix infos count seeds groups : UInt64}
    (privileges : caller.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (pointer : authority.lamportsPtr = b.slotPtr i.val + ABI.accLamportsOffset)
    (key : memReadPubkey caller.mem authority.keyPtr = b.key i)
    (ordinary : ¬ ConcreteIsOffCurvePda (b.key i))
    (target : isProgInv program caller.mem (InboundRuntime.invocation caller ix infos count seeds groups))
    (length : (InboundRuntime.invocation caller ix infos count seeds groups).dataLen = 9)
    (opcode : caller.mem (InboundRuntime.invocation caller ix infos count seeds groups).dataPtr = 1)
    (resolved : resolveCpiInfos caller.mem (InboundRuntime.invocation caller ix infos count seeds groups) =
      some (authority :: rest))
    (run : sysInvokeSignedC ix infos count seeds groups (InboundRuntime.linked caller program) = .ok 0 after) :
    b.key i ∈ signers := by
  obtain ⟨cs, post, marshaled, executed, _⟩ := InboundRuntime.syscall_success target length opcode run
  have layout := marshalCpiCalleeState_valid_input marshaled
  have layout' : ValidSerializedInput (mkCalleeState caller cs) ACC_MEM_LO
      (cpiCalleeAccSpecs caller.mem (InboundRuntime.invocation caller ix infos count seeds groups))
      (InboundRuntime.invocation caller ix infos count seeds groups).dataLen :=
    ⟨layout.aboveAccLo, layout.noWrap, layout.lenLt64, layout.numAccsEq, layout.slotsValid, layout.ixLenEq⟩
  have stack := (marshalCpiCalleeState_fields marshaled).2.2.1
  obtain ⟨_, _, _, conditions, _⟩ := Withdrawal.successful layout'
    (by change 448 < cs.stackSp.toNat; rw [stack]; decide)
    (by change cs.stackSp.toNat < ACC_MEM_LO.toNat; rw [stack]; decide)
    (by change cs.stackSp.toNat % 8 = 0; rw [stack]; decide) executed
  obtain ⟨_, _, _, signed, _⟩ := conditions
  have pinned := caller_mapping b i nondup privileges pointer key
  have ordinaryKey : ¬ ConcreteIsOffCurvePda (memReadPubkey caller.mem authority.keyPtr) := by
    rw [key]
    exact ordinary
  have actual := InboundSigner.marshaled_ordinary_transaction_signer
    (program := program) (mem := caller.mem)
    (inv := InboundRuntime.invocation caller ix infos count seeds groups) (cs := cs)
    (transactionSigners := signers) (writable := metaIsWritable metas (b.key i))
    marshaled resolved ordinaryKey pinned signed
  rwa [key] at actual

end VaultV1.Proofs.InboundAuthentication
