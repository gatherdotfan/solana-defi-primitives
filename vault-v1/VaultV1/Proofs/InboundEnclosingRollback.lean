import VaultV1.Proofs.InboundRuntime

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.InboundEnclosingRollback

/-- Install the actual Vault-linked CPI handler once at enclosing entry. The
caller code remains arbitrary and is executed by the SDK transaction wrapper. -/
def linkedCaller (program : Pubkey) (caller : Ptr → SolanaM Unit) : Ptr → SolanaM Unit :=
  fun input s => caller input (InboundRuntime.linked s program)

/-- An actual enclosing failure discards every account mutation, including
successful earlier CPIs and arbitrary continuation writes. No memory-frame,
protected-input-data, callee-success or raw-header premise is needed. -/
theorem failure
    {c : Chain} {program callerProgram : Pubkey} {caller : Ptr → SolanaM Unit}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {code : UInt64} {post : SvmState}
    (run : caller ACC_MEM_LO
      (InboundRuntime.linked (serializeTx c metas signers ix callerProgram) program) = .err code post) :
    executeChainTxn c callerProgram (linkedCaller program caller) metas signers ix = c := by
  unfold executeChainTxn linkedCaller
  dsimp only
  rw [run]

/-- Successful enclosing execution commits once from the original transaction
layout; it never reserializes the caller between CPIs. -/
theorem success
    {c : Chain} {program callerProgram : Pubkey} {caller : Ptr → SolanaM Unit}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {post : SvmState}
    (run : caller ACC_MEM_LO
      (InboundRuntime.linked (serializeTx c metas signers ix callerProgram) program) = .ok () post) :
    executeChainTxn c callerProgram (linkedCaller program caller) metas signers ix =
      commitTx c metas signers post := by
  unfold executeChainTxn linkedCaller
  dsimp only
  rw [run]

/-- Even a successful arbitrary prefix followed by an actual failing caller
continuation rolls the entire enclosing transaction back, not just its last CPI. -/
theorem continuation_failure
    {c : Chain} {program callerProgram : Pubkey} {before after : Ptr → SolanaM Unit}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {middle post : SvmState} {code : UInt64}
    (ranBefore : before ACC_MEM_LO
      (InboundRuntime.linked (serializeTx c metas signers ix callerProgram) program) = .ok () middle)
    (ranAfter : after ACC_MEM_LO middle = .err code post) :
    executeChainTxn c callerProgram
      (linkedCaller program (fun input => do before input; after input)) metas signers ix = c := by
  apply failure (code := code) (post := post)
  change SolanaM.bind (before ACC_MEM_LO) (fun _ => after ACC_MEM_LO)
    (InboundRuntime.linked (serializeTx c metas signers ix callerProgram) program) = .err code post
  rw [SolanaM.bind, ranBefore]
  exact ranAfter

end VaultV1.Proofs.InboundEnclosingRollback
