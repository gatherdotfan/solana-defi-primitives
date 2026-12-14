import VaultV1.Proofs.InboundRuntime

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.InboundRollback

/-- Every rejected actual CPI returns the exact pre-call state, including all
account bytes. This includes decoding, admission, callee and writeback guards.
The caller may catch the error; this call itself has no persistent effects. -/
theorem syscall_error_state
    (ix infos count seeds groups : UInt64) (before after : SvmState) (code : UInt64)
    (run : sysInvokeSignedC ix infos count seeds groups before = .err code after) :
    after = before := by
  unfold sysInvokeSignedC at run
  split at run
  · cases run; rfl
  · dsimp only at run
    split at run
    · cases run; rfl
    · split at run
      · cases run; rfl
      · split at run
        · cases run; rfl
        · split at run
          · cases run; rfl
          · split at run
            · cases run; rfl
            · split at run
              · cases run; rfl
              · cases run

/-- Failed inbound Vault calls preserve every caller-memory byte regardless of
whether their error is caught or causes the enclosing transaction to roll back. -/
theorem linked_error_memory
    {caller after : SvmState} {program : Pubkey} {ix infos count seeds groups code : UInt64}
    (run : sysInvokeSignedC ix infos count seeds groups (InboundRuntime.linked caller program) =
      .err code after) : after.mem = caller.mem := by
  rw [syscall_error_state ix infos count seeds groups _ after code run]
  rfl

end VaultV1.Proofs.InboundRollback
