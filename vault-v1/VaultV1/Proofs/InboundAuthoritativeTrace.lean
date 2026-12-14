import VaultV1.Proofs.InboundAuthoritative

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.InboundAuthoritativeTrace

/-! Lift actual repeated VM calls to authoritative callee account records.
The post-account in each successful edge is read from the real executed callee,
not supplied as an immutable record or desired balance delta. -/

inductive Step (program : Pubkey) (environment : SvmState) (vault recipient : CpiAccountInfo) :
    SvmState → ChainAcct → SvmState → ChainAcct → Nat → Prop where
  | withdrawal {s t cs post : SvmState} {a : ChainAcct}
      {ix infos count seeds groups : UInt64} {authority : CpiAccountInfo}
      (target : isProgInv program s.mem (InboundRuntime.invocation s ix infos count seeds groups))
      (length : (InboundRuntime.invocation s ix infos count seeds groups).dataLen = 9)
      (opcode : s.mem (InboundRuntime.invocation s ix infos count seeds groups).dataPtr = 1)
      (resolved : resolveCpiInfos s.mem (InboundRuntime.invocation s ix infos count seeds groups) =
        some [authority, vault, recipient])
      (run : sysInvokeSignedC ix infos count seeds groups s = .ok 0 t)
      (marshaled : marshalCpiCalleeState program s.mem
        (InboundRuntime.invocation s ix infos count seeds groups) = some cs)
      (executed : withdraw ACC_MEM_LO (mkCalleeState environment cs) = .ok () post) :
      Step program environment vault recipient s a t
        (readChainAcctFromSlot post a.key
          (accPtr ACC_MEM_LO (cpiCalleeAccSpecs s.mem (InboundRuntime.invocation s ix infos count seeds groups)) 1)
          a.executable)
        (s.readU64 ((InboundRuntime.invocation s ix infos count seeds groups).dataPtr + 1)).toNat
  | rejected {s t : SvmState} {a : ChainAcct} {ix infos count seeds groups code : UInt64}
      (run : sysInvokeSignedC ix infos count seeds groups s = .err code t) :
      Step program environment vault recipient s a t a 0

inductive Trace (program : Pubkey) (environment : SvmState) (vault recipient : CpiAccountInfo) :
    SvmState → ChainAcct → SvmState → ChainAcct → Nat → Prop where
  | nil (s : SvmState) (a : ChainAcct) : Trace program environment vault recipient s a s a 0
  | cons {s m t : SvmState} {a b d : ChainAcct} {amount rest : Nat}
      (step : Step program environment vault recipient s a m b amount)
      (tail : Trace program environment vault recipient m b t d rest) :
      Trace program environment vault recipient s a t d (amount + rest)

/-- Construct the authoritative edge from actual VM execution and original
account content. Runtime rejection keeps the original authoritative account. -/
theorem step_lift {program : Pubkey} {vault recipient : CpiAccountInfo}
    {environment s t : SvmState} {fallback : VerifyCpiFullHandler} {amount : Nat} {a : ChainAcct}
    (geometry : InboundVmTrace.Geometry vault recipient)
    (installed : InboundSite.Installed program environment fallback s)
    (input : InboundAuthoritative.Input a s vault)
    (balance : s.readU64 vault.lamportsPtr = a.lamports)
    (step : InboundVmTrace.Step program vault recipient s t amount) :
    Step program environment vault recipient s a t { a with lamports := t.readU64 vault.lamportsPtr } amount ∧
      InboundAuthoritative.Input { a with lamports := t.readU64 vault.lamportsPtr } t vault ∧
      InboundSite.Installed program environment fallback t := by
  cases step with
  | withdrawal target length opcode resolved run =>
    obtain ⟨cs, post, marshaled, executed, record⟩ :=
      InboundAuthoritative.syscall_record input installed target length opcode resolved geometry run
    have actual := Step.withdrawal (a := a) target length opcode resolved run marshaled executed
    rw [record] at actual
    have frame := InboundContent.actual installed target length opcode resolved geometry.immutable run
    exact ⟨actual, ⟨frame.1.trans input.owner, input.length,
      fun off inside => (frame.2 off (by rwa [input.length])).trans (input.data off inside)⟩,
      InboundSite.preserved installed run⟩
  | rejected run =>
    have unchanged := InboundRollback.syscall_error_state _ _ _ _ _ _ _ _ run
    subst t
    have same : { a with lamports := s.readU64 vault.lamportsPtr } = a := by rw [balance]
    rw [same]
    exact ⟨.rejected run, input, installed⟩

/-- Every actual same-VM trace constructs a trace of actual callee account
readbacks. No initial, intermediate or final raw-header equality is assumed. -/
theorem lift {program : Pubkey} {vault recipient : CpiAccountInfo}
    {environment s t : SvmState} {fallback : VerifyCpiFullHandler} {amount : Nat} {a : ChainAcct}
    (geometry : InboundVmTrace.Geometry vault recipient)
    (installed : InboundSite.Installed program environment fallback s)
    (input : InboundAuthoritative.Input a s vault)
    (balance : s.readU64 vault.lamportsPtr = a.lamports)
    (trace : InboundVmTrace.Trace program vault recipient s t amount) :
    Trace program environment vault recipient s a t { a with lamports := t.readU64 vault.lamportsPtr } amount := by
  induction trace generalizing a with
  | nil start =>
    have same : { a with lamports := start.readU64 vault.lamportsPtr } = a := by rw [balance]
    rw [same]
    exact .nil _ _
  | cons step _ ih =>
    obtain ⟨actual, middleInput, middleInstalled⟩ := step_lift geometry installed input balance step
    exact .cons actual (ih middleInstalled middleInput rfl)

end VaultV1.Proofs.InboundAuthoritativeTrace
