import VaultV1.Proofs.InboundSigner
import VaultV1.Proofs.Dispatch
import LeanSVM.Verify.CpiChainStepAuto

open LeanSVM LeanSVM.Verify

namespace VaultV1.Proofs.InboundCpi

/-- The SDK's existing high-level chain composition engine is specifically for
PDA-authorized callees. It cannot admit this Vault's ordinary-key authority:
using it unchanged would make the claimed inbound theorem vacuous. -/
theorem pda_chain_contract_excludes_ordinary
    (contract : CpiChainStepAuto.CalleeContract) (caller : Pubkey)
    (mem : Ptr → UInt8) (inv : CpiInvocation)
    (ordinary : ¬ ConcreteIsOffCurvePda contract.authority) :
    ¬ contract.Admitted caller mem inv := by
  rintro ⟨_, _, ⟨_, info, _, _, key, _, _, seeds⟩, _⟩
  have curve := cpiSignedBySeeds_implies_offCurve seeds
  change memReadPubkey mem info.keyPtr = contract.authority at key
  rw [key] at curve
  exact ordinary curve

/-- Unfolding equation for the pinned SDK implementation. This is definitionally
checked against the actual handler below; it introduces no execution axiom. -/
private def linkedResult (program : Pubkey) (entry : SolanaM UInt64)
    (prepare : SvmState → SvmState) (fallback : VerifyCpiFullHandler)
    (mem : Ptr → UInt8) (inv : CpiInvocation) :
    (UInt64 × (Ptr → UInt8)) × Option (List UInt8 × List UInt8) :=
  if isProgInvBool program mem inv then
    let rejected := ((1, mem), none)
    if !cpiMetasResolveOk mem inv then rejected
    else match marshalCpiCalleeState program mem inv with
    | none => rejected
    | some cs =>
      let cs0 := { cs with
        cpiBaselineMem := some cs.mem
        cpiBaselineSlots := cpiBaselineSlotsOf (cpiCalleeAccSpecs mem inv) }
      match entry (prepare cs0) with
      | .ok rc post =>
        if rc == 0 && cpiDirectDiffValid (post.cpiBaselineMem.getD cs0.mem) post.mem
          (pubkeyToBytes program) cs0.cpiBaselineSlots then
          ((0, commitCpiCalleeWritable mem inv post),
            if post.returnData.isEmpty then none else some (post.returnDataProgramId, post.returnData))
        else rejected
      | .err _ _ => rejected
  else fallback mem inv

private theorem reflected_full (program : Pubkey) (entry : SolanaM UInt64) (caller : SvmState)
    (fallback : VerifyCpiFullHandler) (mem : Ptr → UInt8) (inv : CpiInvocation) :
    calleeLinkedCpiFullHandler program entry caller fallback mem inv =
      linkedResult program entry (mkCalleeState caller) fallback mem inv := rfl

private theorem reflected_legacy (program : Pubkey) (entry : SolanaM UInt64)
    (fallback : VerifyCpiHandler) (mem : Ptr → UInt8) (inv : CpiInvocation) :
    calleeLinkedCpiHandler program entry fallback mem inv =
      (linkedResult program entry id (fun m i => (fallback m i, none)) mem inv).1 := rfl

/-- Exact reduction of the full linked handler's memory/status projection to
the SDK's legacy handler with explicit caller-sysvar preparation. This retains
the real marshaler, direct-diff guard and writable writeback implementation. -/
theorem full_handler_memory (program : Pubkey) (entry : SolanaM UInt64) (caller : SvmState)
    (fallback : VerifyCpiFullHandler) (mem : Ptr → UInt8) (inv : CpiInvocation) :
    (calleeLinkedCpiFullHandler program entry caller fallback mem inv).1 =
      calleeLinkedCpiHandler program (fun cs => entry (mkCalleeState caller cs))
        (fun m i => (fallback m i).1) mem inv := by
  change (linkedResult program entry (mkCalleeState caller) fallback mem inv).1 =
    (linkedResult program (fun cs => entry (mkCalleeState caller cs)) id
      (fun m i => ((fallback m i).1, none)) mem inv).1
  unfold linkedResult
  cases target : isProgInvBool program mem inv <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  all_goals rfl

/-- Successful actual full-handler execution yields the actual Vault entrypoint
run and exact proposed caller-memory writeback, with Clock/Rent inherited. -/
theorem full_vault_success {program : Pubkey} {caller : SvmState}
    {fallback : VerifyCpiFullHandler} {mem proposed : Ptr → UInt8} {inv : CpiInvocation}
    (target : isProgInv program mem inv)
    (run : (calleeLinkedCpiFullHandler program (calleeEntryOfProgram entrypoint)
      caller fallback mem inv).1 = (0, proposed)) :
    ∃ cs post, marshalCpiCalleeState program mem inv = some cs ∧
      entrypoint ACC_MEM_LO (mkCalleeState caller cs) = .ok () post ∧
      proposed = commitCpiCalleeWritable mem inv post := by
  rw [full_handler_memory] at run
  obtain ⟨cs, post, marshaled, executed, writeback⟩ := calleeLinkedCpiHandler_callee_ok
    program (fun s => calleeEntryOfProgram entrypoint (mkCalleeState caller s))
    (fun m i => (fallback m i).1) mem proposed inv target run
  exact ⟨cs, post, marshaled,
    (calleeEntryOfProgram_ok0_iff entrypoint (mkCalleeState caller cs) post).mp executed, writeback⟩

/-- A nonzero result from the actual full linked handler rolls back every
proposed caller-memory byte. The caller may catch the error, but this invocation
itself contributes no writeback. -/
theorem full_handler_failure_frame {program : Pubkey} {entry : SolanaM UInt64} {caller : SvmState}
    {fallback : VerifyCpiFullHandler} {mem : Ptr → UInt8} {inv : CpiInvocation}
    (target : isProgInv program mem inv)
    (failure : (calleeLinkedCpiFullHandler program entry caller fallback mem inv).1.1 ≠ 0) :
    (calleeLinkedCpiFullHandler program entry caller fallback mem inv).1.2 = mem := by
  rw [reflected_full] at failure ⊢
  unfold linkedResult at failure ⊢
  rw [(isProgInvBool_eq_true_iff program mem inv).mpr target] at failure ⊢
  simp only [ite_true] at failure ⊢
  cases resolved : cpiMetasResolveOk mem inv
  · rfl
  · simp only [resolved, Bool.not_true, Bool.false_eq_true, ite_false] at failure ⊢
    cases marshaled : marshalCpiCalleeState program mem inv
    · rfl
    · simp only [marshaled] at failure ⊢
      split
      · next rc post executed =>
        simp only [executed] at failure
        split
        · next admitted =>
          simp only [admitted, ite_true] at failure
          exact False.elim (failure rfl)
        · rfl
      · rfl

/-- The actual public dispatch follows the caller-provided withdrawal opcode,
whose byte is transported by the real CPI marshaler. -/
theorem full_vault_withdrawal_success {program : Pubkey} {caller : SvmState}
    {fallback : VerifyCpiFullHandler} {mem proposed : Ptr → UInt8} {inv : CpiInvocation}
    (target : isProgInv program mem inv)
    (length : inv.dataLen = 9) (opcode : mem inv.dataPtr = 1)
    (run : (calleeLinkedCpiFullHandler program (calleeEntryOfProgram entrypoint)
      caller fallback mem inv).1 = (0, proposed)) :
    ∃ cs post, marshalCpiCalleeState program mem inv = some cs ∧
      withdraw ACC_MEM_LO (mkCalleeState caller cs) = .ok () post ∧
      proposed = commitCpiCalleeWritable mem inv post := by
  obtain ⟨cs, post, marshaled, executed, writeback⟩ := full_vault_success target run
  have original := marshalCpiCalleeState_valid_input marshaled
  have layout : ValidSerializedInput (mkCalleeState caller cs) ACC_MEM_LO
      (cpiCalleeAccSpecs mem inv) 9 := by
    rw [length] at original
    exact ⟨original.aboveAccLo, original.noWrap, original.lenLt64,
      original.numAccsEq, original.slotsValid, original.ixLenEq⟩
  have byte := marshalCpiCalleeState_ix_byte marshaled (off := 0) (by rw [length]; decide)
  simp only [UInt64.reduceOfNat, UInt64.add_zero] at byte
  have op : (mkCalleeState caller cs).readU8
      (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8) = 1 := byte.trans opcode
  rw [Dispatch.withdrawal layout op] at executed
  exact ⟨cs, post, marshaled, executed, writeback⟩

end VaultV1.Proofs.InboundCpi
