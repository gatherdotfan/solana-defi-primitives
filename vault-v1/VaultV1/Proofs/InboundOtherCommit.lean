import VaultV1.Proofs.InboundCommit

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.InboundOtherCommit

/-! Untouched account framing across real inbound CPI and persistent commit.
The original caller account-byte provenance and separation of its fields from
admitted write windows are explicit input geometry, not assumed final effects. -/

theorem syscall_outside {caller after : SvmState} {program : Pubkey}
    {ix infos count seeds groups : UInt64}
    (target : isProgInv program caller.mem (InboundRuntime.invocation caller ix infos count seeds groups))
    (run : sysInvokeSignedC ix infos count seeds groups (InboundRuntime.linked caller program) = .ok 0 after)
    (x : Ptr)
    (outside : ∀ info ∈ (InboundRuntime.invocation caller ix infos count seeds groups).infos,
      cpiMetaAllowsWrite caller.mem (InboundRuntime.invocation caller ix infos count seeds groups) info = true →
      InboundWriteback.OutsideAccountWrites info x) :
    after.mem x = caller.mem x := by
  obtain ⟨_, _, _, proposed, called, _, _, _, _, frame, _⟩ :=
    sysInvokeSignedC_ok0_elim ix infos count seeds groups (InboundRuntime.linked caller program) after run
  obtain ⟨cs, post, _, _, writeback⟩ := InboundCpi.full_vault_success target called
  have actual := frame x
  change after.mem x = if cpiAddrWritable caller.mem proposed
    (InboundRuntime.invocation caller ix infos count seeds groups) x
    (cpiModeOf (InboundRuntime.linked caller program) (InboundRuntime.invocation caller ix infos count seeds groups))
    then proposed x else caller.mem x at actual
  rw [actual]
  split
  · rw [writeback]
    exact commitCpiCalleeWritable_preserves_outside caller.mem _ post x
      (fun info member writable => (outside info member writable).1)
      (fun info member writable => (outside info member writable).2.1)
      (fun info member writable => (outside info member writable).2.2.1)
      (fun info member writable => (outside info member writable).2.2.2.1)
      (fun info member writable => (outside info member writable).2.2.2.2)
  · rfl

/-- The actual outer commit leaves an existing separated account exactly
unchanged, including balance, metadata, data and executable status. This covers
arbitrary original meta lists and aliases through the SDK's canonical-slot
commit theorem. The callee instruction need not be a withdrawal. -/
theorem other_commit
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {outerIx : ByteArray} {callerProgram program tracked : Pubkey} {old : ChainAcct}
    {caller after : SvmState} {ix infos count seeds groups : UInt64}
    (bounds : AgaveTxBounds c metas signers outerIx) (present : c.accts tracked = some old)
    (source : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = tracked →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
      ∀ x : Ptr, inSpanNat (p + 40) (48 + old.data.size) x →
        caller.mem x = (serializeTx c metas signers outerIx callerProgram).mem x)
    (outside : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = tracked →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
      ∀ x : Ptr, inSpanNat (p + 40) (48 + old.data.size) x →
      ∀ info ∈ (InboundRuntime.invocation caller ix infos count seeds groups).infos,
        cpiMetaAllowsWrite caller.mem (InboundRuntime.invocation caller ix infos count seeds groups) info = true →
        InboundWriteback.OutsideAccountWrites info x)
    (target : isProgInv program caller.mem (InboundRuntime.invocation caller ix infos count seeds groups))
    (run : sysInvokeSignedC ix infos count seeds groups (InboundRuntime.linked caller program) = .ok 0 after) :
    (commitTx c metas signers after).accts tracked = some old := by
  apply commitTx_acct_unchanged_of_mem_agree c metas signers outerIx callerProgram after tracked old bounds present
  intro j hj key nondup
  dsimp only
  intro x within
  exact (syscall_outside target run x (outside j hj key nondup x within)).trans
    (source j hj key nondup x within)

end VaultV1.Proofs.InboundOtherCommit
