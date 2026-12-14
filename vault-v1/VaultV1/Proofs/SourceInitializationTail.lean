import VaultV1.Proofs.SourceHostCalls
import VaultV1.Proofs.SourceReserve
open LeanSVM LeanSVM.CPI LeanSVM.Token2022 LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceInitializationTail

/-- The actual final zero/copy/bump/discriminator writes, preserving aliasing. -/
def writeFields (vault recipient keyA keyB keyC : AccountView) (bump : Ptr) : SolanaM Unit := do
  let data := AccountView.dataPtr vault
  zeroWords data 0 18
  pubkeyCopy (data + keyAOff) (AccountView.keyPtr keyA)
  pubkeyCopy (data + keyBOff) (AccountView.keyPtr keyB)
  pubkeyCopy (data + keyCOff) (AccountView.keyPtr keyC)
  pubkeyCopy (data + ownerOff) (AccountView.keyPtr recipient)
  storeU8 data bumpOff (← loadU8 bump)
  storeU64 data 0 magic

/-- The authoritative initializer's suffix after the second native CPI. -/
def finish (vault recipient keyA keyB keyC : AccountView) (programId bump rc : Ptr) : SolanaM Unit := do
  SolanaM.require (rc == 0) rc
  requireKeyEq (AccountView.ownerPtr vault) programId Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen vault) == stateSize) Err.invalidAccountData
  writeFields vault recipient keyA keyB keyC bump

/-- The actual Assign adapter up to and including its runtime invocation. -/
def assignRaw (system vault programId seeds buffer : Ptr) : SolanaM UInt64 := do
  requireSystemProgram system
  let data := buffer + 112
  let signer := buffer + 152
  writeSignerGroup signer seeds 3
  storeU32 data 0 1
  pubkeyCopy (data + 4) programId
  writeMeta (buffer + 40) vault 1 1
  writeAccountInfo (buffer + 56) vault
  writeInstruction buffer (AccountView.keyPtr system) (buffer + 40) 1 data 36
  sysInvokeSignedC buffer (buffer + 56) 1 signer 1

/-- Source prefix used only to expose the authoritative final continuation. -/
def initializePrefix (buf vault recipient system programId : Ptr) : SolanaM UInt64 := do
  let seeds := buf + 8
  let derived := buf + 56
  let bump := buf + 88
  storeU64 buf 0 0x31762d746c756176
  storeU64 seeds 0 buf
  storeU64 seeds 8 8
  storeU64 seeds 16 (AccountView.keyPtr recipient)
  storeU64 seeds 24 32
  let rc ← tryFindProgramAddress seeds 2 programId derived bump
  SolanaM.require (rc == 0) Err.invalidSeeds
  requireKeyEq (AccountView.keyPtr vault) derived Err.invalidSeeds
  storeU64 seeds 32 bump
  storeU64 seeds 40 1
  allocateVault system vault seeds (buf + 96)
  assignRaw system vault programId seeds (buf + 96)

/-- The local prefix/suffix are an exact decomposition of the real initializer,
including every native error and nonzero return; no transition is assumed. -/
theorem initialize_decomposition (buf vault recipient keyA keyB keyC system programId : Ptr) :
    initializeVaultAt buf vault recipient keyA keyB keyC system programId =
      (do
        let rc ← initializePrefix buf vault recipient system programId
        finish vault recipient keyA keyB keyC programId (buf + 88) rc) := by
  simp only [initializeVaultAt, initializePrefix, assignRaw, assignVault,
    finish, writeFields, bind_assoc]

theorem writeU8_state (s : SvmState) (p : Ptr) (v : UInt8) :
    s.writeU8 p v = {s with mem := storeBytes s.mem p .b1 v.toUInt64} := by
  change {s with mem := (s.writeU8 p v).mem} = _
  exact congrArg (fun mem => {s with mem}) (svmState_writeU8_eq_storeBytes s p v)

def finalState (s : SvmState) (vault : AccountView) (bump : Ptr) (mem : UInt64 → UInt8) : SvmState :=
  {s with mem := (storeBytes (storeBytes mem (vault + 88 + 136) .b1 (mem bump).toUInt64)
    (vault + 88) .b8 magic)}

/-- Small-step source normalization keeps every intermediate memory abstract;
this avoids expanding sequential alias-sensitive reads into one exponential term. -/
theorem writes_run (s : SvmState) (vault recipient keyA keyB keyC : AccountView) (bump : Ptr)
    (m0 m1 m2 m3 m4 : UInt64 → UInt8)
    (h0 : SourceZeroWords.zeroMemory 18 s.mem (vault + 88) 0 = m0)
    (h1 : SourceMemory.copyMemory m0 (vault + 88 + 8) (AccountView.keyPtr keyA) = m1)
    (h2 : SourceMemory.copyMemory m1 (vault + 88 + 40) (AccountView.keyPtr keyB) = m2)
    (h3 : SourceMemory.copyMemory m2 (vault + 88 + 72) (AccountView.keyPtr keyC) = m3)
    (h4 : SourceMemory.copyMemory m3 (vault + 88 + 104) (AccountView.keyPtr recipient) = m4) :
    writeFields vault recipient keyA keyB keyC bump s = .ok () (finalState s vault bump m4) := by
  unfold writeFields
  refine (bind_ok_iff ..).mpr ⟨(), {s with mem := m0}, ?_, ?_⟩
  · simpa only [AccountView.dataPtr, ABI.accDataOffset, h0] using
      SourceZeroWords.zeroWords_source 18 18 rfl (vault + 88) 0 s
  refine (bind_ok_iff ..).mpr ⟨(), {s with mem := m1}, ?_, ?_⟩
  · simpa only [AccountView.dataPtr, ABI.accDataOffset, keyAOff, h1] using
      SourceMemory.pubkeyCopy_source (vault + 88 + 8) (AccountView.keyPtr keyA) {s with mem := m0}
  refine (bind_ok_iff ..).mpr ⟨(), {s with mem := m2}, ?_, ?_⟩
  · simpa only [AccountView.dataPtr, ABI.accDataOffset, keyBOff, h2] using
      SourceMemory.pubkeyCopy_source (vault + 88 + 40) (AccountView.keyPtr keyB) {s with mem := m1}
  refine (bind_ok_iff ..).mpr ⟨(), {s with mem := m3}, ?_, ?_⟩
  · simpa only [AccountView.dataPtr, ABI.accDataOffset, keyCOff, h3] using
      SourceMemory.pubkeyCopy_source (vault + 88 + 72) (AccountView.keyPtr keyC) {s with mem := m2}
  refine (bind_ok_iff ..).mpr ⟨(), {s with mem := m4}, ?_, ?_⟩
  · simpa only [AccountView.dataPtr, ABI.accDataOffset, ownerOff, h4] using
      SourceMemory.pubkeyCopy_source (vault + 88 + 104) (AccountView.keyPtr recipient) {s with mem := m3}
  refine (bind_ok_iff ..).mpr ⟨m4 bump, {s with mem := m4}, ?_, ?_⟩
  · simp only [loadU8, rawLoadU8, UInt64.add_zero, SvmState.readU8]
  refine (bind_ok_iff ..).mpr ⟨(), ({s with mem := m4}).writeU8
    (AccountView.dataPtr vault + bumpOff) (m4 bump), rfl, ?_⟩
  simp only [storeU64, rawStoreU64, writeU8_state, SourceMemory.writeU64_state,
    AccountView.dataPtr, ABI.accDataOffset, bumpOff, UInt64.add_zero, finalState]

theorem finish_success (s : SvmState) (vault recipient keyA keyB keyC : AccountView)
    (programId bump : Ptr) (m0 m1 m2 m3 m4 : UInt64 → UInt8)
    (h0 : SourceZeroWords.zeroMemory 18 s.mem (vault + 88) 0 = m0)
    (h1 : SourceMemory.copyMemory m0 (vault + 88 + 8) (AccountView.keyPtr keyA) = m1)
    (h2 : SourceMemory.copyMemory m1 (vault + 88 + 40) (AccountView.keyPtr keyB) = m2)
    (h3 : SourceMemory.copyMemory m2 (vault + 88 + 72) (AccountView.keyPtr keyC) = m3)
    (h4 : SourceMemory.copyMemory m3 (vault + 88 + 104) (AccountView.keyPtr recipient) = m4)
    (owner : readPubkey s (vault + 40) = readPubkey s programId)
    (size : s.readU64 (vault + 80) = 144) :
    finish vault recipient keyA keyB keyC programId bump 0 s = .ok () (finalState s vault bump m4) := by
  unfold finish
  refine (bind_ok_iff ..).mpr ⟨(), s, rfl, ?_⟩
  refine (bind_ok_iff ..).mpr ⟨(), s, (requireKeyEq_ok_iff ..).mpr ⟨owner, rfl⟩, ?_⟩
  refine (bind_ok_iff ..).mpr ⟨144, s, (rawLoadU64_ok_iff ..).mpr ⟨size.symm, rfl⟩, ?_⟩
  refine (bind_ok_iff ..).mpr ⟨(), s, rfl, ?_⟩
  exact writes_run s vault recipient keyA keyB keyC bump m0 m1 m2 m3 m4 h0 h1 h2 h3 h4

theorem finish_bad_size (s : SvmState) (vault recipient keyA keyB keyC : AccountView)
    (programId bump : Ptr) (owner : readPubkey s (vault + 40) = readPubkey s programId)
    (size : s.readU64 (vault + 80) ≠ 144) :
    finish vault recipient keyA keyB keyC programId bump 0 s = .err Err.invalidAccountData s := by
  have pubkeys : pubkeyEq (vault + 40) programId s = .ok true s :=
    (pubkeyEq_ok_iff ..).mpr ⟨by simp [owner], rfl⟩
  simp [finish, Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail,
    requireKeyEq, AccountView.ownerPtr, ABI.accOwnerOffset, pubkeys,
    AccountView.dataLen, rawLoadU64, ABI.accDataLenOffset, stateSize, size]

theorem finish_bad_owner (s : SvmState) (vault recipient keyA keyB keyC : AccountView)
    (programId bump : Ptr) (owner : readPubkey s (vault + 40) ≠ readPubkey s programId) :
    finish vault recipient keyA keyB keyC programId bump 0 s = .err Err.illegalOwner s := by
  have pubkeys : pubkeyEq (vault + 40) programId s = .ok false s :=
    (pubkeyEq_ok_iff ..).mpr ⟨by simp [owner], rfl⟩
  simp [finish, Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail,
    requireKeyEq, AccountView.ownerPtr, ABI.accOwnerOffset, pubkeys]

theorem finish_nonzero (s : SvmState) (vault recipient keyA keyB keyC : AccountView)
    (programId bump rc : Ptr) (nonzero : rc ≠ 0) :
    finish vault recipient keyA keyB keyC programId bump rc s = .err rc s := by
  simp [finish, Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.fail, nonzero]

/-- The actual extracted post-Assign continuation agrees with the real initializer
suffix for every return code, owner/data check outcome, and memory aliasing.
Every intermediate zero/copy memory is constructed inside this proof. -/
theorem all_outcomes (s : SvmState) (sp : Ptr) (vault recipient keyA keyB keyC : AccountView)
    (programId bump rc : Ptr) (env : MonoEnv)
    (h652 : env.vars 652 = some (.scalar rc))
    (h273 : env.vars 273 = some (.scalar 0))
    (h12 : env.vars 12 = some (.scalar vault))
    (h284 : env.vars 284 = some (.scalar 40))
    (h106 : env.vars 106 = some (.scalar programId))
    (h289 : env.vars 289 = some (.scalar Err.illegalOwner))
    (h175 : env.vars 175 = some (.scalar 80))
    (h549 : env.vars 549 = some (.scalar 144))
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (h182 : env.vars 182 = some (.scalar 88))
    (h11 : env.vars 11 = some (.scalar 8))
    (h132 : env.vars 132 = some (.scalar (AccountView.keyPtr keyA)))
    (h133 : env.vars 133 = some (.scalar (AccountView.keyPtr keyB)))
    (h291 : env.vars 291 = some (.scalar 72))
    (h137 : env.vars 137 = some (.scalar (AccountView.keyPtr keyC)))
    (h472 : env.vars 472 = some (.scalar (AccountView.keyPtr recipient)))
    (h480 : env.vars 480 = some (.scalar bump)) :
    let result := SolanaM.runEntry (finish vault recipient keyA keyB keyC programId bump rc) s
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_439 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨result.1, result.2.mem,result.2.toMeta⟩) := by
  refine .step (.letVal (by simp only [evalRhs, evalAtoms, evalAtom, h652]; rfl)) ?_
  source_steps
  refine .step (.letVal (by
    simp only [evalRhs, evalAtoms, evalAtom, SourceReserve.lookup_bind, ↓reduceIte, h273]
    rfl)) ?_
  simp only [SourceHelpers.word_mask, beq_iff_eq, boolW]
  by_cases zero : rc = 0
  · simp only [zero]
    source_steps
    refine .step (.letVal (SourceReserve.u64_add _ _ 12 284 vault 40
      (by simp [MonoEnv.bind, h12]) (by simp [MonoEnv.bind, h284]))) ?_
    source_steps
    refine .step (.letCall (by
      simp only [evalRhs, evalAtoms, evalAtom, SourceReserve.lookup_bind, ↓reduceIte, h106]
      rfl)) ?_
    refine SourceHelpers.steps_trans (SourcePubkeyEq.returns _ _ _ _ _ _ _) ?_
    source_steps
    simp only [SourceHelpers.word_mask]
    by_cases owner : readPubkey s (vault + 40) = readPubkey s programId
    · have value := SourcePubkeyEq.result_of_equal s _ _ owner
      simp only [value]
      source_steps
      refine .step (.letVal (SourceReserve.u64_add _ _ 12 175 vault 80
        (by simp [MonoEnv.bind, h12]) (by simp [MonoEnv.bind, h175]))) ?_
      source_steps
      refine .step (.letVal (by
        simp only [evalRhs, evalAtoms, evalAtom, SourceReserve.lookup_bind, ↓reduceIte, h549]
        rfl)) ?_
      simp only [SourceHelpers.word_mask, ← svmState_readU64_eq_loadBytes, beq_iff_eq, boolW]
      by_cases size : s.readU64 (vault + 80) = 144
      · simp only [size]
        source_steps
        refine .step (.letVal (SourceReserve.u64_add _ _ 12 182 vault 88
          (by simp [MonoEnv.bind, h12]) (by simp [MonoEnv.bind, h182]))) ?_
        source_steps
        refine .step (.letCall (by
          simp only [evalRhs, evalAtoms, evalAtom, SourceReserve.lookup_bind, ↓reduceIte, h273]
          rfl)) ?_
        refine SourceHelpers.steps_trans (SourceZeroWords.zeroWords_returns 18 18 rfl _ 0 _ _ _ _ _) ?_
        simp only [SourceHelpers.word_mask]
        generalize h0 : SourceZeroWords.zeroMemory 18 s.mem (vault + 88) 0 = m0
        source_steps
        refine .step (.letVal (SourceReserve.u64_add _ _ 665 11 (vault + 88) 8
          (by simp [MonoEnv.bind]) (by simp [MonoEnv.bind, h11]))) ?_
        source_steps
        refine .step (.letCall (by
          simp only [evalRhs, evalAtoms, evalAtom, SourceReserve.lookup_bind, ↓reduceIte, h132]
          rfl)) ?_
        refine SourceHelpers.steps_trans (SourceMemory.pubkeyCopy_returns _ _ _ _ _ _ _) ?_
        simp only [SourceHelpers.word_mask]
        generalize h1 : SourceMemory.copyMemory m0 (vault + 88 + 8) (AccountView.keyPtr keyA) = m1
        source_steps
        refine .step (.letVal (SourceReserve.u64_add _ _ 665 284 (vault + 88) 40
          (by simp [MonoEnv.bind]) (by simp [MonoEnv.bind, h284]))) ?_
        source_steps
        refine .step (.letCall (by
          simp only [evalRhs, evalAtoms, evalAtom, SourceReserve.lookup_bind, ↓reduceIte, h133]
          rfl)) ?_
        refine SourceHelpers.steps_trans (SourceMemory.pubkeyCopy_returns _ _ _ _ _ _ _) ?_
        simp only [SourceHelpers.word_mask]
        generalize h2 : SourceMemory.copyMemory m1 (vault + 88 + 40) (AccountView.keyPtr keyB) = m2
        source_steps
        refine .step (.letVal (SourceReserve.u64_add _ _ 665 291 (vault + 88) 72
          (by simp [MonoEnv.bind]) (by simp [MonoEnv.bind, h291]))) ?_
        source_steps
        refine .step (.letCall (by
          simp only [evalRhs, evalAtoms, evalAtom, SourceReserve.lookup_bind, ↓reduceIte, h137]
          rfl)) ?_
        refine SourceHelpers.steps_trans (SourceMemory.pubkeyCopy_returns _ _ _ _ _ _ _) ?_
        simp only [SourceHelpers.word_mask]
        generalize h3 : SourceMemory.copyMemory m2 (vault + 88 + 72) (AccountView.keyPtr keyC) = m3
        source_steps
        refine .step (.letCall (by
          simp only [evalRhs, evalAtoms, evalAtom, SourceReserve.lookup_bind, ↓reduceIte, h472]
          rfl)) ?_
        refine SourceHelpers.steps_trans (SourceMemory.pubkeyCopy_returns _ _ _ _ _ _ _) ?_
        simp only [SourceHelpers.word_mask]
        generalize h4 : SourceMemory.copyMemory m3 (vault + 88 + 104) (AccountView.keyPtr recipient) = m4
        source_steps
        refine .step (.letVal (by
          simp only [evalRhs, evalAtoms, evalAtom, SourceReserve.lookup_bind, ↓reduceIte, h480]
          rfl)) ?_
        source_steps
        have done := finish_success s vault recipient keyA keyB keyC programId bump
          m0 m1 m2 m3 m4 h0 h1 h2 h3 h4 owner size
        simp only [SolanaM.runEntry, done, finalState, SourceHelpers.word_mask]
        exact .refl _
      · simp only [size, ↓reduceIte]
        source_steps
        refine .step (.letVal (by
          simp only [evalRhs, evalAtoms, evalAtom, SourceReserve.lookup_bind, ↓reduceIte, h72]
          rfl)) ?_
        simp only [SolanaM.runEntry,
          finish_bad_size s vault recipient keyA keyB keyC programId bump owner size]
        source_steps
    · have value := SourcePubkeyEq.result_of_ne s _ _ owner
      refine .step (.casesTake (SourcePubkeyEq.cases_bool (by rfl) value _ _)) ?_
      refine .step (.letVal (by
        simp only [evalRhs, evalAtoms, evalAtom, SourceReserve.lookup_bind, ↓reduceIte, h289]
        rfl)) ?_
      simp only [SolanaM.runEntry,
        finish_bad_owner s vault recipient keyA keyB keyC programId bump owner]
      source_steps
  · simp only [zero, ↓reduceIte, SolanaM.runEntry,
      finish_nonzero s vault recipient keyA keyB keyC programId bump rc zero]
    source_steps

end VaultV1.Proofs.SourceInitializationTail
