import VaultV1.Proofs.SourceCreationAccounts
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceCreationAccountsRejected

theorem rejects_systemKey (s : SvmState) (sp vault recipient system : Ptr) (env : MonoEnv)
    (h54 : env.vars 54 = some (.scalar system))
    (h11 : env.vars 11 = some (.scalar 8))
    (h161 : env.vars 161 = some (.scalar 16))
    (h168 : env.vars 168 = some (.scalar 24))
    (_h28 : env.vars 28 = some (.scalar 0))
    (_h39 : env.vars 39 = some (.scalar recipient))
    (_h175 : env.vars 175 = some (.scalar 80))
    (_h12 : env.vars 12 = some (.scalar vault))
    (h256 : env.vars 256 = some .erased)
    (_h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (systemKey : SourceAllocationSystem.keyWords s system ≠ 0)
    : MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_1019 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.incorrectProgramId,s.mem,s.toMeta⟩) := by
  simp only [SourceAllocationSystem.keyWords,AccountView.keyPtr,ABI.accKeyOffset] at systemKey
  repeat' first
    | exact .refl _
    | refine .step (.letVal (by
        simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
          h54,h11,h161,h168,h256] <;> rfl)) ?_
    | (refine .step (.letCall (by
          simp only [evalRhs,evalAtom,
            ] <;> rfl)) ?_
       refine SourceHelpers.steps_trans (SourcePubkeyEq.returns _ _ _ _ _ _ _) ?_)
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | simp only [SourceHelpers.word_mask,
        ← svmState_readU64_eq_loadBytes,
        systemKey,boolW,beq_iff_eq,

        ↓reduceIte]

theorem rejects_systemExec (s : SvmState) (sp vault recipient system : Ptr) (env : MonoEnv)
    (h54 : env.vars 54 = some (.scalar system))
    (h11 : env.vars 11 = some (.scalar 8))
    (h161 : env.vars 161 = some (.scalar 16))
    (h168 : env.vars 168 = some (.scalar 24))
    (h28 : env.vars 28 = some (.scalar 0))
    (_h39 : env.vars 39 = some (.scalar recipient))
    (_h175 : env.vars 175 = some (.scalar 80))
    (_h12 : env.vars 12 = some (.scalar vault))
    (h256 : env.vars 256 = some .erased)
    (_h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (systemKey : SourceAllocationSystem.keyWords s system = 0)
    (systemExec : s.mem (system + 3) = 0)
    : MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_1019 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.incorrectProgramId,s.mem,s.toMeta⟩) := by
  simp only [SourceAllocationSystem.keyWords,AccountView.keyPtr,ABI.accKeyOffset] at systemKey
  repeat' first
    | exact .refl _
    | refine .step (.letVal (by
        simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
          h54,h11,h161,h168,h28,h256] <;> rfl)) ?_
    | (refine .step (.letCall (by
          simp only [evalRhs,evalAtom,
            ] <;> rfl)) ?_
       refine SourceHelpers.steps_trans (SourcePubkeyEq.returns _ _ _ _ _ _ _) ?_)
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | simp only [SourceHelpers.word_mask,SourceHelpers.byte_mask,
        ← svmState_readU64_eq_loadBytes,← svmState_readU8_eq_loadBytes,SvmState.readU8,
        systemKey,systemExec,boolW,beq_iff_eq,
        show (0 : UInt64) &&& 255 = (0 : UInt8).toUInt64 by decide,
        ↓reduceIte]

theorem rejects_recipientOwner (s : SvmState) (sp vault recipient system : Ptr) (env : MonoEnv)
    (h54 : env.vars 54 = some (.scalar system))
    (h11 : env.vars 11 = some (.scalar 8))
    (h161 : env.vars 161 = some (.scalar 16))
    (h168 : env.vars 168 = some (.scalar 24))
    (h28 : env.vars 28 = some (.scalar 0))
    (h39 : env.vars 39 = some (.scalar recipient))
    (_h175 : env.vars 175 = some (.scalar 80))
    (_h12 : env.vars 12 = some (.scalar vault))
    (h256 : env.vars 256 = some .erased)
    (_h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (systemKey : SourceAllocationSystem.keyWords s system = 0)
    (systemExec : s.mem (system + 3) ≠ 0)
    (recipientOwner : readPubkey s (recipient + 40) ≠ readPubkey s (system + 8))
    : MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_1019 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.illegalOwner,s.mem,s.toMeta⟩) := by
  simp only [SourceAllocationSystem.keyWords,AccountView.keyPtr,ABI.accKeyOffset] at systemKey
  have recipientOwnerResult := SourcePubkeyEq.result_of_ne s _ _ recipientOwner
  repeat' first
    | exact .refl _
    | refine .step (.letVal (by
        simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,SourceReserve.lookup_jp,↓reduceIte,
          h54,h11,h161,h168,h28,h39,h256] <;> rfl)) ?_
    | (refine .step (.letCall (by
          simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
            ] <;> rfl)) ?_
       refine SourceHelpers.steps_trans (SourcePubkeyEq.returns _ _ _ _ _ _ _) ?_)
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | refine .step (.casesTake (SourcePubkeyEq.cases_bool (by rfl) recipientOwnerResult _ _)) ?_
    | simp only [SourceHelpers.word_mask,SourceHelpers.byte_mask,
        ← svmState_readU64_eq_loadBytes,← svmState_readU8_eq_loadBytes,SvmState.readU8,
        systemKey,systemExec,boolW,beq_iff_eq,
        show (0 : UInt64) &&& 255 = (0 : UInt8).toUInt64 by decide,
        UInt8.toUInt64_inj,↓reduceIte]

theorem rejects_recipientLen (s : SvmState) (sp vault recipient system : Ptr) (env : MonoEnv)
    (h54 : env.vars 54 = some (.scalar system))
    (h11 : env.vars 11 = some (.scalar 8))
    (h161 : env.vars 161 = some (.scalar 16))
    (h168 : env.vars 168 = some (.scalar 24))
    (h28 : env.vars 28 = some (.scalar 0))
    (h39 : env.vars 39 = some (.scalar recipient))
    (h175 : env.vars 175 = some (.scalar 80))
    (_h12 : env.vars 12 = some (.scalar vault))
    (h256 : env.vars 256 = some .erased)
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (systemKey : SourceAllocationSystem.keyWords s system = 0)
    (systemExec : s.mem (system + 3) ≠ 0)
    (recipientOwner : readPubkey s (recipient + 40) = readPubkey s (system + 8))
    (recipientLen : s.readU64 (recipient + 80) ≠ 0)
    : MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_1019 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  simp only [SourceAllocationSystem.keyWords,AccountView.keyPtr,ABI.accKeyOffset] at systemKey
  have recipientOwnerResult := SourcePubkeyEq.result_of_equal s _ _ recipientOwner
  repeat' first
    | exact .refl _
    | refine .step (.letVal (by
        simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,SourceReserve.lookup_jp,↓reduceIte,
          h54,h11,h161,h168,h28,h39,h175,h256,h72] <;> rfl)) ?_
    | (refine .step (.letCall (by
          simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
            ] <;> rfl)) ?_
       refine SourceHelpers.steps_trans (SourcePubkeyEq.returns _ _ _ _ _ _ _) ?_)
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | simp only [SourceHelpers.word_mask,SourceHelpers.byte_mask,
        ← svmState_readU64_eq_loadBytes,← svmState_readU8_eq_loadBytes,SvmState.readU8,
        recipientOwnerResult,systemKey,systemExec,recipientLen,boolW,beq_iff_eq,
        show (0 : UInt64) &&& 255 = (0 : UInt8).toUInt64 by decide,
        UInt8.toUInt64_inj,↓reduceIte]

theorem rejects_recipientExec (s : SvmState) (sp vault recipient system : Ptr) (env : MonoEnv)
    (h54 : env.vars 54 = some (.scalar system))
    (h11 : env.vars 11 = some (.scalar 8))
    (h161 : env.vars 161 = some (.scalar 16))
    (h168 : env.vars 168 = some (.scalar 24))
    (h28 : env.vars 28 = some (.scalar 0))
    (h39 : env.vars 39 = some (.scalar recipient))
    (h175 : env.vars 175 = some (.scalar 80))
    (_h12 : env.vars 12 = some (.scalar vault))
    (h256 : env.vars 256 = some .erased)
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (systemKey : SourceAllocationSystem.keyWords s system = 0)
    (systemExec : s.mem (system + 3) ≠ 0)
    (recipientOwner : readPubkey s (recipient + 40) = readPubkey s (system + 8))
    (recipientLen : s.readU64 (recipient + 80) = 0)
    (recipientExec : s.mem (recipient + 3) ≠ 0)
    : MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_1019 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  simp only [SourceAllocationSystem.keyWords,AccountView.keyPtr,ABI.accKeyOffset] at systemKey
  have recipientOwnerResult := SourcePubkeyEq.result_of_equal s _ _ recipientOwner
  repeat' first
    | exact .refl _
    | refine .step (.letVal (by
        simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,SourceReserve.lookup_jp,↓reduceIte,
          h54,h11,h161,h168,h28,h39,h175,h256,h72] <;> rfl)) ?_
    | (refine .step (.letCall (by
          simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
            ] <;> rfl)) ?_
       refine SourceHelpers.steps_trans (SourcePubkeyEq.returns _ _ _ _ _ _ _) ?_)
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | simp only [SourceHelpers.word_mask,SourceHelpers.byte_mask,
        ← svmState_readU64_eq_loadBytes,← svmState_readU8_eq_loadBytes,SvmState.readU8,
        recipientOwnerResult,systemKey,systemExec,recipientLen,recipientExec,boolW,beq_iff_eq,
        show (0 : UInt64) &&& 255 = (0 : UInt8).toUInt64 by decide,
        UInt8.toUInt64_inj,↓reduceIte]

theorem rejects_vaultOwner (s : SvmState) (sp vault recipient system : Ptr) (env : MonoEnv)
    (h54 : env.vars 54 = some (.scalar system))
    (h11 : env.vars 11 = some (.scalar 8))
    (h161 : env.vars 161 = some (.scalar 16))
    (h168 : env.vars 168 = some (.scalar 24))
    (h28 : env.vars 28 = some (.scalar 0))
    (h39 : env.vars 39 = some (.scalar recipient))
    (h175 : env.vars 175 = some (.scalar 80))
    (h12 : env.vars 12 = some (.scalar vault))
    (h256 : env.vars 256 = some .erased)
    (_h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (systemKey : SourceAllocationSystem.keyWords s system = 0)
    (systemExec : s.mem (system + 3) ≠ 0)
    (recipientOwner : readPubkey s (recipient + 40) = readPubkey s (system + 8))
    (recipientLen : s.readU64 (recipient + 80) = 0)
    (recipientExec : s.mem (recipient + 3) = 0)
    (vaultOwner : readPubkey s (vault + 40) ≠ readPubkey s (system + 8))
    : MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_1019 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.illegalOwner,s.mem,s.toMeta⟩) := by
  simp only [SourceAllocationSystem.keyWords,AccountView.keyPtr,ABI.accKeyOffset] at systemKey
  have recipientOwnerResult := SourcePubkeyEq.result_of_equal s _ _ recipientOwner
  have vaultOwnerResult := SourcePubkeyEq.result_of_ne s _ _ vaultOwner
  repeat' first
    | exact .refl _
    | refine .step (.letVal (by
        simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,SourceReserve.lookup_jp,↓reduceIte,
          h54,h11,h161,h168,h28,h39,h175,h12,h256] <;> rfl)) ?_
    | (refine .step (.letCall (by
          simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,SourceReserve.lookup_jp,↓reduceIte,
            ] <;> rfl)) ?_
       refine SourceHelpers.steps_trans (SourcePubkeyEq.returns _ _ _ _ _ _ _) ?_)
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | refine .step (.casesTake (SourcePubkeyEq.cases_bool (by rfl) vaultOwnerResult _ _)) ?_
    | simp only [SourceHelpers.word_mask,SourceHelpers.byte_mask,
        ← svmState_readU64_eq_loadBytes,← svmState_readU8_eq_loadBytes,SvmState.readU8,
        recipientOwnerResult,systemKey,systemExec,recipientLen,recipientExec,boolW,beq_iff_eq,
        show (0 : UInt64) &&& 255 = (0 : UInt8).toUInt64 by decide,
        UInt8.toUInt64_inj,↓reduceIte]

theorem rejects_vaultLen (s : SvmState) (sp vault recipient system : Ptr) (env : MonoEnv)
    (h54 : env.vars 54 = some (.scalar system))
    (h11 : env.vars 11 = some (.scalar 8))
    (h161 : env.vars 161 = some (.scalar 16))
    (h168 : env.vars 168 = some (.scalar 24))
    (h28 : env.vars 28 = some (.scalar 0))
    (h39 : env.vars 39 = some (.scalar recipient))
    (h175 : env.vars 175 = some (.scalar 80))
    (h12 : env.vars 12 = some (.scalar vault))
    (h256 : env.vars 256 = some .erased)
    (_h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (systemKey : SourceAllocationSystem.keyWords s system = 0)
    (systemExec : s.mem (system + 3) ≠ 0)
    (recipientOwner : readPubkey s (recipient + 40) = readPubkey s (system + 8))
    (recipientLen : s.readU64 (recipient + 80) = 0)
    (recipientExec : s.mem (recipient + 3) = 0)
    (vaultOwner : readPubkey s (vault + 40) = readPubkey s (system + 8))
    (vaultLen : s.readU64 (vault + 80) ≠ 0)
    : MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_1019 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.accountAlreadyInitialized,s.mem,s.toMeta⟩) := by
  simp only [SourceAllocationSystem.keyWords,AccountView.keyPtr,ABI.accKeyOffset] at systemKey
  have recipientOwnerResult := SourcePubkeyEq.result_of_equal s _ _ recipientOwner
  have vaultOwnerResult := SourcePubkeyEq.result_of_equal s _ _ vaultOwner
  repeat' first
    | exact .refl _
    | refine .step (.letVal (by
        simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,SourceReserve.lookup_jp,↓reduceIte,
          h54,h11,h161,h168,h28,h39,h175,h12,h256] <;> rfl)) ?_
    | (refine .step (.letCall (by
          simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,SourceReserve.lookup_jp,↓reduceIte,
            ] <;> rfl)) ?_
       refine SourceHelpers.steps_trans (SourcePubkeyEq.returns _ _ _ _ _ _ _) ?_)
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | simp only [SourceHelpers.word_mask,SourceHelpers.byte_mask,
        ← svmState_readU64_eq_loadBytes,← svmState_readU8_eq_loadBytes,SvmState.readU8,
        recipientOwnerResult,vaultOwnerResult,systemKey,systemExec,recipientLen,recipientExec,vaultLen,boolW,beq_iff_eq,
        show (0 : UInt64) &&& 255 = (0 : UInt8).toUInt64 by decide,
        UInt8.toUInt64_inj,↓reduceIte]

theorem rejects_vaultExec (s : SvmState) (sp vault recipient system : Ptr) (env : MonoEnv)
    (h54 : env.vars 54 = some (.scalar system))
    (h11 : env.vars 11 = some (.scalar 8))
    (h161 : env.vars 161 = some (.scalar 16))
    (h168 : env.vars 168 = some (.scalar 24))
    (h28 : env.vars 28 = some (.scalar 0))
    (h39 : env.vars 39 = some (.scalar recipient))
    (h175 : env.vars 175 = some (.scalar 80))
    (h12 : env.vars 12 = some (.scalar vault))
    (h256 : env.vars 256 = some .erased)
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    (systemKey : SourceAllocationSystem.keyWords s system = 0)
    (systemExec : s.mem (system + 3) ≠ 0)
    (recipientOwner : readPubkey s (recipient + 40) = readPubkey s (system + 8))
    (recipientLen : s.readU64 (recipient + 80) = 0)
    (recipientExec : s.mem (recipient + 3) = 0)
    (vaultOwner : readPubkey s (vault + 40) = readPubkey s (system + 8))
    (vaultLen : s.readU64 (vault + 80) = 0)
    (vaultExec : s.mem (vault + 3) ≠ 0)
    : MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running ArtifactFrontier.code_1019 env [] ⟨s.mem,s.toMeta,sp⟩)
      (.halted ⟨Err.invalidAccountData,s.mem,s.toMeta⟩) := by
  simp only [SourceAllocationSystem.keyWords,AccountView.keyPtr,ABI.accKeyOffset] at systemKey
  have recipientOwnerResult := SourcePubkeyEq.result_of_equal s _ _ recipientOwner
  have vaultOwnerResult := SourcePubkeyEq.result_of_equal s _ _ vaultOwner
  repeat' first
    | exact .refl _
    | refine .step (.letVal (by
        simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,SourceReserve.lookup_jp,↓reduceIte,
          h54,h11,h161,h168,h28,h39,h175,h12,h256,h72] <;> rfl)) ?_
    | (refine .step (.letCall (by
          simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,SourceReserve.lookup_jp,↓reduceIte,
            ] <;> rfl)) ?_
       refine SourceHelpers.steps_trans (SourcePubkeyEq.returns _ _ _ _ _ _ _) ?_)
    | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
    | simp only [SourceHelpers.word_mask,SourceHelpers.byte_mask,
        ← svmState_readU64_eq_loadBytes,← svmState_readU8_eq_loadBytes,SvmState.readU8,
        recipientOwnerResult,vaultOwnerResult,systemKey,systemExec,recipientLen,recipientExec,vaultLen,vaultExec,boolW,beq_iff_eq,
        show (0 : UInt64) &&& 255 = (0 : UInt8).toUInt64 by decide,
        UInt8.toUInt64_inj,↓reduceIte]

end VaultV1.Proofs.SourceCreationAccountsRejected
