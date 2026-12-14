import VaultV1.Proofs.SourceCreationAccountsRejected
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceCreationAccountStep

theorem all_outcomes (s : SvmState) (sp vault recipient system : Ptr) (env : MonoEnv)
    (h54 : env.vars 54 = some (.scalar system))
    (h11 : env.vars 11 = some (.scalar 8))
    (h161 : env.vars 161 = some (.scalar 16))
    (h168 : env.vars 168 = some (.scalar 24))
    (h28 : env.vars 28 = some (.scalar 0))
    (h39 : env.vars 39 = some (.scalar recipient))
    (h175 : env.vars 175 = some (.scalar 80))
    (h12 : env.vars 12 = some (.scalar vault))
    (h256 : env.vars 256 = some .erased)
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData)) :
    (∃ next,
      SourceCreationAccountModel.checks vault recipient system s = .ok () s ∧
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_1019 env [] ⟨s.mem,s.toMeta,sp⟩)
        (.running ArtifactFrontier.code_959 next [] ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 257 = some (.scalar (system + 8)) ∧
      next.vars 261 = some (.scalar (system + 8 + 8)) ∧
      next.vars 265 = some (.scalar (system + 8 + 16)) ∧
      next.vars 269 = some (.scalar (system + 8 + 24)) ∧
      next.vars 273 = some (.scalar (0)) ∧
      next.vars 278 = some (.scalar (3)) ∧
      next.vars 284 = some (.scalar (40)) ∧
      next.vars 285 = some (.scalar (recipient + 40)) ∧
      next.vars 302 = some (.scalar (recipient + 80)) ∧
      next.vars 307 = some (.scalar (recipient + 3)) ∧
      next.vars 312 = some (.scalar (vault + 40)) ∧
      next.vars 316 = some (.scalar (vault + 80)) ∧
      next.vars 321 = some (.scalar (vault + 3)) ∧
      next.vars 324 = some .erased ∧
      next.vars 289 = some (.scalar Err.illegalOwner) ∧
      (∀ v, v < 257 → next.vars v = env.vars v) ∧
      (∃ captured : MonoEnv,
        next.jps = (290, ⟨[291,292,293,294,295,296,297,298,299,300,301],
          ArtifactFrontier.code_774,captured.vars,captured.jps⟩) :: captured.jps ∧
        captured.jps = env.jps ∧
        ∀ v, v < 290 → captured.vars v = next.vars v)) ∨
    ∃ error, error ≠ 0 ∧ SourceCreationAccountModel.checks vault recipient system s = .err error s ∧
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_1019 env [] ⟨s.mem,s.toMeta,sp⟩)
        (.halted ⟨error,s.mem,s.toMeta⟩) := by
  by_cases bad : SourceAllocationSystem.keyWords s system ≠ 0
  · refine Or.inr ⟨Err.incorrectProgramId,by decide,?_,?_⟩
    · simp [SourceCreationAccountModel.source_run,bad]
    · exact SourceCreationAccountsRejected.rejects_systemKey s sp vault recipient system env h54 h11 h161 h168 h28 h39 h175 h12 h256 h72  bad
  have systemKey : SourceAllocationSystem.keyWords s system = 0 := Classical.not_not.mp bad
  by_cases bad : s.mem (system + 3) = 0
  · refine Or.inr ⟨Err.incorrectProgramId,by decide,?_,?_⟩
    · simp [SourceCreationAccountModel.source_run,systemKey,bad]
    · exact SourceCreationAccountsRejected.rejects_systemExec s sp vault recipient system env h54 h11 h161 h168 h28 h39 h175 h12 h256 h72 systemKey bad
  have systemExec : s.mem (system + 3) ≠ 0 := bad
  by_cases bad : readPubkey s (recipient + 40) ≠ readPubkey s (system + 8)
  · refine Or.inr ⟨Err.illegalOwner,by decide,?_,?_⟩
    · simp [SourceCreationAccountModel.source_run,systemKey,systemExec,bad]
    · exact SourceCreationAccountsRejected.rejects_recipientOwner s sp vault recipient system env h54 h11 h161 h168 h28 h39 h175 h12 h256 h72 systemKey systemExec bad
  have recipientOwner : readPubkey s (recipient + 40) = readPubkey s (system + 8) := Classical.not_not.mp bad
  by_cases bad : s.readU64 (recipient + 80) ≠ 0
  · refine Or.inr ⟨Err.invalidAccountData,by decide,?_,?_⟩
    · simp [SourceCreationAccountModel.source_run,systemKey,systemExec,recipientOwner,bad]
    · exact SourceCreationAccountsRejected.rejects_recipientLen s sp vault recipient system env h54 h11 h161 h168 h28 h39 h175 h12 h256 h72 systemKey systemExec recipientOwner bad
  have recipientLen : s.readU64 (recipient + 80) = 0 := Classical.not_not.mp bad
  by_cases bad : s.mem (recipient + 3) ≠ 0
  · refine Or.inr ⟨Err.invalidAccountData,by decide,?_,?_⟩
    · simp [SourceCreationAccountModel.source_run,systemKey,systemExec,recipientOwner,recipientLen,bad]
    · exact SourceCreationAccountsRejected.rejects_recipientExec s sp vault recipient system env h54 h11 h161 h168 h28 h39 h175 h12 h256 h72 systemKey systemExec recipientOwner recipientLen bad
  have recipientExec : s.mem (recipient + 3) = 0 := Classical.not_not.mp bad
  by_cases bad : readPubkey s (vault + 40) ≠ readPubkey s (system + 8)
  · refine Or.inr ⟨Err.illegalOwner,by decide,?_,?_⟩
    · simp [SourceCreationAccountModel.source_run,systemKey,systemExec,recipientOwner,recipientLen,recipientExec,bad]
    · exact SourceCreationAccountsRejected.rejects_vaultOwner s sp vault recipient system env h54 h11 h161 h168 h28 h39 h175 h12 h256 h72 systemKey systemExec recipientOwner recipientLen recipientExec bad
  have vaultOwner : readPubkey s (vault + 40) = readPubkey s (system + 8) := Classical.not_not.mp bad
  by_cases bad : s.readU64 (vault + 80) ≠ 0
  · refine Or.inr ⟨Err.accountAlreadyInitialized,by decide,?_,?_⟩
    · simp [SourceCreationAccountModel.source_run,systemKey,systemExec,recipientOwner,recipientLen,recipientExec,vaultOwner,bad]
    · exact SourceCreationAccountsRejected.rejects_vaultLen s sp vault recipient system env h54 h11 h161 h168 h28 h39 h175 h12 h256 h72 systemKey systemExec recipientOwner recipientLen recipientExec vaultOwner bad
  have vaultLen : s.readU64 (vault + 80) = 0 := Classical.not_not.mp bad
  by_cases bad : s.mem (vault + 3) ≠ 0
  · refine Or.inr ⟨Err.invalidAccountData,by decide,?_,?_⟩
    · simp [SourceCreationAccountModel.source_run,systemKey,systemExec,recipientOwner,recipientLen,recipientExec,vaultOwner,vaultLen,bad]
    · exact SourceCreationAccountsRejected.rejects_vaultExec s sp vault recipient system env h54 h11 h161 h168 h28 h39 h175 h12 h256 h72 systemKey systemExec recipientOwner recipientLen recipientExec vaultOwner vaultLen bad
  have vaultExec : s.mem (vault + 3) = 0 := Classical.not_not.mp bad
  obtain ⟨next,trace,h257,h261,h265,h269,h273,h278,h284,h285,h302,h307,h312,h316,h321,h324,h289,frame,closure⟩ :=
    SourceCreationAccounts.accepts s sp vault recipient system env [] h54 h11 h161 h168 h28 h39 h175 h12 h256
      systemKey systemExec recipientOwner recipientLen recipientExec vaultOwner vaultLen vaultExec
  refine Or.inl ⟨next,?_,trace,h257,h261,h265,h269,h273,h278,h284,h285,h302,h307,h312,h316,h321,h324,h289,frame,closure⟩
  simp [SourceCreationAccountModel.source_run,systemKey,systemExec,recipientOwner,recipientLen,
    recipientExec,vaultOwner,vaultLen,vaultExec]

end VaultV1.Proofs.SourceCreationAccountStep
