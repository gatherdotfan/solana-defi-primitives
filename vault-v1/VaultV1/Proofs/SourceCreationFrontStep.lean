import VaultV1.Proofs.SourceCreationFrontRejected
import VaultV1.Proofs.SourceInitializationComplete
import VaultV1.Proofs.CreatePrefixSuccess
import VaultV1.Proofs.SourceLayout
import VaultV1.Proofs.Dispatch
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceCreationFrontStep

/-- Exhaustive real first-policy outcome, with a constructed continuation on
success and the exact first error otherwise. No accepted flags or keys are
premises of this theorem. -/
theorem all_outcomes (s : SvmState) (sp vault keyA keyB keyC : Ptr) (env : MonoEnv)
    (h12 : env.vars 12 = some (.scalar vault))
    (h103 : env.vars 103 = some (.scalar 2))
    (h109 : env.vars 109 = some .erased)
    (h28 : env.vars 28 = some (.scalar 0))
    (h45 : env.vars 45 = some (.scalar keyA))
    (h19 : env.vars 19 = some (.scalar 1))
    (h48 : env.vars 48 = some (.scalar keyB))
    (h51 : env.vars 51 = some (.scalar keyC))
    (h11 : env.vars 11 = some (.scalar 8))
    (h72 : env.vars 72 = some (.scalar Err.invalidAccountData))
    : (∃ next,
      SourceCreationModel.front vault keyA keyB keyC s = .ok () s ∧
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_1193 env [] ⟨s.mem,s.toMeta,sp⟩)
        (.running ArtifactFrontier.code_1144 next [] ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 132 = some (.scalar (keyA + 8)) ∧
      next.vars 133 = some (.scalar (keyB + 8)) ∧
      next.vars 137 = some (.scalar (keyC + 8)) ∧
      next.vars 143 = some .erased ∧
      next.vars 120 = some (.scalar Err.missingRequiredSignature) ∧
      (∀ v, v < 111 → next.vars v = env.vars v) ∧
      (∀ j, next.findJp j = env.findJp j)) ∨
    ∃ error, error ≠ 0 ∧ SourceCreationModel.front vault keyA keyB keyC s = .err error s ∧
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_1193 env [] ⟨s.mem,s.toMeta,sp⟩)
        (.halted ⟨error,s.mem,s.toMeta⟩) := by
  by_cases check0 : s.mem (vault + 2) = 0
  · refine Or.inr ⟨Err.invalidAccountData,by decide,?_,?_⟩
    · simp only [SourceCreationFront.source_run,check0,↓reduceIte]
    · exact SourceCreationFrontRejected.writable s sp vault env
        h12 h103 h109 h28 h72 check0
  by_cases check1 : s.mem (keyA + 1) = 0
  · refine Or.inr ⟨Err.missingRequiredSignature,by decide,?_,?_⟩
    · simp only [SourceCreationFront.source_run,check0,check1,↓reduceIte]
    · exact SourceCreationFrontRejected.signer_a s sp vault keyA env
        h12 h103 h109 h28 h45 h19 check0 check1
  by_cases check2 : s.mem (keyB + 1) = 0
  · refine Or.inr ⟨Err.missingRequiredSignature,by decide,?_,?_⟩
    · simp only [SourceCreationFront.source_run,check0,check1,check2,↓reduceIte]
    · exact SourceCreationFrontRejected.signer_b s sp vault keyA keyB env
        h12 h103 h109 h28 h45 h19 h48 check0 check1 check2
  by_cases check3 : s.mem (keyC + 1) = 0
  · refine Or.inr ⟨Err.missingRequiredSignature,by decide,?_,?_⟩
    · simp only [SourceCreationFront.source_run,check0,check1,check2,check3,↓reduceIte]
    · exact SourceCreationFrontRejected.signer_c s sp vault keyA keyB keyC env
        h12 h103 h109 h28 h45 h19 h48 h51 check0 check1 check2 check3
  by_cases check4 : readPubkey s (keyA + 8) = readPubkey s (keyB + 8)
  · refine Or.inr ⟨Err.invalidAccountData,by decide,?_,?_⟩
    · simp only [SourceCreationFront.source_run,check0,check1,check2,check3,check4,↓reduceIte]
    · exact SourceCreationFrontRejected.equal_ab s sp vault keyA keyB keyC env
        h12 h103 h109 h28 h45 h19 h48 h51 h11 h72 check0 check1 check2 check3 check4
  by_cases check5 : readPubkey s (keyA + 8) = readPubkey s (keyC + 8)
  · refine Or.inr ⟨Err.invalidAccountData,by decide,?_,?_⟩
    · simp only [SourceCreationFront.source_run,check0,check1,check2,check3,check5,↓reduceIte,ite_self]
    · exact SourceCreationFrontRejected.equal_ac s sp vault keyA keyB keyC env
        h12 h103 h109 h28 h45 h19 h48 h51 h11 h72 check0 check1 check2 check3 check4 check5
  by_cases check6 : readPubkey s (keyB + 8) = readPubkey s (keyC + 8)
  · refine Or.inr ⟨Err.invalidAccountData,by decide,?_,?_⟩
    · simp only [SourceCreationFront.source_run,check0,check1,check2,check3,check5,check6,↓reduceIte]
    · exact SourceCreationFrontRejected.equal_bc s sp vault keyA keyB keyC env
        h12 h103 h109 h28 h45 h19 h48 h51 h11 h72 check0 check1 check2 check3 check4 check5 check6
  obtain ⟨next,trace,a,b,c,unit,signatureError,frame,joins⟩ :=
    SourceCreationFront.accepts s sp vault keyA keyB keyC env [] h12 h103 h109 h28 h45 h19 h48 h51 h11
      check0 check1 check2 check3 check4 check5 check6
  refine Or.inl ⟨next,?_,trace,a,b,c,unit,signatureError,frame,joins⟩
  simp only [SourceCreationFront.source_run,check0,check1,check2,check3,check4,check5,check6,↓reduceIte]

end VaultV1.Proofs.SourceCreationFrontStep
