import VaultV1.Proofs.SourceCreationModel
import VaultV1.Proofs.SourceInitializationComplete
import VaultV1.Proofs.CreatePrefixSuccess
import VaultV1.Proofs.SourceLayout
import VaultV1.Proofs.Dispatch
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceCreationFront

/-- Actual read-only prefix, including the precise first-rejection order. -/
theorem source_run (s : SvmState) (vault keyA keyB keyC : Ptr) :
    SourceCreationModel.front vault keyA keyB keyC s =
      if s.mem (vault + 2) = 0 then .err Err.invalidAccountData s
      else if s.mem (keyA + 1) = 0 then .err Err.missingRequiredSignature s
      else if s.mem (keyB + 1) = 0 then .err Err.missingRequiredSignature s
      else if s.mem (keyC + 1) = 0 then .err Err.missingRequiredSignature s
      else if readPubkey s (keyA + 8) = readPubkey s (keyB + 8) then .err Err.invalidAccountData s
      else if readPubkey s (keyA + 8) = readPubkey s (keyC + 8) then .err Err.invalidAccountData s
      else if readPubkey s (keyB + 8) = readPubkey s (keyC + 8) then .err Err.invalidAccountData s
      else .ok () s := by
  have ab : pubkeyEq (keyA + 8) (keyB + 8) s =
      .ok (decide (readPubkey s (keyA + 8) = readPubkey s (keyB + 8))) s := (pubkeyEq_ok_iff ..).mpr ⟨rfl,rfl⟩
  have ac : pubkeyEq (keyA + 8) (keyC + 8) s =
      .ok (decide (readPubkey s (keyA + 8) = readPubkey s (keyC + 8))) s := (pubkeyEq_ok_iff ..).mpr ⟨rfl,rfl⟩
  have bc : pubkeyEq (keyB + 8) (keyC + 8) s =
      .ok (decide (readPubkey s (keyB + 8) = readPubkey s (keyC + 8))) s := (pubkeyEq_ok_iff ..).mpr ⟨rfl,rfl⟩
  simp [SourceCreationModel.front, requireWritable, requireSigner,
    AccountView.requireWritable, AccountView.requireSigner, AccountView.isWritable, AccountView.isSigner,
    rawLoadU8, requireKeyNe, Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require, SolanaM.pure,
    AccountView.keyPtr, ABI.accKeyOffset, ABI.accIsWritableOffset, ABI.accIsSignerOffset,
    SvmState.readU8]
  by_cases check0 : s.mem (vault + 2) = 0 <;> simp_all [SolanaM.pure, SolanaM.fail]
  by_cases check1 : s.mem (keyA + 1) = 0 <;> simp_all [SolanaM.pure, SolanaM.fail]
  by_cases check2 : s.mem (keyB + 1) = 0 <;> simp_all [SolanaM.pure, SolanaM.fail]
  by_cases check3 : s.mem (keyC + 1) = 0 <;> simp_all [SolanaM.pure, SolanaM.fail]
  by_cases check4 : readPubkey s (keyA + 8) = readPubkey s (keyB + 8) <;> simp_all [SolanaM.pure, SolanaM.fail]
  by_cases check5 : readPubkey s (keyA + 8) = readPubkey s (keyC + 8) <;> simp_all [SolanaM.pure, SolanaM.fail]
  by_cases check6 : readPubkey s (keyB + 8) = readPubkey s (keyC + 8) <;> simp_all [SolanaM.pure, SolanaM.fail]

/-- The actual extracted prefix accepts the original writable/signer/distinct-key
conditions and preserves all memory plus every older live value. -/
theorem accepts (s : SvmState) (sp vault keyA keyB keyC : Ptr) (env : MonoEnv) (kont : MonoKont)
    (h12 : env.vars 12 = some (.scalar vault))
    (h103 : env.vars 103 = some (.scalar 2))
    (h109 : env.vars 109 = some .erased)
    (h28 : env.vars 28 = some (.scalar 0))
    (h45 : env.vars 45 = some (.scalar keyA))
    (h19 : env.vars 19 = some (.scalar 1))
    (h48 : env.vars 48 = some (.scalar keyB))
    (h51 : env.vars 51 = some (.scalar keyC))
    (h11 : env.vars 11 = some (.scalar 8))
    (writable : s.mem (vault + 2) ≠ 0)
    (signerA : s.mem (keyA + 1) ≠ 0) (signerB : s.mem (keyB + 1) ≠ 0) (signerC : s.mem (keyC + 1) ≠ 0)
    (distinctAB : readPubkey s (keyA + 8) ≠ readPubkey s (keyB + 8))
    (distinctAC : readPubkey s (keyA + 8) ≠ readPubkey s (keyC + 8))
    (distinctBC : readPubkey s (keyB + 8) ≠ readPubkey s (keyC + 8)) :
    ∃ next,
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_1193 env kont ⟨s.mem,s.toMeta,sp⟩)
        (.running ArtifactFrontier.code_1144 next kont ⟨s.mem,s.toMeta,sp⟩) ∧
      next.vars 132 = some (.scalar (keyA + 8)) ∧
      next.vars 133 = some (.scalar (keyB + 8)) ∧
      next.vars 137 = some (.scalar (keyC + 8)) ∧
      next.vars 143 = some .erased ∧
      next.vars 120 = some (.scalar Err.missingRequiredSignature) ∧
      (∀ v, v < 111 → next.vars v = env.vars v) ∧
      (∀ j, next.findJp j = env.findJp j) := by
  have ab := SourcePubkeyEq.result_of_ne s _ _ distinctAB
  have ac := SourcePubkeyEq.result_of_ne s _ _ distinctAC
  have bc := SourcePubkeyEq.result_of_ne s _ _ distinctBC
  refine ⟨?next, ?rest⟩
  case rest =>
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · repeat' first
        | exact .refl _
        | refine .step (.letVal (by
            simp only [evalRhs,evalAtoms,evalAtom,SourceReserve.lookup_bind,↓reduceIte,
              h12,h103,h109,h28,h45,h19,h48,h51,h11] <;> rfl)) ?_
        | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
        | refine .step (.casesTake (SourcePubkeyEq.cases_bool (by rfl) ab _ _)) ?_
        | refine .step (.casesTake (SourcePubkeyEq.cases_bool (by rfl) ac _ _)) ?_
        | refine .step (.casesTake (SourcePubkeyEq.cases_bool (by rfl) bc _ _)) ?_
        | simp only [SourceHelpers.word_mask,SourceHelpers.byte_mask,
            ← svmState_readU8_eq_loadBytes,SvmState.readU8,boolW,beq_iff_eq,
            (show (0 : UInt64) &&& 255 = (0 : UInt8).toUInt64 by decide),
            UInt8.toUInt64_inj,writable,signerA,signerB,signerC,↓reduceIte]
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte]
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte]
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte]
    · simp only [SourceReserve.lookup_bind,↓reduceIte]
    · simp only [SourceReserve.lookup_bind,Nat.reduceEqDiff,↓reduceIte] <;> rfl
    · intro v small
      simp only [SourceReserve.lookup_bind]
      have neq (n : Nat) (bound : 111 ≤ n) : v ≠ n := by
        intro eq
        exact (Nat.not_lt_of_ge bound) (eq ▸ small)
      have bounds : v ≠ 111 ∧ v ≠ 112 ∧ v ≠ 113 ∧ v ≠ 114 ∧ v ≠ 115 ∧
          v ≠ 116 ∧ v ≠ 117 ∧ v ≠ 118 ∧ v ≠ 119 ∧ v ≠ 120 ∧
          v ≠ 121 ∧ v ≠ 122 ∧ v ≠ 123 ∧ v ≠ 124 ∧ v ≠ 125 ∧
          v ≠ 126 ∧ v ≠ 127 ∧ v ≠ 128 ∧ v ≠ 129 ∧ v ≠ 130 ∧
          v ≠ 131 ∧ v ≠ 132 ∧ v ≠ 133 ∧ v ≠ 134 ∧ v ≠ 135 ∧
          v ≠ 136 ∧ v ≠ 137 ∧ v ≠ 138 ∧ v ≠ 139 ∧ v ≠ 140 ∧
          v ≠ 141 ∧ v ≠ 142 ∧ v ≠ 143 :=
        ⟨neq 111 (by decide), neq 112 (by decide), neq 113 (by decide), neq 114 (by decide),
          neq 115 (by decide), neq 116 (by decide), neq 117 (by decide), neq 118 (by decide),
          neq 119 (by decide), neq 120 (by decide), neq 121 (by decide), neq 122 (by decide),
          neq 123 (by decide), neq 124 (by decide), neq 125 (by decide), neq 126 (by decide),
          neq 127 (by decide), neq 128 (by decide), neq 129 (by decide), neq 130 (by decide),
          neq 131 (by decide), neq 132 (by decide), neq 133 (by decide), neq 134 (by decide),
          neq 135 (by decide), neq 136 (by decide), neq 137 (by decide), neq 138 (by decide),
          neq 139 (by decide), neq 140 (by decide), neq 141 (by decide), neq 142 (by decide),
          neq 143 (by decide)⟩
      simp_all only [↓reduceIte]
    · intro j
      simp only [SourceReserve.findJp_bind]

end VaultV1.Proofs.SourceCreationFront
