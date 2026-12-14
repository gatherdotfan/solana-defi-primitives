import VaultV1.Proofs.SourceAllocationSystem
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceAllocationWire

theorem writeU32_state (s : SvmState) (p : Ptr) (v : UInt32) :
    s.writeU32 p v = {s with mem := storeBytes s.mem p .b4 v.toUInt64} := by
  change {s with mem := (s.writeU32 p v).mem} = _
  exact congrArg (fun mem => {s with mem}) (svmState_writeU32_eq_storeBytes s p v)

/-- The actual extracted Allocate marshalling reaches its runtime invocation with
exact source memory, retaining arbitrary aliasing and every older live value. -/
theorem prepares (s : SvmState) (buf sp system vault : Ptr) (env : MonoEnv) (kont : MonoKont)
    (h477 : env.vars 477 = some (.scalar buf))
    (h478 : env.vars 478 = some (.scalar (buf + 8)))
    (h11 : env.vars 11 = some (.scalar 8))
    (h527 : env.vars 527 = some .erased)
    (h278 : env.vars 278 = some (.scalar 3))
    (h180 : env.vars 180 = some (.scalar 4))
    (h284 : env.vars 284 = some (.scalar 40))
    (h504 : env.vars 504 = some (.scalar (AccountView.keyPtr vault)))
    (h26 : env.vars 26 = some (.scalar 1))
    (h377 : env.vars 377 = some (.scalar 56))
    (h12 : env.vars 12 = some (.scalar vault))
    (h257 : env.vars 257 = some (.scalar (AccountView.keyPtr system)))
    (h161 : env.vars 161 = some (.scalar 16))
    (h168 : env.vars 168 = some (.scalar 24))
    (h336 : env.vars 336 = some (.scalar 32))
    (h19 : env.vars 19 = some (.scalar 1))
    : ∃ next,
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_537 env kont ⟨s.mem,s.toMeta,sp⟩)
        (.running ArtifactFrontier.code_490 next kont
          ⟨(Create.allocationState s system vault (buf + 8) (buf + 96)).mem,
           (Create.allocationState s system vault (buf + 8) (buf + 96)).toMeta,sp⟩) ∧
      next.vars 533 = some (.scalar (buf + 96)) ∧
      next.vars 535 = some (.scalar (buf + 96 + 112)) ∧
      next.vars 537 = some (.scalar (buf + 96 + 152)) ∧
      next.vars 541 = some (.scalar (buf + 96 + 152 + 8)) ∧
      next.vars 549 = some (.scalar 144) ∧
      next.vars 550 = some (.scalar (buf + 96 + 112 + 4)) ∧
      next.vars 554 = some (.scalar (buf + 96 + 40)) ∧
      next.vars 558 = some (.scalar (buf + 96 + 40 + 8)) ∧
      next.vars 563 = some (.scalar (buf + 96 + 40 + 9)) ∧
      next.vars 567 = some (.scalar (buf + 96 + 56)) ∧
      next.vars 574 = some (.scalar (buf + 96 + 8)) ∧
      next.vars 578 = some (.scalar (buf + 96 + 16)) ∧
      next.vars 582 = some (.scalar (buf + 96 + 24)) ∧
      next.vars 587 = some (.scalar (buf + 96 + 32)) ∧
      (∀ v, v < 532 → next.vars v = env.vars v) ∧
      (∀ j, next.findJp j = env.findJp j) := by
  refine ⟨?next, ?rest⟩
  case rest =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · repeat' first
        | exact .refl _
        | refine .step (.letVal (by
            simp only [evalRhs, evalAtoms, evalAtom, SourceReserve.lookup_bind, ↓reduceIte,
h477, h478, h11, h527, h278, h180, h284, h504, h26, h377, h257, h161, h168, h336, h19] <;> rfl)) ?_
        | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
        | refine .step (.letCall (by
            simp only [evalRhs, evalAtoms, evalAtom, SourceReserve.lookup_bind, ↓reduceIte, h12]
            rfl)) ?_
          refine SourceHelpers.steps_trans (SourceAccountInfo.writeAccountInfo_returns _ _ _ _ _ _ _) ?_
      simp only [Create.allocationState, Create.signerState, Create.metaState,
        Create.infoState, Create.instructionState, SourceMemory.writeU64_state,
        writeU32_state, SourceInitializationTail.writeU8_state, UInt64.add_zero,
        SourceHelpers.word_mask, stateSize, SourceAccountInfo.infoMemory,
        AccountView.keyPtr, AccountView.dataPtr, AccountView.ownerPtr,
        ABI.accDataLenOffset, ABI.accIsSignerOffset, ABI.accIsWritableOffset,
        ABI.accIsExecutableOffset, ABI.accKeyOffset, ABI.accLamportsOffset,
        ABI.accDataOffset, ABI.accOwnerOffset, svmState_readU64_eq_loadBytes,
        SvmState.readU8]
      exact .refl _
    · simp only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte] <;> rfl
    · simp only [SourceReserve.lookup_bind, Nat.reduceEqDiff, ↓reduceIte] <;> rfl
    · intro v small
      simp only [SourceReserve.lookup_bind]
      have neq (n : Nat) (bound : 532 ≤ n) : v ≠ n := by
        intro eq
        exact (Nat.not_lt_of_ge bound) (eq ▸ small)
      have bounds : v ≠ 532 ∧ v ≠ 533 ∧ v ≠ 534 ∧ v ≠ 535 ∧ v ≠ 536 ∧
          v ≠ 537 ∧ v ≠ 538 ∧ v ≠ 539 ∧ v ≠ 540 ∧ v ≠ 541 ∧
          v ≠ 542 ∧ v ≠ 543 ∧ v ≠ 544 ∧ v ≠ 545 ∧ v ≠ 546 ∧
          v ≠ 547 ∧ v ≠ 548 ∧ v ≠ 549 ∧ v ≠ 550 ∧ v ≠ 551 ∧
          v ≠ 552 ∧ v ≠ 553 ∧ v ≠ 554 ∧ v ≠ 555 ∧ v ≠ 556 ∧
          v ≠ 557 ∧ v ≠ 558 ∧ v ≠ 559 ∧ v ≠ 560 ∧ v ≠ 561 ∧
          v ≠ 562 ∧ v ≠ 563 ∧ v ≠ 564 ∧ v ≠ 565 ∧ v ≠ 566 ∧
          v ≠ 567 ∧ v ≠ 568 ∧ v ≠ 569 ∧ v ≠ 570 ∧ v ≠ 571 ∧
          v ≠ 572 ∧ v ≠ 573 ∧ v ≠ 574 ∧ v ≠ 575 ∧ v ≠ 576 ∧
          v ≠ 577 ∧ v ≠ 578 ∧ v ≠ 579 ∧ v ≠ 580 ∧ v ≠ 581 ∧
          v ≠ 582 ∧ v ≠ 583 ∧ v ≠ 584 ∧ v ≠ 585 ∧ v ≠ 586 ∧
          v ≠ 587 ∧ v ≠ 588 ∧ v ≠ 589 ∧ v ≠ 590 :=
        ⟨neq 532 (by decide), neq 533 (by decide), neq 534 (by decide), neq 535 (by decide),
          neq 536 (by decide), neq 537 (by decide), neq 538 (by decide), neq 539 (by decide),
          neq 540 (by decide), neq 541 (by decide), neq 542 (by decide), neq 543 (by decide),
          neq 544 (by decide), neq 545 (by decide), neq 546 (by decide), neq 547 (by decide),
          neq 548 (by decide), neq 549 (by decide), neq 550 (by decide), neq 551 (by decide),
          neq 552 (by decide), neq 553 (by decide), neq 554 (by decide), neq 555 (by decide),
          neq 556 (by decide), neq 557 (by decide), neq 558 (by decide), neq 559 (by decide),
          neq 560 (by decide), neq 561 (by decide), neq 562 (by decide), neq 563 (by decide),
          neq 564 (by decide), neq 565 (by decide), neq 566 (by decide), neq 567 (by decide),
          neq 568 (by decide), neq 569 (by decide), neq 570 (by decide), neq 571 (by decide),
          neq 572 (by decide), neq 573 (by decide), neq 574 (by decide), neq 575 (by decide),
          neq 576 (by decide), neq 577 (by decide), neq 578 (by decide), neq 579 (by decide),
          neq 580 (by decide), neq 581 (by decide), neq 582 (by decide), neq 583 (by decide),
          neq 584 (by decide), neq 585 (by decide), neq 586 (by decide), neq 587 (by decide),
          neq 588 (by decide), neq 589 (by decide), neq 590 (by decide)⟩
      simp_all only [↓reduceIte]
    · intro j
      simp only [SourceReserve.findJp_bind]

end VaultV1.Proofs.SourceAllocationWire
