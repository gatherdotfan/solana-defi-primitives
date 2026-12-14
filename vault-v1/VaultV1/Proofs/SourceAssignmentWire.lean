import VaultV1.Proofs.SourceAssignmentSystem
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceAssignmentWire

theorem copied_state (s : SvmState) (dst src : Ptr) :
    Create.copied s dst src = {s with mem := SourceMemory.copyMemory s.mem dst src} := by
  unfold Create.copied
  simp only [SourceMemory.writeU64_state, svmState_readU64_eq_loadBytes, SourceMemory.copyMemory]

/-- The actual Assign preparation preserves sequential aliasing and reaches the
second native syscall with exactly the authoritative source memory. -/
theorem prepares (s : SvmState) (buffer seeds sp system vault programId : Ptr)
    (env : MonoEnv) (kont : MonoKont)
    (h606 : env.vars 606 = some .erased)
    (h537 : env.vars 537 = some (.scalar (buffer + 152)))
    (h478 : env.vars 478 = some (.scalar seeds))
    (h541 : env.vars 541 = some (.scalar (buffer + 152 + 8)))
    (h278 : env.vars 278 = some (.scalar 3))
    (h535 : env.vars 535 = some (.scalar (buffer + 112)))
    (h550 : env.vars 550 = some (.scalar (buffer + 112 + 4)))
    (h106 : env.vars 106 = some (.scalar programId))
    (h554 : env.vars 554 = some (.scalar (buffer + 40)))
    (h504 : env.vars 504 = some (.scalar (AccountView.keyPtr vault)))
    (h558 : env.vars 558 = some (.scalar (buffer + 40 + 8)))
    (h26 : env.vars 26 = some (.scalar 1))
    (h563 : env.vars 563 = some (.scalar (buffer + 40 + 9)))
    (h567 : env.vars 567 = some (.scalar (buffer + 56)))
    (h12 : env.vars 12 = some (.scalar vault))
    (h533 : env.vars 533 = some (.scalar buffer))
    (h257 : env.vars 257 = some (.scalar (AccountView.keyPtr system)))
    (h574 : env.vars 574 = some (.scalar (buffer + 8)))
    (h578 : env.vars 578 = some (.scalar (buffer + 16)))
    (h19 : env.vars 19 = some (.scalar 1))
    (h582 : env.vars 582 = some (.scalar (buffer + 24)))
    (h587 : env.vars 587 = some (.scalar (buffer + 32)))
    : ∃ next,
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (.running ArtifactFrontier.code_470 env kont ⟨s.mem,s.toMeta,sp⟩)
        (.running ArtifactFrontier.code_440 next kont
          ⟨(Create.assignmentState s system vault programId seeds buffer).mem,
           (Create.assignmentState s system vault programId seeds buffer).toMeta,sp⟩) ∧
      (∀ v, v < 611 → next.vars v = env.vars v) ∧
      (∀ j, next.findJp j = env.findJp j) := by
  refine ⟨?next, ?rest⟩
  case rest =>
    refine ⟨?_, ?_, ?_⟩
    · repeat' first
        | exact .refl _
        | refine .step (.letVal (by
            simp only [evalRhs, evalAtoms, evalAtom, SourceReserve.lookup_bind, ↓reduceIte,
              h606, h537, h478, h541, h278, h535, h554, h504, h558, h26, h563,
              h533, h257, h574, h578, h19, h582, h587] <;> rfl)) ?_
        | refine SourceHelpers.steps_trans (SourceEvaluator.step_sound SourceSummary.sound (by rfl)) ?_
        | refine .step (.letCall (by
            simp only [evalRhs, evalAtoms, evalAtom, SourceReserve.lookup_bind, ↓reduceIte, h550,h106]
            rfl)) ?_
          refine SourceHelpers.steps_trans (SourceMemory.pubkeyCopy_returns _ _ _ _ _ _ _) ?_
        | refine .step (.letCall (by
            simp only [evalRhs, evalAtoms, evalAtom, SourceReserve.lookup_bind, ↓reduceIte, h567,h12]
            rfl)) ?_
          refine SourceHelpers.steps_trans (SourceAccountInfo.writeAccountInfo_returns _ _ _ _ _ _ _) ?_
      simp only [Create.assignmentState, copied_state, Create.signerState, Create.metaState,
        Create.infoState, Create.instructionState, SourceMemory.writeU64_state,
        SourceAllocationWire.writeU32_state, SourceInitializationTail.writeU8_state, UInt64.add_zero,
        SourceAccountInfo.infoMemory, AccountView.keyPtr, AccountView.dataPtr, AccountView.ownerPtr,
        ABI.accDataLenOffset, ABI.accIsSignerOffset, ABI.accIsWritableOffset,
        ABI.accIsExecutableOffset, ABI.accKeyOffset, ABI.accLamportsOffset,
        ABI.accDataOffset, ABI.accOwnerOffset, svmState_readU64_eq_loadBytes, SvmState.readU8]
      exact .refl _
    · intro v small
      simp only [SourceReserve.lookup_bind]
      have neq (n : Nat) (bound : 611 ≤ n) : v ≠ n := by
        intro eq
        exact (Nat.not_lt_of_ge bound) (eq ▸ small)
      have bounds : v ≠ 611 ∧ v ≠ 612 ∧ v ≠ 613 ∧ v ≠ 614 ∧ v ≠ 615 ∧
          v ≠ 616 ∧ v ≠ 617 ∧ v ≠ 618 ∧ v ≠ 619 ∧ v ≠ 620 ∧
          v ≠ 621 ∧ v ≠ 622 ∧ v ≠ 623 ∧ v ≠ 624 ∧ v ≠ 625 ∧
          v ≠ 626 ∧ v ≠ 627 ∧ v ≠ 628 ∧ v ≠ 629 ∧ v ≠ 630 ∧
          v ≠ 631 ∧ v ≠ 632 ∧ v ≠ 633 ∧ v ≠ 634 ∧ v ≠ 635 ∧
          v ≠ 636 ∧ v ≠ 637 ∧ v ≠ 638 ∧ v ≠ 639 ∧ v ≠ 640 ∧
          v ≠ 641 ∧ v ≠ 642 ∧ v ≠ 643 ∧ v ≠ 644 ∧ v ≠ 645 ∧
          v ≠ 646 ∧ v ≠ 647 ∧ v ≠ 648 ∧ v ≠ 649 ∧ v ≠ 650 ∧
          v ≠ 651 :=
        ⟨neq 611 (by decide), neq 612 (by decide), neq 613 (by decide), neq 614 (by decide),
          neq 615 (by decide), neq 616 (by decide), neq 617 (by decide), neq 618 (by decide),
          neq 619 (by decide), neq 620 (by decide), neq 621 (by decide), neq 622 (by decide),
          neq 623 (by decide), neq 624 (by decide), neq 625 (by decide), neq 626 (by decide),
          neq 627 (by decide), neq 628 (by decide), neq 629 (by decide), neq 630 (by decide),
          neq 631 (by decide), neq 632 (by decide), neq 633 (by decide), neq 634 (by decide),
          neq 635 (by decide), neq 636 (by decide), neq 637 (by decide), neq 638 (by decide),
          neq 639 (by decide), neq 640 (by decide), neq 641 (by decide), neq 642 (by decide),
          neq 643 (by decide), neq 644 (by decide), neq 645 (by decide), neq 646 (by decide),
          neq 647 (by decide), neq 648 (by decide), neq 649 (by decide), neq 650 (by decide),
          neq 651 (by decide)⟩
      simp_all only [↓reduceIte]
    · intro j
      simp only [SourceReserve.findJp_bind]

end VaultV1.Proofs.SourceAssignmentWire
