import VaultV1.Proofs.SourceWithdrawalComplete
import VaultV1.Proofs.SourceUnknownOpcode
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceNonCreation

/-- Every public request outside opcode 0 has actual normal-result source
correspondence, including empty input and every unknown opcode. -/
theorem correspondence (x : Input) (s : SvmState) (specs : List SerializedAccSpec) (ixLen : UInt64)
    (represented : EntrypointSemantics.InputRep x s)
    (layout : ValidSerializedInput s x.ptr specs ixLen)
    (notCreate : ixLen = 0 ∨ s.readU8 (afterAccsPtr x.ptr specs + 8) ≠ 0)
    (room : 448 < s.stackSp.toNat) (low : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (aligned : s.stackSp.toNat % 8 = 0) :
    ∃ y, MonoHalts ArtifactFrontier.source ArtifactFrontier.rodata x y ∧
      EntrypointSemantics.OutputRep x y
        (SolanaM.runEntry (entrypoint x.ptr) s).1
        (SolanaM.runEntry (entrypoint x.ptr) s).2 := by
  by_cases empty : ixLen = 0
  · subst ixLen
    apply SourceDispatch.empty_correspondence x s represented
    rw [SourceLayout.instruction_cursor layout, ← svmState_readU64_eq_loadBytes, layout.ixLenEq]
  have nonzero : s.readU8 (afterAccsPtr x.ptr specs + 8) ≠ 0 := notCreate.resolve_left empty
  by_cases withdraw : s.readU8 (afterAccsPtr x.ptr specs + 8) = 1
  · exact SourceWithdrawalComplete.correspondence x s specs ixLen represented layout withdraw room low aligned
  have length : (1 : UInt64) ≤ ixLen := by
    have natNonzero : ixLen.toNat ≠ 0 := by
      intro zero
      apply empty
      exact UInt64.toNat_inj.mp zero
    simp only [UInt64.le_iff_toNat_le]
    change 1 ≤ ixLen.toNat
    omega
  apply SourceUnknownOpcode.correspondence x s specs ixLen represented layout length
  intro small
  have natNonzero : (s.readU8 (afterAccsPtr x.ptr specs + 8)).toNat ≠ 0 := by
    intro zero
    exact nonzero (UInt8.toNat_inj.mp zero)
  have natNotOne : (s.readU8 (afterAccsPtr x.ptr specs + 8)).toNat ≠ 1 := by
    intro one
    exact withdraw (UInt8.toNat_inj.mp one)
  simp only [UInt8.le_iff_toNat_le] at small
  change (s.readU8 (afterAccsPtr x.ptr specs + 8)).toNat ≤ 1 at small
  omega

end VaultV1.Proofs.SourceNonCreation
