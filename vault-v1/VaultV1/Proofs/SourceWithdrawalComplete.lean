import VaultV1.Proofs.SourceWithdrawalAllRent
import VaultV1.Proofs.SourceWithdrawalRejected
import VaultV1.Proofs.SourceWithdrawalCount
import VaultV1.Proofs.SourceWithdrawalLength
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceWithdrawalComplete

/-- Actual source-to-Mono correspondence for every serialized withdrawal request.
No authorization, supported-Rent, funding, success, or halting assumption occurs.
The runtime stack bounds ensure that the one Rent output buffer is valid. -/
theorem all_with_layout (s : SvmState) (input : Ptr) (specs : List SerializedAccSpec) (ixLen : UInt64)
    (layout : ValidSerializedInput s input specs ixLen)
    (opcode : s.readU8 (afterAccsPtr input specs + 8) = 1)
    (room : 448 < s.stackSp.toNat) (low : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (aligned : s.stackSp.toNat % 8 = 0) :
    let result := SolanaM.runEntry (entrypoint input) s
    MonoHalts ArtifactFrontier.source ArtifactFrontier.rodata
      (Input.ofSvmState input s s.stackSp 0 (fun _ => False))
      ⟨result.1, result.2.mem, result.2.toMeta⟩ := by
  by_cases empty : ixLen = 0
  · subst ixLen
    have bytesEmpty : loadBytes s.mem (SourceDispatch.instructionCursor s.mem input) .b8 = 0 := by
      rw [SourceLayout.instruction_cursor layout, ← svmState_readU64_eq_loadBytes, layout.ixLenEq]
    have rejected := Dispatch.rejects_empty layout
    simp only [SolanaM.runEntry, rejected]
    exact SourceDispatch.empty_halts _ bytesEmpty
  have length : (1 : UInt64) ≤ ixLen := by
    have nonzero : ixLen.toNat ≠ 0 := by
      intro zero
      apply empty
      apply UInt64.toNat_inj.mp
      exact zero
    simp only [UInt64.le_iff_toNat_le]
    change 1 ≤ ixLen.toNat
    omega
  by_cases count : specs.length = 3
  · by_cases size : ixLen = 9
    · subst ixLen
      by_cases policy : WithdrawalValidation.Conditions s (accPtr input specs 0)
        (accPtr input specs 1) (accPtr input specs 2) (afterAccsPtr input specs + 8 + 9)
      · exact SourceWithdrawalAllRent.authorized_all_rent_with_layout s input specs layout count opcode policy room low aligned
      · exact SourceWithdrawalRejected.rejected_with_layout s input specs layout count opcode policy
    · exact SourceWithdrawalLength.rejected_with_layout s input specs ixLen layout length count size opcode
  · exact SourceWithdrawalCount.rejected_with_layout s input specs ixLen layout length count opcode

/-- Full pointwise compiler-input/output bridge for opcode 1, including all
validation, instruction-shape, Rent-policy, and arithmetic rejection paths. -/
theorem correspondence (x : Input) (s : SvmState) (specs : List SerializedAccSpec) (ixLen : UInt64)
    (represented : EntrypointSemantics.InputRep x s)
    (layout : ValidSerializedInput s x.ptr specs ixLen)
    (opcode : s.readU8 (afterAccsPtr x.ptr specs + 8) = 1)
    (room : 448 < s.stackSp.toNat) (low : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (aligned : s.stackSp.toNat % 8 = 0) :
    ∃ y, MonoHalts ArtifactFrontier.source ArtifactFrontier.rodata x y ∧
      EntrypointSemantics.OutputRep x y
        (SolanaM.runEntry (entrypoint x.ptr) s).1
        (SolanaM.runEntry (entrypoint x.ptr) s).2 := by
  refine ⟨⟨(SolanaM.runEntry (entrypoint x.ptr) s).1,
    (SolanaM.runEntry (entrypoint x.ptr) s).2.mem,
    (SolanaM.runEntry (entrypoint x.ptr) s).2.toMeta⟩,
    ?_, EntrypointSemantics.OutputRep.of_exact rfl rfl rfl⟩
  unfold MonoHalts
  rw [SourceWithdrawal.initial_of_rep _ x s represented]
  exact all_with_layout s x.ptr specs ixLen layout opcode room low aligned

end VaultV1.Proofs.SourceWithdrawalComplete
