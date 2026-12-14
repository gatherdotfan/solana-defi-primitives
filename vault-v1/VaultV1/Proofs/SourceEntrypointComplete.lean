import VaultV1.Proofs.SourceCreationAllSerialized
import VaultV1.Proofs.SourceWithdrawalComplete
import VaultV1.Proofs.SourceUnknownOpcode
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceEntrypointComplete

/-- Source-to-extracted execution for every well-serialized public instruction.
Normal returns have the exact public result and memory. The creation path may
instead terminate in a native host trap, which is kept distinct from a return. -/
theorem all_outcomes (s : SvmState) (input : Ptr) (specs : List SerializedAccSpec)
    (ixLen : UInt64) (layout : ValidSerializedInput s input specs ixLen)
    (room : 448 < s.stackSp.toNat) (below : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (aligned : s.stackSp.toNat % 8 = 0) :
    (let result := SolanaM.runEntry (entrypoint input) s
     MonoHalts ArtifactFrontier.source ArtifactFrontier.rodata
       (Input.ofSvmState input s s.stackSp 0 (fun _ => False))
       ⟨result.1,result.2.mem,result.2.toMeta⟩) ∨
    ∃ error t, entrypoint input s = .err error t ∧
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (MonoState.init ArtifactFrontier.source
          (Input.ofSvmState input s s.stackSp 0 (fun _ => False))) .trapped := by
  by_cases empty : ixLen = 0
  · subst ixLen
    apply Or.inl
    have bytesEmpty : loadBytes s.mem (SourceDispatch.instructionCursor s.mem input) .b8 = 0 := by
      rw [SourceLayout.instruction_cursor layout, ← svmState_readU64_eq_loadBytes, layout.ixLenEq]
    have rejected := Dispatch.rejects_empty layout
    simp only [SolanaM.runEntry, rejected]
    have halt := SourceDispatch.empty_halts
      (Input.ofSvmState input s s.stackSp 0 (fun _ => False)) bytesEmpty
    simpa [Input.ofSvmState, Withdrawal.workspaceState, Withdrawal.workspacePointer,
      workspaceSize, SvmState.toMeta, Err.invalidInstructionData] using halt
  have length : (1 : UInt64) ≤ ixLen := by
    have nonzero : ixLen.toNat ≠ 0 := by
      intro zero
      apply empty
      apply UInt64.toNat_inj.mp
      exact zero
    simp only [UInt64.le_iff_toNat_le]
    change 1 ≤ ixLen.toNat
    omega
  by_cases create : s.readU8 (afterAccsPtr input specs + 8) = 0
  · exact SourceCreationAllSerialized.all_outcomes s input specs ixLen layout length create room below aligned
  by_cases withdraw : s.readU8 (afterAccsPtr input specs + 8) = 1
  · exact Or.inl (SourceWithdrawalComplete.all_with_layout s input specs ixLen layout withdraw room below aligned)
  apply Or.inl
  have bad : ¬ s.readU8 (afterAccsPtr input specs + 8) ≤ 1 := by
    intro small
    have h : (s.readU8 (afterAccsPtr input specs + 8)).toNat ≤ 1 := small
    have z : (s.readU8 (afterAccsPtr input specs + 8)).toNat ≠ 0 := by
      intro eq
      apply create
      exact UInt8.toNat_inj.mp eq
    have o : (s.readU8 (afterAccsPtr input specs + 8)).toNat ≠ 1 := by
      intro eq
      apply withdraw
      exact UInt8.toNat_inj.mp eq
    omega
  have cursor := SourceLayout.instruction_cursor layout
  have enough : (1 : UInt64) ≤ loadBytes s.mem
      (SourceDispatch.instructionCursor s.mem input) .b8 := by
    rw [cursor, ← svmState_readU64_eq_loadBytes, layout.ixLenEq]
    exact length
  have invalid : ¬ s.mem (SourceDispatch.instructionCursor s.mem input + 8) ≤ 1 := by
    rw [cursor]
    exact bad
  have rejected := Dispatch.rejects_unknown layout create withdraw
  simp only [SolanaM.runEntry, rejected]
  have halt := SourceUnknownOpcode.halts
    (Input.ofSvmState input s s.stackSp 0 (fun _ => False)) enough invalid
  simpa [Input.ofSvmState, Withdrawal.workspaceState, Withdrawal.workspacePointer,
    workspaceSize, SvmState.toMeta, Err.invalidInstructionData] using halt

/-- The public source theorem holds for every compiler observation choice. -/
theorem all_observations (x : Input) (s : SvmState) (specs : List SerializedAccSpec)
    (ixLen : UInt64) (represented : EntrypointSemantics.InputRep x s)
    (layout : ValidSerializedInput s x.ptr specs ixLen)
    (room : 448 < s.stackSp.toNat) (below : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (aligned : s.stackSp.toNat % 8 = 0) :
    (∃ y, MonoHalts ArtifactFrontier.source ArtifactFrontier.rodata x y ∧
      EntrypointSemantics.OutputRep x y
        (SolanaM.runEntry (entrypoint x.ptr) s).1
        (SolanaM.runEntry (entrypoint x.ptr) s).2) ∨
    ∃ error t, entrypoint x.ptr s = .err error t ∧
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (MonoState.init ArtifactFrontier.source x) .trapped := by
  rcases all_outcomes s x.ptr specs ixLen layout room below aligned with normal | ⟨error,t,source,trapped⟩
  · apply Or.inl
    refine ⟨⟨(SolanaM.runEntry (entrypoint x.ptr) s).1,
      (SolanaM.runEntry (entrypoint x.ptr) s).2.mem,
      (SolanaM.runEntry (entrypoint x.ptr) s).2.toMeta⟩, ?_,
      EntrypointSemantics.OutputRep.of_exact rfl rfl rfl⟩
    unfold MonoHalts
    rw [SourceWithdrawal.initial_of_rep _ x s represented]
    exact normal
  · apply Or.inr
    refine ⟨error,t,source,?_⟩
    rw [SourceWithdrawal.initial_of_rep _ x s represented]
    exact trapped

/-- Every successful public handler run has a matching extracted source halt;
the native-trap alternative is impossible for a successful source result. -/
theorem successful (x : Input) (s t : SvmState) (specs : List SerializedAccSpec)
    (ixLen : UInt64) (represented : EntrypointSemantics.InputRep x s)
    (layout : ValidSerializedInput s x.ptr specs ixLen)
    (room : 448 < s.stackSp.toNat) (below : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (aligned : s.stackSp.toNat % 8 = 0)
    (run : entrypoint x.ptr s = .ok () t) :
    ∃ y, MonoHalts ArtifactFrontier.source ArtifactFrontier.rodata x y ∧
      EntrypointSemantics.OutputRep x y 0 t := by
  rcases all_observations x s specs ixLen represented layout room below aligned with normal | ⟨error,u,failed,_⟩
  · simpa only [SolanaM.runEntry, run] using normal
  · rw [run] at failed
    cases failed

end VaultV1.Proofs.SourceEntrypointComplete
