import VaultV1.Proofs.SourceCreationParser
import VaultV1.Proofs.SourceCreationThroughConfiguration
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceCreationParsedTerminal

/-- Full agreement of the real public creation entrypoint with its extracted
source from valid serialized eight-account input. Every normal return has the
exact authoritative result and memory; a native-host abort remains a trap. -/
theorem public_relates (s : SvmState) (input : Ptr) (specs : List SerializedAccSpec)
    (layout : ValidSerializedInput s input specs 2) (count : specs.length = 8)
    (opcode : s.readU8 (afterAccsPtr input specs + 8) = 0)
    (nondup : ∀ i, i < 8 → s.mem (accPtr input specs i) = ABI.nonDupMarker)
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
  obtain ⟨env,parser,parsed,⟨funds,fundsJoin⟩⟩ :=
    SourceCreationParser.prepares_with_funds_join s input specs layout count opcode nondup
  let buffer := Withdrawal.workspacePointer s
  let state := Withdrawal.workspaceState s
  let ix := afterAccsPtr input specs + 8
  have geometry := Withdrawal.workspace_geometry s room below aligned
  have admission : SourceCreationAdmission.Ready env
      (accPtr input specs 0) (accPtr input specs 1)
      (accPtr input specs 3) (accPtr input specs 4) (accPtr input specs 5)
      (accPtr input specs 6) (accPtr input specs 7) (ix + 2) := by
    constructor
    · exact parsed.h12
    · exact parsed.h103
    · exact parsed.h109
    · exact parsed.h28
    · exact parsed.h45
    · exact parsed.h19
    · exact parsed.h48
    · exact parsed.h51
    · exact parsed.h11
    · exact parsed.h57
    · exact parsed.h73
    · exact parsed.h72
    · exact parsed.h106
    · exact parsed.h26
    · exact parsed.h54
    · exact parsed.h39
  have sourceEq := SourceCreationModel.source_with_layout s input specs layout count opcode nondup
  rcases SourceCreationThroughConfiguration.body_relates state buffer buffer
    (accPtr input specs 0) (accPtr input specs 1) (accPtr input specs 2)
    (accPtr input specs 3) (accPtr input specs 4) (accPtr input specs 5)
    (accPtr input specs 6) (accPtr input specs 7) ix (ix + 2)
    env funds admission parsed.h42 parsed.h105 parsed.h6 fundsJoin geometry.1
    (by
      have h : buffer.toNat + 24 ≤ ACC_MEM_LO.toNat := geometry.2.1
      omega) geometry.2.2 with normal | ⟨error,t,failed,trapped⟩
  · apply Or.inl
    have result : SolanaM.runEntry (entrypoint input) s =
        SolanaM.runEntry (SourceCreationModel.body buffer
          (accPtr input specs 0) (accPtr input specs 1) (accPtr input specs 2)
          (accPtr input specs 3) (accPtr input specs 4) (accPtr input specs 5)
          (accPtr input specs 6) (accPtr input specs 7) ix (ix + 2)) state := by
      unfold SolanaM.runEntry
      rw [sourceEq]
    change MonoStepStar _ _ _ (.halted ⟨_,_,_⟩)
    rw [result]
    exact SourceHelpers.steps_trans parser normal
  · exact Or.inr ⟨error,t,sourceEq.trans failed,
      SourceHelpers.steps_trans parser trapped⟩

end VaultV1.Proofs.SourceCreationParsedTerminal
