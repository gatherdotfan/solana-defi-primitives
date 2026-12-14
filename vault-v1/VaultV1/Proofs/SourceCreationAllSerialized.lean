import VaultV1.Proofs.SourceCreationCount
import VaultV1.Proofs.SourceCreationDuplicate
import VaultV1.Proofs.SourceCreationLength
import VaultV1.Proofs.SourceCreationParsedTerminal
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceCreationAllSerialized

/-- Every well-serialized creation opcode, including wrong account count,
duplicate slots and wrong instruction size, matches the authoritative public
result or preserves an actual native-host trap. -/
theorem all_outcomes (s : SvmState) (input : Ptr) (specs : List SerializedAccSpec)
    (ixLen : UInt64) (layout : ValidSerializedInput s input specs ixLen)
    (length : (1 : UInt64) ≤ ixLen)
    (opcode : s.readU8 (afterAccsPtr input specs + 8) = 0)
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
  by_cases count : specs.length = 8
  · by_cases duplicate : ∃ i, i < 8 ∧ s.mem (accPtr input specs i) ≠ ABI.nonDupMarker
    · exact Or.inl (SourceCreationDuplicate.rejected_with_layout s input specs ixLen
        layout length count duplicate opcode)
    · have nondup : ∀ i, i < 8 → s.mem (accPtr input specs i) = ABI.nonDupMarker := by
        intro i inside
        by_cases equal : s.mem (accPtr input specs i) = ABI.nonDupMarker
        · exact equal
        · exact False.elim (duplicate ⟨i,inside,equal⟩)
      by_cases size : ixLen = 2
      · subst ixLen
        exact SourceCreationParsedTerminal.public_relates s input specs layout count
          opcode nondup room below aligned
      · exact Or.inl (SourceCreationLength.rejected_with_layout s input specs ixLen
          layout length count size opcode)
  · exact Or.inl (SourceCreationCount.rejected_with_layout s input specs ixLen
      layout length count opcode)

end VaultV1.Proofs.SourceCreationAllSerialized
