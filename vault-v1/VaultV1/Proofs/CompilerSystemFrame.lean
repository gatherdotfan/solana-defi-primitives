import VaultV1.Proofs.CompilerSystemCpi
open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.LowerSyscallFraming
open VaultV1.Proofs.CompilerSystemCpi VaultV1.Proofs.CompilerCpiMemory
namespace VaultV1.Proofs.CompilerSystemFrame

/-- Native Allocate output geometry. The bytes written to AccountInfo may be in
the source workspace; account length/data bytes are in serialized account memory. -/
structure AllocateGeometry (F : UInt64 → Prop) (acc : CpiAccountInfo) (space : UInt64) : Prop where
  infoBound : (acc.infoPtr + 16).toNat + 8 ≤ 2 ^ 64
  lengthBound : (acc.lamportsPtr + 8).toNat + 8 ≤ 2 ^ 64
  dataBound : acc.dataPtr.toNat + space.toNat ≤ 2 ^ 64
  infoSeparate : BufferSeparated (acc.infoPtr + 16) 8 F
  lengthSeparate : BufferSeparated (acc.lamportsPtr + 8) 8 F
  dataSeparate : BufferSeparated acc.dataPtr space.toNat F

/-- Every actual native Allocate outcome preserves the private frame; failure
has no effect and success uses only the proven separated output writes. -/
theorem allocation_protected (F : UInt64 → Prop) (mem : Memory) (inv : CpiInvocation)
    (acc : CpiAccountInfo) (rest : List CpiAccountInfo)
    (system : isSystemProgInv mem inv) (length : inv.dataLen ≥ 12)
    (opcode : memReadU32 mem inv.dataPtr = 8) (infos : inv.infos = acc :: rest)
    (geometry : AllocateGeometry F acc (memReadU64 mem (inv.dataPtr + 4))) :
    ∀ a, F a → (defaultCpiHandler mem inv).2 a = mem a := by
  rw [allocate_eq mem inv acc rest system length opcode infos]
  dsimp only
  split
  · exact fun _ _ => rfl
  · exact CompilerCpiMemory.allocation_protected F mem acc _ geometry.infoBound geometry.lengthBound
      geometry.dataBound geometry.infoSeparate geometry.lengthSeparate geometry.dataSeparate

/-- Every actual native Assign outcome, including no-op and rejection, preserves
private memory disjoint from the destination owner bytes. -/
theorem assignment_protected (F : UInt64 → Prop) (mem : Memory) (inv : CpiInvocation)
    (acc : CpiAccountInfo) (rest : List CpiAccountInfo)
    (system : isSystemProgInv mem inv) (length : inv.dataLen ≥ 36)
    (opcode : memReadU32 mem inv.dataPtr = 1) (infos : inv.infos = acc :: rest)
    (bound : acc.ownerPtr.toNat + 32 ≤ 2 ^ 64) (separate : BufferSeparated acc.ownerPtr 32 F) :
    ∀ a, F a → (defaultCpiHandler mem inv).2 a = mem a := by
  rw [assign_eq mem inv acc rest system length opcode infos]
  split
  · exact fun _ _ => rfl
  · split
    · exact fun _ _ => rfl
    · exact CompilerCpiMemory.assignment_protected F mem acc.ownerPtr (inv.dataPtr + 4) bound separate

end VaultV1.Proofs.CompilerSystemFrame
