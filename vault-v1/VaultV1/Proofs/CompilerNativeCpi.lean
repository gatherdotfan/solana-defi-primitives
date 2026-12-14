import VaultV1.Proofs.CompilerSystemFrame
open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.LowerSyscallFraming
open VaultV1.Proofs.CompilerCpiPrivileges
namespace VaultV1.Proofs.CompilerNativeCpi

/-- Actual native operation plus its input/output footprints. This is restricted
to the two operations emitted by Vault creation, not arbitrary callees. -/
inductive Inputs (S F : UInt64 → Prop) (s : SvmState) (inv : CpiInvocation) : Prop where
  | allocate (acc : CpiAccountInfo) (rest : List CpiAccountInfo)
      (infos : inv.infos = acc :: rest) (system : isSystemProgInv s.mem inv)
      (length : inv.dataLen ≥ 12) (opcode : memReadU32 s.mem inv.dataPtr = 8)
      (programVisible : KeyVisible S inv.progKeyPtr) (ownerVisible : KeyVisible S acc.ownerPtr)
      (opcodeVisible : WordVisible S inv.dataPtr) (spaceVisible : WordVisible S (inv.dataPtr + 4))
      (geometry : CompilerSystemFrame.AllocateGeometry F acc (memReadU64 s.mem (inv.dataPtr + 4))) : Inputs S F s inv
  | assign (acc : CpiAccountInfo) (rest : List CpiAccountInfo)
      (infos : inv.infos = acc :: rest) (system : isSystemProgInv s.mem inv)
      (length : inv.dataLen ≥ 36) (opcode : memReadU32 s.mem inv.dataPtr = 1)
      (programVisible : KeyVisible S inv.progKeyPtr) (ownerVisible : KeyVisible S acc.ownerPtr)
      (opcodeVisible : WordVisible S inv.dataPtr) (newOwnerVisible : KeyVisible S (inv.dataPtr + 4))
      (dataVisible : BytesVisible S acc.dataPtr acc.dataLen.toNat)
      (copyVisible : ∀ off : Nat, off < 32 → ¬ S (inv.dataPtr + 4 + UInt64.ofNat off))
      (bound : acc.ownerPtr.toNat + 32 ≤ 2 ^ 64) (separate : BufferSeparated acc.ownerPtr 32 F) : Inputs S F s inv

/-- Output agreement follows from actual native inputs, without a successful
invocation, requested authorization or proposed-output premise. -/
theorem proposals_agree (S F : UInt64 → Prop) (s t : SvmState) (inv : CpiInvocation)
    (agree : MemAgreeOutside S s.mem t.mem) (privileges : Visible S s inv)
    (inputs : Inputs S F s inv) :
    (defaultCpiHandler s.mem inv).1 = (defaultCpiHandler t.mem inv).1 ∧
      MemAgreeOutside S (defaultCpiHandler s.mem inv).2 (defaultCpiHandler t.mem inv).2 := by
  cases inputs with
  | allocate acc rest infos system length opcode program owner op space geometry =>
    exact CompilerSystemCpi.allocation_agree S s t inv acc rest agree privileges
      program owner op space system length opcode infos
  | assign acc rest infos system length opcode program owner op newOwner data copy bound separate =>
    exact CompilerSystemCpi.assignment_agree S s t inv acc rest agree privileges
      program owner op newOwner data copy system length opcode infos

/-- The second memory's native execution preserves reserved bytes even though
its compiler-private input bytes may differ arbitrarily. -/
theorem other_protected (S F : UInt64 → Prop) (s t : SvmState) (inv : CpiInvocation)
    (agree : MemAgreeOutside S s.mem t.mem) (inputs : Inputs S F s inv) :
    ∀ a, F a → (defaultCpiHandler t.mem inv).2 a = t.mem a := by
  cases inputs with
  | allocate acc rest infos system length opcode program owner op space geometry =>
    have programEq := zero_key_agree S s t inv.progKeyPtr agree program
    have systemT : isSystemProgInv t.mem inv := by
      change memIsZero32 t.mem inv.progKeyPtr = true
      rw [← programEq]
      exact system
    have opcodeEq := CompilerSystemCpi.opcode_agree S s t inv.dataPtr agree op
    have spaceEq := readWord_agree S s t (inv.dataPtr + 4) agree space
    change memReadU64 s.mem (inv.dataPtr + 4) = memReadU64 t.mem (inv.dataPtr + 4) at spaceEq
    rw [spaceEq] at geometry
    exact CompilerSystemFrame.allocation_protected F t.mem inv acc rest systemT length
      (opcodeEq ▸ opcode) infos geometry
  | assign acc rest infos system length opcode program owner op newOwner data copy bound separate =>
    have programEq := zero_key_agree S s t inv.progKeyPtr agree program
    have systemT : isSystemProgInv t.mem inv := by
      change memIsZero32 t.mem inv.progKeyPtr = true
      rw [← programEq]
      exact system
    have opcodeEq := CompilerSystemCpi.opcode_agree S s t inv.dataPtr agree op
    exact CompilerSystemFrame.assignment_protected F t.mem inv acc rest systemT length
      (opcodeEq ▸ opcode) infos bound separate

end VaultV1.Proofs.CompilerNativeCpi
