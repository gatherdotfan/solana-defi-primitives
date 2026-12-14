import VaultV1.Proofs.CompilerRent

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.LowerSyscallFraming
open LeanSVM.Compiler.LowerStackAlloc.Cursor

namespace VaultV1.Proofs.CompilerSyscalls

def rebaseStep (sp : UInt64) : SvmStep α → SvmStep α
  | .ok value s => .ok value { s with stackSp := sp }
  | .err code s => .err code { s with stackSp := sp }

theorem writeBytes_rebase (s : SvmState) (p sp : UInt64) (bytes : List UInt8) :
    { s with stackSp := sp }.writeBytes p bytes =
      { s.writeBytes p bytes with stackSp := sp } := by
  induction bytes generalizing s p with
  | nil => rfl
  | cons b bs ih => exact ih (s.writeU8 p b) (p + 1)

theorem applyPdaResult_rebase (out bump sp : UInt64) (s : SvmState)
    (found : Option (List UInt8 × UInt8)) :
    applyPdaResult out bump { s with stackSp := sp } found =
      rebaseStep sp (applyPdaResult out bump s found) := by
  cases found with
  | none => rfl
  | some result =>
    rcases result with ⟨digest, value⟩
    simp only [applyPdaResult]
    split
    · rfl
    · change SvmStep.ok (0 : UInt64) ({ s with stackSp := sp }.writeU8 bump value |>.writeBytes out digest) =
        SvmStep.ok 0 { (s.writeU8 bump value).writeBytes out digest with stackSp := sp }
      congr 1
      exact writeBytes_rebase (s.writeU8 bump value) out sp digest

theorem readBytes_rebase (s : SvmState) (p sp : UInt64) (n : Nat) :
    { s with stackSp := sp }.readBytes p n = s.readBytes p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [SvmState.readBytes]
    rw [ih]
    rfl

/-- The modeled PDA syscall never observes the allocation cursor. This includes
all invalid inputs and failure branches, not just successful derivations. -/
theorem pda_step_rebase (p n pid out bump sp : UInt64) (s : SvmState) :
    sysTryFindProgramAddress p n pid out bump { s with stackSp := sp } =
      rebaseStep sp (sysTryFindProgramAddress p n pid out bump s) := by
  unfold sysTryFindProgramAddress
  split
  · rfl
  · cases decodeSignerSeedGroup s.mem p n.toNat with
    | none => rfl
    | some seeds =>
      simp only
      split
      · rfl
      · simp only [tryFindPdaDecoded, readBytes_rebase]
        exact applyPdaResult_rebase out bump sp s (tryFindPda seeds (s.readBytes pid 32))

/-- Prerequisite for the missing compiler cursor lift; the checker is unchanged. -/
theorem pda_syscall_rebase (args : Args) (mem : Memory) (host : SvmMeta) (sp : UInt64) :
    solanaSyscallSem.call "sol_try_find_program_address" args mem { host with stackSp := sp } =
      rebaseCall sp (solanaSyscallSem.call "sol_try_find_program_address" args mem host) := by
  change (match sysTryFindProgramAddress args.1 args.2.1 args.2.2.1 args.2.2.2.1 args.2.2.2.2
      { SvmState.ofMemMeta mem host with stackSp := sp } with
    | .ok v s => some (v, s.mem, s.toMeta)
    | .err _ _ => none) = rebaseCall sp
      (match sysTryFindProgramAddress args.1 args.2.1 args.2.2.1 args.2.2.2.1 args.2.2.2.2
        (SvmState.ofMemMeta mem host) with
      | .ok v s => some (v, s.mem, s.toMeta)
      | .err _ _ => none)
  rw [pda_step_rebase]
  cases sysTryFindProgramAddress args.1 args.2.1 args.2.2.1 args.2.2.2.1 args.2.2.2.2
    (SvmState.ofMemMeta mem host) <;> rfl

end VaultV1.Proofs.CompilerSyscalls
