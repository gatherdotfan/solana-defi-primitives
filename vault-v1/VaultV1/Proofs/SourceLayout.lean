import VaultV1.Proofs.SourceDispatch
import LeanSVM.Verify.Layout

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs

namespace VaultV1.Proofs.SourceLayout
open SourceHelpers

theorem first_account (input : Ptr) (specs : List SerializedAccSpec) :
    accPtr input specs 0 = input + 8 := by
  cases specs
  all_goals simp [accPtr, accOffsetNat]

theorem next_cursor {s : SvmState} {input : Ptr} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (layout : ValidSerializedInput s input specs ixLen) {i : Nat} (inside : i < specs.length) :
    nextCursorValue s.mem (accPtr input specs i) = accPtr input specs (i + 1) := by
  have actual := layout.nextCursor_at inside
  rw [nextCursor_source] at actual
  exact (SvmStep.ok.inj actual).1

theorem skip_accounts {s : SvmState} {input : Ptr} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (layout : ValidSerializedInput s input specs ixLen) {i : Nat} (inside : i ≤ specs.length) :
    skipValue s.mem (specs.length - i) (accPtr input specs i) = afterAccsPtr input specs := by
  have actual := layout.skipAccounts_valid i inside
  have length : (UInt64.ofNat (specs.length - i)).toNat = specs.length - i := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
    exact Nat.lt_of_le_of_lt (Nat.sub_le ..) layout.lenLt64
  rw [skipAccounts_source (specs.length - i) _ length] at actual
  exact (SvmStep.ok.inj actual).1

theorem instruction_cursor {s : SvmState} {input : Ptr} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (layout : ValidSerializedInput s input specs ixLen) :
    SourceDispatch.instructionCursor s.mem input = afterAccsPtr input specs := by
  unfold SourceDispatch.instructionCursor
  rw [← svmState_readU64_eq_loadBytes, layout.numAccsEq,
    UInt64.toNat_ofNat', Nat.mod_eq_of_lt layout.lenLt64, ← first_account input specs]
  simpa only [Nat.sub_zero] using skip_accounts layout (Nat.zero_le specs.length)

end VaultV1.Proofs.SourceLayout
