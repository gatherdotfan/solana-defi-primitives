import VaultV1.Proofs.SourceHelpers
import LeanSVM.Verify.Specs

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs

namespace VaultV1.Proofs.SourcePubkeyEq
open SourceHelpers

/-- LCNF may represent Bool as either a scalar tag or a nullary constructor. -/
def BoolRep (value : MonoVal) (b : Bool) : Prop :=
  value = .scalar (boolW b) ∨ value = .ctor (if b then 1 else 0) []

def keyEqual (mem : UInt64 → UInt8) (left right : Ptr) : Bool :=
  loadBytes mem left .b8 == loadBytes mem right .b8 &&
  loadBytes mem (left + 8) .b8 == loadBytes mem (right + 8) .b8 &&
  loadBytes mem (left + 16) .b8 == loadBytes mem (right + 16) .b8 &&
  loadBytes mem (left + 24) .b8 == loadBytes mem (right + 24) .b8

/-- Exact value produced by the actual extraction's four comparison paths. -/
def resultValue (mem : UInt64 → UInt8) (left right : Ptr) : MonoVal :=
  if loadBytes mem left .b8 = loadBytes mem right .b8 then
    if loadBytes mem (left + 8) .b8 = loadBytes mem (right + 8) .b8 then
      if loadBytes mem (left + 16) .b8 = loadBytes mem (right + 16) .b8 then
        .scalar (boolW (loadBytes mem (left + 24) .b8 == loadBytes mem (right + 24) .b8))
      else .ctor 0 []
    else .ctor 0 []
  else .scalar 0

/-- Actual extracted helper execution, for arbitrary pointers and memory. -/
theorem returns (left right : Ptr) (mc : MonoMach) (out : MonoVar)
    (body : MonoCode) (caller : MonoEnv) (kont : MonoKont) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running (helperBody ``pubkeyEq)
        (((MonoEnv.empty.bind 0 (.scalar left)).bind 1 (.scalar right)).bind 2 .erased)
        (.call out body caller :: kont) mc)
      (.running body (caller.bind out (okVal (resultValue mc.mem left right))) kont mc) := by
  repeat' first
    | refine .step (.letVal rfl) ?_
    | refine .step (.casesTake rfl) ?_
  change MonoStepStar _ _ (.running (.cases 9 _ _) _ _ _) _
  simp only [word_mask]
  by_cases first : loadBytes mc.mem left .b8 = loadBytes mc.mem right .b8
  · simp only [first, beq_self_eq_true, boolW, ↓reduceIte]
    refine .step (.casesTake rfl) ?_
    repeat' first
      | refine .step (.letVal rfl) ?_
      | refine .step (.casesTake rfl) ?_
    change MonoStepStar _ _ (.running (.cases 20 _ _) _ _ _) _
    simp only [word_mask]
    by_cases second : loadBytes mc.mem (left + 8) .b8 = loadBytes mc.mem (right + 8) .b8
    · simp only [second, beq_self_eq_true, boolW, ↓reduceIte]
      refine .step (.casesTake rfl) ?_
      repeat' first
        | refine .step (.letVal rfl) ?_
        | refine .step (.casesTake rfl) ?_
      change MonoStepStar _ _ (.running (.cases 30 _ _) _ _ _) _
      simp only [word_mask]
      by_cases third : loadBytes mc.mem (left + 16) .b8 = loadBytes mc.mem (right + 16) .b8
      · simp only [third, beq_self_eq_true, boolW, ↓reduceIte]
        refine .step (.casesTake rfl) ?_
        repeat' first
          | refine .step (.letVal rfl) ?_
          | refine .step (.casesTake rfl) ?_
        refine .step (.retFrame rfl) ?_
        simp only [word_mask, resultValue, first, second, third, ↓reduceIte, okVal]
        exact .refl _
      · simp only [beq_eq_false_iff_ne.mpr third, boolW, Bool.false_eq_true, ↓reduceIte]
        refine .step (.casesTake rfl) ?_
        refine .step (.letVal rfl) ?_
        refine .step (.retFrame rfl) ?_
        simp only [resultValue, first, second, third, ↓reduceIte, okVal]
        exact .refl _
    · simp only [beq_eq_false_iff_ne.mpr second, boolW, Bool.false_eq_true, ↓reduceIte]
      refine .step (.casesTake rfl) ?_
      refine .step (.letVal rfl) ?_
      refine .step (.retFrame rfl) ?_
      simp only [resultValue, first, second, ↓reduceIte, okVal]
      exact .refl _
  · simp only [beq_eq_false_iff_ne.mpr first, boolW, Bool.false_eq_true, ↓reduceIte]
    refine .step (.casesTake rfl) ?_
    refine .step (.letVal rfl) ?_
    refine .step (.retFrame rfl) ?_
    simp only [resultValue, first, ↓reduceIte, okVal]
    exact .refl _

/-- Every representation returned by the extraction means the correct Bool. -/
theorem result_rep (mem : UInt64 → UInt8) (left right : Ptr) :
    BoolRep (resultValue mem left right) (keyEqual mem left right) := by
  unfold resultValue keyEqual
  repeat' split
  all_goals simp_all [BoolRep, boolW]

/-- The matching actual Lean source result. -/
theorem source (left right : Ptr) (s : SvmState) :
    pubkeyEq left right s = .ok (keyEqual s.mem left right) s := by
  unfold pubkeyEq
  simp only [rawLoadU64, Bind.bind, Pure.pure, SolanaM.bind,
    svmState_readU64_eq_loadBytes]
  by_cases first : loadBytes s.mem left .b8 = loadBytes s.mem right .b8
  all_goals by_cases second : loadBytes s.mem (left + 8) .b8 = loadBytes s.mem (right + 8) .b8
  all_goals by_cases third : loadBytes s.mem (left + 16) .b8 = loadBytes s.mem (right + 16) .b8
  all_goals simp [keyEqual, first, second, third, SolanaM.bind, SolanaM.pure,
    rawLoadU64, svmState_readU64_eq_loadBytes]

theorem keyEqual_spec (s : SvmState) (left right : Ptr) :
    keyEqual s.mem left right = decide (LeanSVM.Verify.readPubkey s left = LeanSVM.Verify.readPubkey s right) :=
  ((LeanSVM.Verify.pubkeyEq_ok_iff ..).mp (source left right s)).1

theorem result_of_equal (s : SvmState) (left right : Ptr)
    (equal : LeanSVM.Verify.readPubkey s left = LeanSVM.Verify.readPubkey s right) :
    resultValue s.mem left right = .scalar 1 := by
  have key : keyEqual s.mem left right = true := by simp [keyEqual_spec, equal]
  simp only [keyEqual, Bool.and_eq_true_iff, beq_iff_eq] at key
  rcases key with ⟨⟨⟨first, second⟩, third⟩, fourth⟩
  simp only [resultValue, first, second, third, fourth, ↓reduceIte, beq_self_eq_true, boolW]

theorem result_of_ne (s : SvmState) (left right : Ptr)
    (different : LeanSVM.Verify.readPubkey s left ≠ LeanSVM.Verify.readPubkey s right) :
    BoolRep (resultValue s.mem left right) false := by
  have represented := result_rep s.mem left right
  simpa only [keyEqual_spec, decide_eq_false different] using represented

/-- The caller may consume either legal Bool encoding without splitting its
remaining proof into two identical continuations. -/
theorem cases_bool {env : MonoEnv} {var : MonoVar} {value : MonoVal} {b : Bool}
    (lookup : env.vars var = some value) (represented : BoolRep value b)
    (zero one : MonoCode) :
    casesTarget env var [(0, [], zero), (1, [], one)] none = some (env, if b then one else zero) := by
  rcases represented with scalar | ctor
  · subst value
    cases b
    all_goals simp [casesTarget, lookup, selectAlt, boolW, bindAll]
  · subst value
    cases b
    all_goals simp [casesTarget, lookup, selectAlt, bindAll]

end VaultV1.Proofs.SourcePubkeyEq
