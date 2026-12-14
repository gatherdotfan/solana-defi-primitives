import VaultV1.Proofs.SourceEvaluator
import VaultV1.Proofs.SourcePubkeyEq
import VaultV1.Proofs.SourceZeroWords
import VaultV1.Proofs.SourceAccountInfo

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation

namespace VaultV1.Proofs.SourceSummary
open SourceHelpers

/-- The seven actual outlined declarations, with precise argument and return
representations. Every unsupported shape remains explicitly unavailable. -/
def summary : SourceEvaluator.Summary := fun rhs env mc =>
  match rhs with
  | .app fn args =>
    if fn == ``VaultV1.retainedReserve then
      match evalAtoms env args with
      | some [.scalar raw] => some (.scalar (retainedReserve raw), mc)
      | _ => none
    else if fn == ``AccountView.nextCursor then
      match evalAtoms env args with
      | some [.scalar acc, .erased] => some (okVal (.scalar (nextCursorValue mc.mem acc)), mc)
      | _ => none
    else if fn == ``Input.skipAccounts then
      match evalAtoms env args with
      | some [.scalar cursor, .scalar count, .erased] =>
        some (okVal (.scalar (skipValue mc.mem count.toNat cursor)), mc)
      | _ => none
    else if fn == ``pubkeyEq then
      match evalAtoms env args with
      | some [.scalar left, .scalar right, .erased] =>
        some (okVal (SourcePubkeyEq.resultValue mc.mem left right), mc)
      | _ => none
    else if fn == ``pubkeyCopy then
      match evalAtoms env args with
      | some [.scalar dst, .scalar src, .erased] =>
        some (okVal .erased, { mc with mem := SourceMemory.copyMemory mc.mem dst src })
      | _ => none
    else if fn == ``CPI.zeroWords then
      match evalAtoms env args with
      | some [.scalar base, .scalar off, .scalar count, .erased] =>
        some (okVal (.ctor 0 []), { mc with mem := SourceZeroWords.zeroMemory count.toNat mc.mem base off })
      | _ => none
    else if fn == ``CPI.writeAccountInfo then
      match evalAtoms env args with
      | some [.scalar info, .scalar acc, .erased] =>
        some (okVal .erased, { mc with mem := SourceAccountInfo.infoMemory mc.mem info acc })
      | _ => none
    else none
  | _ => none

/-- All summaries are derived from actual helper executions, not added as
semantics axioms or assumed to return a desired value. -/
theorem sound : SourceEvaluator.SummarySound ArtifactFrontier.source ArtifactFrontier.rodata summary := by
  intro rhs env mc code callee call value post summarized dst body caller kont
  cases rhs with
  | atom | ctor | proj | externCall => contradiction
  | app fn args =>
    simp only [summary] at summarized
    split at summarized
    next named =>
      have name : fn = ``VaultV1.retainedReserve := by simpa using named
      subst fn
      split at summarized
      next raw arguments =>
        simp only [evalRhs, arguments] at call
        change RhsOut.call (helperBody ``VaultV1.retainedReserve)
          (MonoEnv.empty.bind 0 (.scalar raw)) = .call code callee at call
        cases call
        cases summarized
        exact retainedReserve_returns raw mc dst body caller kont
      next => contradiction
    next =>
      split at summarized
      next named =>
        have name : fn = ``AccountView.nextCursor := by simpa using named
        subst fn
        split at summarized
        next acc arguments =>
          simp only [evalRhs, arguments] at call
          change RhsOut.call (helperBody ``AccountView.nextCursor)
            ((MonoEnv.empty.bind 0 (.scalar acc)).bind 1 .erased) = .call code callee at call
          cases call
          cases summarized
          exact nextCursor_returns acc mc dst body caller kont
        next => contradiction
      next =>
        split at summarized
        next named =>
          have name : fn = ``Input.skipAccounts := by simpa using named
          subst fn
          split at summarized
          next cursor count arguments =>
            simp only [evalRhs, arguments] at call
            change RhsOut.call (helperBody ``Input.skipAccounts)
              (((MonoEnv.empty.bind 0 (.scalar cursor)).bind 1 (.scalar count)).bind 2 .erased) =
                .call code callee at call
            cases call
            cases summarized
            exact skipAccounts_returns count.toNat count rfl cursor mc dst body caller kont
          next => contradiction
        next =>
          split at summarized
          next named =>
            have name : fn = ``pubkeyEq := by simpa using named
            subst fn
            split at summarized
            next left right arguments =>
              simp only [evalRhs, arguments] at call
              change RhsOut.call (helperBody ``pubkeyEq)
                (((MonoEnv.empty.bind 0 (.scalar left)).bind 1 (.scalar right)).bind 2 .erased) =
                  .call code callee at call
              cases call
              cases summarized
              exact SourcePubkeyEq.returns left right mc dst body caller kont
            next => contradiction
          next =>
            split at summarized
            next named =>
              have name : fn = ``pubkeyCopy := by simpa using named
              subst fn
              split at summarized
              next target source arguments =>
                simp only [evalRhs, arguments] at call
                change RhsOut.call (helperBody ``pubkeyCopy)
                  (((MonoEnv.empty.bind 0 (.scalar target)).bind 1 (.scalar source)).bind 2 .erased) =
                    .call code callee at call
                cases call
                cases summarized
                exact SourceMemory.pubkeyCopy_returns target source mc dst body caller kont
              next => contradiction
            next =>
              split at summarized
              next named =>
                have name : fn = ``CPI.zeroWords := by simpa using named
                subst fn
                split at summarized
                next base off count arguments =>
                  simp only [evalRhs, arguments] at call
                  change RhsOut.call (helperBody ``CPI.zeroWords)
                    ((((MonoEnv.empty.bind 0 (.scalar base)).bind 1 (.scalar off)).bind 2 (.scalar count)).bind 3 .erased) =
                      .call code callee at call
                  cases call
                  cases summarized
                  exact SourceZeroWords.zeroWords_returns count.toNat count rfl base off mc dst body caller kont
                next => contradiction
              next =>
                split at summarized
                next named =>
                  have name : fn = ``CPI.writeAccountInfo := by simpa using named
                  subst fn
                  split at summarized
                  next info acc arguments =>
                    simp only [evalRhs, arguments] at call
                    change RhsOut.call (helperBody ``CPI.writeAccountInfo)
                      (((MonoEnv.empty.bind 0 (.scalar info)).bind 1 (.scalar acc)).bind 2 .erased) =
                        .call code callee at call
                    cases call
                    cases summarized
                    exact SourceAccountInfo.writeAccountInfo_returns info acc mc dst body caller kont
                  next => contradiction
                next => contradiction

end VaultV1.Proofs.SourceSummary
