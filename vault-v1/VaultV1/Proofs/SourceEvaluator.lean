import VaultV1.Proofs.SourceHelpers

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation

namespace VaultV1.Proofs.SourceEvaluator

abbrev Summary := MonoRhs → MonoEnv → MonoMach → Option (MonoVal × MonoMach)

/-- A summary replaces an actual helper call only after proving its complete
execution through the real declaration and an arbitrary return continuation. -/
def SummarySound (m : MonoProgram) (ro : MonoRodata) (summary : Summary) : Prop :=
  ∀ rhs env mc code callee, evalRhs m ro env mc rhs = .call code callee →
  ∀ value post, summary rhs env mc = some (value, post) →
  ∀ dst body caller kont,
    MonoStepStar m ro (.running code callee (.call dst body caller :: kont) mc)
      (.running body (caller.bind dst value) kont post)

/-- Execute one source step, or a proved complete helper call. Missing summaries
produce no result, never a fabricated successful or aborted execution. -/
def step (m : MonoProgram) (ro : MonoRodata) (summary : Summary) : MonoState → Option MonoState
  | .running (.letBind dst rhs body) env kont mc =>
    match evalRhs m ro env mc rhs with
    | .val value post => some (.running body (env.bind dst value) kont post)
    | .call _ _ => (summary rhs env mc).map fun (value, post) =>
        .running body (env.bind dst value) kont post
    | .trap => some .trapped
  | .running (.jp j params code body) env kont mc =>
    some (.running body (env.bindJp j params code) kont mc)
  | .running (.jmp j args) env kont mc =>
    match jmpTarget env j args with
    | some (next, code) => some (.running code next kont mc)
    | none => some .trapped
  | .running (.cases var alts default) env kont mc =>
    match casesTarget env var alts default with
    | some (next, code) => some (.running code next kont mc)
    | none => some .trapped
  | .running (.ret var) env [] mc =>
    match (env.vars var).bind entryCode with
    | some rc => some (.halted ⟨rc, mc.mem, mc.host⟩)
    | none => some .trapped
  | .running (.ret var) env (.call dst body caller :: kont) mc =>
    match env.vars var with
    | some value => some (.running body (caller.bind dst value) kont mc)
    | none => some .trapped
  | .running .unreach _ _ _ => some .trapped
  | .halted _ | .trapped => none

/-- Both normal and abort outcomes retain their actual source semantics. -/
theorem step_sound {m ro summary before after}
    (sound : SummarySound m ro summary) (result : step m ro summary before = some after) :
    MonoStepStar m ro before after := by
  cases before with
  | halted | trapped => contradiction
  | running code env kont mc =>
    cases code with
    | letBind dst rhs body =>
      simp only [step] at result
      cases evaluated : evalRhs m ro env mc rhs with
      | val value post =>
        simp only [evaluated, Option.some.injEq] at result
        subst after
        exact .step (.letVal evaluated) (.refl _)
      | call code callee =>
        simp only [evaluated] at result
        cases summarized : summary rhs env mc with
        | none => simp [summarized] at result
        | some pair =>
          rcases pair with ⟨value, post⟩
          simp only [summarized, Option.map_some, Option.some.injEq] at result
          subst after
          exact .step (.letCall evaluated) (sound rhs env mc code callee evaluated
            value post summarized dst body env kont)
      | trap =>
        simp only [evaluated, Option.some.injEq] at result
        subst after
        exact .step (.letTrap evaluated) (.refl _)
    | jp j params code body =>
      cases result
      exact .step .jpDef (.refl _)
    | jmp j args =>
      simp only [step] at result
      cases target : jmpTarget env j args with
      | none =>
        simp only [target, Option.some.injEq] at result
        subst after
        exact .step (.jmpTrap target) (.refl _)
      | some pair =>
        rcases pair with ⟨next, body⟩
        simp only [target, Option.some.injEq] at result
        subst after
        exact .step (.jmp target) (.refl _)
    | cases var alts default =>
      simp only [step] at result
      cases target : casesTarget env var alts default with
      | none =>
        simp only [target, Option.some.injEq] at result
        subst after
        exact .step (.casesTrap target) (.refl _)
      | some pair =>
        rcases pair with ⟨next, body⟩
        simp only [target, Option.some.injEq] at result
        subst after
        exact .step (.casesTake target) (.refl _)
    | ret var =>
      cases kont with
      | nil =>
        simp only [step] at result
        cases code : (env.vars var).bind entryCode with
        | none =>
          simp only [code, Option.some.injEq] at result
          subst after
          exact .step (.retTopBad code) (.refl _)
        | some rc =>
          simp only [code, Option.some.injEq] at result
          subst after
          exact .step (.retTop code) (.refl _)
      | cons frame kont =>
        cases frame with
        | call dst body caller =>
          simp only [step] at result
          cases value : env.vars var with
          | none =>
            simp only [value, Option.some.injEq] at result
            subst after
            exact .step (.retFrameBad value) (.refl _)
          | some v =>
            simp only [value, Option.some.injEq] at result
            subst after
            exact .step (.retFrame value) (.refl _)
    | unreach =>
      cases result
      exact .step .unreach (.refl _)

def run (m : MonoProgram) (ro : MonoRodata) (summary : Summary) : Nat → MonoState → Option MonoState
  | _, .halted result => some (.halted result)
  | _, .trapped => some .trapped
  | 0, .running _ _ _ _ => none
  | fuel + 1, state@(.running _ _ _ _) =>
    (step m ro summary state).bind (run m ro summary fuel)

theorem run_sound {m ro summary fuel before after}
    (sound : SummarySound m ro summary) (result : run m ro summary fuel before = some after) :
    MonoStepStar m ro before after := by
  induction fuel generalizing before after with
  | zero =>
    cases before with
    | running => contradiction
    | halted | trapped => cases result; exact .refl _
  | succ fuel ih =>
    cases before with
    | halted | trapped => cases result; exact .refl _
    | running code env kont mc =>
      simp only [run] at result
      cases stepped : step m ro summary (.running code env kont mc) with
      | none => simp [stepped] at result
      | some next =>
        simp only [stepped, Option.bind_some] at result
        exact SourceHelpers.steps_trans (step_sound sound stepped) (ih result)

/-- Certified normal evaluation supplies a genuine execution witness. -/
theorem halts {m ro summary fuel x result} (sound : SummarySound m ro summary)
    (run : run m ro summary fuel (MonoState.init m x) = some (.halted result)) :
    MonoHalts m ro x result := run_sound sound run

/-- Aborted evaluation is equally explicit, not relabeled as normal return. -/
theorem aborts {m ro summary fuel x} (sound : SummarySound m ro summary)
    (run : run m ro summary fuel (MonoState.init m x) = some .trapped) :
    MonoStepStar m ro (MonoState.init m x) .trapped := run_sound sound run

end VaultV1.Proofs.SourceEvaluator
