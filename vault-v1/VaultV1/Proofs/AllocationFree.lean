import LeanSVM.Compiler.LowerStackAlloc

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerCertificate

namespace VaultV1.Proofs.AllocationFree

/-- The suffix cannot allocate or call back into the allocating entry declaration. -/
def safeRhs (entry : Lean.Name) : MonoRhs → Bool
  | .app fn _ => fn != `LeanSVM.rawStackAlloc && fn != entry
  | _ => true

mutual
def safeCode (entry : Lean.Name) : MonoCode → Bool
  | .letBind _ rhs body => safeRhs entry rhs && safeCode entry body
  | .jp _ _ jb body => safeCode entry jb && safeCode entry body
  | .cases _ alts default => safeAlts entry alts && safeDefault entry default
  | _ => true
def safeAlts (entry : Lean.Name) : List (Nat × List MonoVar × MonoCode) → Bool
  | [] => true
  | (_, _, body) :: rest => safeCode entry body && safeAlts entry rest
def safeDefault (entry : Lean.Name) : Option MonoCode → Bool
  | none => true
  | some body => safeCode entry body
end

inductive SafeJps (entry : Lean.Name) : List (MonoVar × MonoJp) → Prop
  | nil : SafeJps entry []
  | cons {j jp rest} : safeCode entry jp.body = true → SafeJps entry jp.jps → SafeJps entry rest →
      SafeJps entry ((j, jp) :: rest)

def SafeKont (entry : Lean.Name) (k : MonoKont) : Prop :=
  ∀ dst body env, MonoFrame.call dst body env ∈ k → safeCode entry body = true ∧ SafeJps entry env.jps

def SafeState (entry : Lean.Name) : MonoState → Prop
  | .running code env k _ => safeCode entry code = true ∧ SafeJps entry env.jps ∧ SafeKont entry k
  | _ => True

def SafeHelpers (m : MonoProgram) : Prop :=
  ∀ fn d, fn ≠ m.entry → findDecl m fn = some d → safeCode m.entry d.body = true

def checkHelpers (m : MonoProgram) : Bool :=
  m.decls.all fun d => d.name == m.entry || safeCode m.entry d.body

theorem helpers_checked {m : MonoProgram} (checked : checkHelpers m = true) : SafeHelpers m := by
  intro fn decl distinct found
  have member := List.mem_of_find?_eq_some found
  have named := List.find?_some found
  simp only [beq_iff_eq] at named
  have safe := List.all_eq_true.mp checked decl member
  simp only [Bool.or_eq_true_iff, beq_iff_eq] at safe
  rcases safe with eq | safe
  · exact False.elim (distinct (named.symm.trans eq))
  · exact safe

theorem safe_jp_member {entry jps jp j} (safe : SafeJps entry jps) (mem : (j, jp) ∈ jps) :
    safeCode entry jp.body = true ∧ SafeJps entry jp.jps := by
  induction safe with
  | nil => cases mem
  | cons body captured tail ihCaptured ihTail =>
    rcases List.mem_cons.mp mem with eq | inside
    · cases eq
      exact ⟨body, captured⟩
    · exact ihTail inside

theorem evalMemPrim_not_call (ro : MonoRodata) (fn : Lean.Name) (xs : List MonoVal)
    (mc : MonoMach) (body : MonoCode) (env : MonoEnv) :
    evalMemPrim ro fn xs mc ≠ .call body env := by
  unfold evalMemPrim
  repeat' first | (intro h; contradiction) | split

theorem evalPrim_not_call (ro : MonoRodata) (fn : Lean.Name) (xs : List MonoVal)
    (mc : MonoMach) (body : MonoCode) (env : MonoEnv) :
    evalPrim ro fn xs mc ≠ .call body env := by
  unfold evalPrim
  repeat' first | exact evalMemPrim_not_call _ _ _ _ _ _ | (intro h; contradiction) | split

theorem call_safe {m : MonoProgram} {ro : MonoRodata} {env next : MonoEnv}
    {mc : MonoMach} {rhs : MonoRhs} {body : MonoCode}
    (helpers : SafeHelpers m) (safe : safeRhs m.entry rhs = true)
    (run : evalRhs m ro env mc rhs = .call body next) :
    safeCode m.entry body = true ∧ SafeJps m.entry next.jps := by
  cases rhs with
  | atom a => simp only [evalRhs] at run; split at run <;> contradiction
  | ctor tag args => simp only [evalRhs] at run; split at run <;> contradiction
  | proj idx src =>
    simp only [evalRhs] at run
    repeat' first | contradiction | split at run
  | externCall sym args =>
    simp only [evalRhs] at run
    repeat' first | contradiction | split at run
  | app fn args =>
    simp only [evalRhs] at run
    split at run
    · contradiction
    · split at run
      next xs decl found =>
        split at run
        next e bound =>
          cases run
          have distinct : fn ≠ m.entry := by
            simpa [safeRhs] using (show (fn != m.entry) = true from (Bool.and_eq_true_iff.mp safe).2)
          refine ⟨helpers fn decl distinct found, ?_⟩
          rw [bindAll_jps _ _ _ _ bound]
          exact .nil
        next => contradiction
      next => exact False.elim (evalPrim_not_call _ _ _ _ _ _ run)

theorem safe_alts_member {entry alts tag params body}
    (safe : safeAlts entry alts = true) (mem : (tag, params, body) ∈ alts) :
    safeCode entry body = true := by
  induction alts with
  | nil => cases mem
  | cons a rest ih =>
    rcases a with ⟨tag', params', body'⟩
    simp only [safeAlts, Bool.and_eq_true_iff] at safe
    rcases List.mem_cons.mp mem with eq | inside
    · cases eq
      exact safe.1
    · exact ih safe.2 inside

theorem default_safe {entry dflt body} {e next : MonoEnv}
    (safe : safeDefault entry dflt = true) (jps : SafeJps entry e.jps)
    (run : dflt.map (e, ·) = some (next, body)) :
    safeCode entry body = true ∧ SafeJps entry next.jps := by
  cases dflt with
  | none => contradiction
  | some code =>
    cases run
    exact ⟨safe, jps⟩

theorem selected_safe {entry alts e next body tag params code fields pred}
    (safe : safeAlts entry alts = true) (jps : SafeJps entry e.jps)
    (found : alts.find? pred = some (tag, params, code))
    (run : (bindAll e params fields).map (·, code) = some (next, body)) :
    safeCode entry body = true ∧ SafeJps entry next.jps := by
  cases bound : bindAll e params fields with
  | none => simp [bound] at run
  | some env =>
    simp only [bound, Option.map_some, Option.some.injEq, Prod.mk.injEq] at run
    rcases run with ⟨rfl, rfl⟩
    exact ⟨safe_alts_member safe (List.mem_of_find?_eq_some found),
      (bindAll_jps _ _ _ _ bound) ▸ jps⟩

theorem select_safe {entry alts dflt e next body value}
    (safe : safeAlts entry alts = true) (default : safeDefault entry dflt = true)
    (jps : SafeJps entry e.jps) (run : selectAlt e alts dflt value = some (next, body)) :
    safeCode entry body = true ∧ SafeJps entry next.jps := by
  cases value with
  | scalar value =>
    simp only [selectAlt] at run
    split at run
    · exact selected_safe safe jps ‹_› run
    · exact default_safe default jps run
  | nat value =>
    simp only [selectAlt] at run
    split at run
    · exact selected_safe safe jps ‹_› run
    · exact default_safe default jps run
  | ctor tag fields =>
    simp only [selectAlt] at run
    split at run
    · exact selected_safe safe jps ‹_› run
    · exact default_safe default jps run
  | erased => exact default_safe default jps run

theorem jump_safe {entry e next j args body}
    (jps : SafeJps entry e.jps) (run : jmpTarget e j args = some (next, body)) :
    safeCode entry body = true ∧ SafeJps entry next.jps := by
  simp only [jmpTarget] at run
  split at run
  next jp found =>
    have member : (j, jp) ∈ e.jps := by
      simp only [MonoEnv.findJp] at found
      cases h : e.jps.find? (fun p => p.1 == j) with
      | none => simp [h] at found
      | some pair =>
        simp only [h, Option.map_some, Option.some.injEq] at found
        have key := List.find?_some h
        simp only [beq_iff_eq] at key
        have mem := List.mem_of_find?_eq_some h
        simpa only [← found, ← key, Prod.eta] using mem
    have selected := safe_jp_member jps member
    split at run
    next xs values =>
      cases bound : bindAll ⟨jp.vars, jp.jps⟩ jp.params xs with
      | none => simp [bound] at run
      | some env =>
        simp only [bound, Option.map_some, Option.some.injEq, Prod.mk.injEq] at run
        rcases run with ⟨rfl, rfl⟩
        exact ⟨selected.1, (bindAll_jps _ _ _ _ bound) ▸ selected.2⟩
    next => contradiction
  next => contradiction

theorem step_safe {m ro before after} (helpers : SafeHelpers m)
    (safe : SafeState m.entry before) (step : MonoStep m ro before after) :
    SafeState m.entry after := by
  cases step with
  | letVal run =>
    exact ⟨(Bool.and_eq_true_iff.mp safe.1).2, safe.2.1, safe.2.2⟩
  | letCall run =>
    have rhs := (Bool.and_eq_true_iff.mp safe.1).1
    have body := (Bool.and_eq_true_iff.mp safe.1).2
    have target := call_safe helpers rhs run
    refine ⟨target.1, target.2, ?_⟩
    intro dst code env member
    rcases List.mem_cons.mp member with eq | inside
    · cases eq
      exact ⟨body, safe.2.1⟩
    · exact safe.2.2 dst code env inside
  | jpDef =>
    exact ⟨(Bool.and_eq_true_iff.mp safe.1).2,
      .cons (Bool.and_eq_true_iff.mp safe.1).1 safe.2.1 safe.2.1, safe.2.2⟩
  | jmp run =>
    have target := jump_safe safe.2.1 run
    exact ⟨target.1, target.2, safe.2.2⟩
  | casesTake run =>
    simp only [casesTarget] at run
    split at run
    next =>
      have target := select_safe (Bool.and_eq_true_iff.mp safe.1).1
        (Bool.and_eq_true_iff.mp safe.1).2 safe.2.1 run
      exact ⟨target.1, target.2, safe.2.2⟩
    next => contradiction
  | retFrame run =>
    have target := safe.2.2 _ _ _ (List.mem_cons_self)
    refine ⟨target.1, target.2, ?_⟩
    intro dst code env member
    exact safe.2.2 dst code env (List.mem_cons_of_mem _ member)
  | letTrap | jmpTrap | casesTrap | retTop | retTopBad | retFrameBad | unreach => trivial

theorem steps_safe {m ro before after} (helpers : SafeHelpers m)
    (safe : SafeState m.entry before) (steps : MonoStepStar m ro before after) :
    SafeState m.entry after := by
  induction steps with
  | refl => exact safe
  | step step rest ih => exact ih (step_safe helpers safe step)

theorem safe_not_allocating {entry v args body env k mc}
    (safe : SafeState entry (.running (.letBind v (.app `LeanSVM.rawStackAlloc args) body) env k mc)) :
    False := by
  simpa [SafeState, safeCode, safeRhs] using safe.1

end VaultV1.Proofs.AllocationFree
