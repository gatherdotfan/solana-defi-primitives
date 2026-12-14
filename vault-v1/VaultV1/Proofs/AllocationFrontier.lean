import VaultV1.Proofs.AllocationFree
import LeanSVM.Compiler.LowerCursorCore

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerCertificate LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.LowerStackAlloc LeanSVM.Compiler.LowerABIEndToEnd.Cursor

namespace VaultV1.Proofs.AllocationFrontier
open AllocationFree

def firstAllocation (error suffix : MonoCode) : MonoCode :=
  .letBind 1 (.atom .erased)
    (.jp 2 [3] error
      (.letBind 4 (.atom (.lit (.uint64 448)))
        (.letBind 5 (.app `LeanSVM.rawStackAlloc [.var 4, .var 1]) suffix)))

def BeforeOrAfter (entry : Lean.Name) (x : Input) : MonoState → Prop
  | .running code env k mc => mc.sp = x.initStackSp ∨ SafeState entry (.running code env k mc)
  | _ => True

theorem steps_det_cons {m ro s a b} (step : MonoStep m ro s a)
    (steps : MonoStepStar m ro s b) : b = s ∨ MonoStepStar m ro a b := by
  cases steps with
  | refl => exact Or.inl rfl
  | step first rest =>
    cases monoStep_deterministic step first
    exact Or.inr rest

theorem reachable_before_or_after {m : MonoProgram} {ro error suffix}
    (root : findDecl m m.entry = some ⟨m.entry, [0], firstAllocation error suffix⟩)
    (primitive : findDecl m `LeanSVM.rawStackAlloc = none)
    (helpers : SafeHelpers m) (errorSafe : safeCode m.entry error = true)
    (suffixSafe : safeCode m.entry suffix = true)
    (x : Input) (s : MonoState) (reach : MonoStepStar m ro (MonoState.init m x) s) :
    BeforeOrAfter m.entry x s := by
  let e0 := MonoEnv.empty.bind 0 (.scalar x.ptr)
  let e1 := e0.bind 1 .erased
  let e2 := e1.bindJp 2 [3] error
  let e3 := e2.bind 4 (.scalar 448)
  let e4 := e3.bind 5 (okVal (.scalar (x.initStackSp - 448)))
  let mc : MonoMach := ⟨x.initMem, x.hostState, x.initStackSp⟩
  let mc' : MonoMach := { mc with sp := x.initStackSp - 448, host := { mc.host with stackSp := x.initStackSp - 448 } }
  have init : MonoState.init m x = .running (firstAllocation error suffix) e0 [] mc := by
    simp [MonoState.init, root, bindAll, e0, mc]
  rw [init] at reach
  have step1 : MonoStep m ro (.running (firstAllocation error suffix) e0 [] mc)
      (.running (.jp 2 [3] error (.letBind 4 (.atom (.lit (.uint64 448)))
        (.letBind 5 (.app `LeanSVM.rawStackAlloc [.var 4, .var 1]) suffix))) e1 [] mc) :=
    .letVal rfl
  rcases steps_det_cons step1 reach with rfl | reach
  · exact Or.inl rfl
  have step2 : MonoStep m ro
      (.running (.jp 2 [3] error (.letBind 4 (.atom (.lit (.uint64 448)))
        (.letBind 5 (.app `LeanSVM.rawStackAlloc [.var 4, .var 1]) suffix))) e1 [] mc)
      (.running (.letBind 4 (.atom (.lit (.uint64 448)))
        (.letBind 5 (.app `LeanSVM.rawStackAlloc [.var 4, .var 1]) suffix)) e2 [] mc) := .jpDef
  rcases steps_det_cons step2 reach with rfl | reach
  · exact Or.inl rfl
  have step3 : MonoStep m ro
      (.running (.letBind 4 (.atom (.lit (.uint64 448)))
        (.letBind 5 (.app `LeanSVM.rawStackAlloc [.var 4, .var 1]) suffix)) e2 [] mc)
      (.running (.letBind 5 (.app `LeanSVM.rawStackAlloc [.var 4, .var 1]) suffix) e3 [] mc) :=
    .letVal rfl
  rcases steps_det_cons step3 reach with rfl | reach
  · exact Or.inl rfl
  have step4 : MonoStep m ro
      (.running (.letBind 5 (.app `LeanSVM.rawStackAlloc [.var 4, .var 1]) suffix) e3 [] mc)
      (.running suffix e4 [] mc') := by
    apply MonoStep.letVal
    simp only [evalRhs, evalAtoms, evalAtom, e3, e2, e1, e0, MonoEnv.bind,
      MonoEnv.bindJp, MonoEnv.empty]
    rw [primitive]
    rfl
  rcases steps_det_cons step4 reach with rfl | reach
  · exact Or.inl rfl
  have safe : SafeState m.entry (.running suffix e4 [] mc') := by
    refine ⟨suffixSafe, .cons errorSafe .nil .nil, ?_⟩
    intro dst body env member
    cases member
  have finalSafe := steps_safe helpers safe reach
  cases s with
  | running code env k mc => exact Or.inr finalSafe
  | halted | trapped => trivial

def zeroAllocationDepth (n : LowerNode) : Bool :=
  match n.srcCode with
  | .letBind _ (.app fn _) _ => fn != `LeanSVM.rawStackAlloc || n.callDepth? == some 0
  | _ => true

def checkDepths (cert : LowerCert) : Bool := cert.nodes.toList.all zeroAllocationDepth

theorem site_shape {ctx n site} (present : nodeSite? ctx n = some site) :
    ∃ v args body, n.srcCode = .letBind v (.app `LeanSVM.rawStackAlloc args) body := by
  simp only [nodeSite?, nodeSiteWithFacts?] at present
  split at present
  next v fn size state body code =>
    split at present
    next different => simp at present
    next same =>
      have equal : fn = `LeanSVM.rawStackAlloc := by simpa using same
      subst fn
      exact ⟨v, [size, state], body, code⟩
  next => contradiction

theorem checked_depth_zero {ctx : LowerCtx} {n site d}
    (checked : checkDepths ctx.cert = true) (member : n ∈ ctx.cert.nodes.toList)
    (present : nodeSite? ctx n = some site) (depth : n.callDepth? = some d) : d = 0 := by
  have node := List.all_eq_true.mp checked n member
  obtain ⟨v, args, body, code⟩ := site_shape present
  simpa [zeroAllocationDepth, code, depth] using node

theorem frontier {ctx : LowerCtx} {error suffix}
    (root : findDecl ctx.source ctx.source.entry =
      some ⟨ctx.source.entry, [0], firstAllocation error suffix⟩)
    (primitive : findDecl ctx.source `LeanSVM.rawStackAlloc = none)
    (helpers : SafeHelpers ctx.source) (errorSafe : safeCode ctx.source.entry error = true)
    (suffixSafe : safeCode ctx.source.entry suffix = true)
    (depths : checkDepths ctx.cert = true) (x : Input) : ReachableFrontierAt ctx x := by
  intro state reach code env k mc stateEq n member codeEq site present depth depthEq
  have classified := reachable_before_or_after root primitive helpers errorSafe suffixSafe x state reach
  subst state
  rcases classified with before | after
  · have zero := checked_depth_zero depths member present depthEq
    simpa [zero] using before
  · obtain ⟨v, args, body, shape⟩ := site_shape present
    rw [← codeEq, shape] at after
    exact False.elim (safe_not_allocating after)

end VaultV1.Proofs.AllocationFrontier
