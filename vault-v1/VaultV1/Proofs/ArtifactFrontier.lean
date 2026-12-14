import VaultV1.Program
import VaultV1.Proofs.AllocationFrontier
import LeanSVM.Compiler.LowerTraceToExpr

/-! Reify the authoritative extraction and replay at elaboration, then prove the
cursor frontier over those literal artifacts in the kernel. This is not a proof
of `SourceCorrespondence` or machine spill privacy. -/

open Lean Lean.Elab.Command LeanSVM LeanSVM.Compiler
open LowerSource LowerSemantics LowerCertificate LowerObservation
open LowerStackAlloc LowerABIEndToEnd.Cursor

namespace VaultV1.Proofs.ArtifactFrontier
open AllocationFree AllocationFrontier

private def defineLiteral (name : Name) (type value : Expr) : CommandElabM Expr := do
  liftCoreM <| addDecl (.defnDecl {name, levelParams := [], type, value, hints := .regular 0, safety := .safe})
  pure (.const name [])

private def mkListLit (type : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun x tail => mkAppN (.const ``List.cons [.zero]) #[type, x, tail])
    (mkApp (.const ``List.nil [.zero]) type)

private def mkArrayLit (type : Expr) (xs : Array Expr) : Expr :=
  mkAppN (.const ``Array.mk [.zero]) #[type, mkListLit type xs.toList]

private partial def reifyCode (cache : IO.Ref (Std.HashMap Expr Expr))
    (code : MonoCode) : CommandElabM Expr := do
  let type := toTypeExpr MonoCode
  let value ← match code with
    | .letBind v rhs body =>
      pure <| mkAppN (.const ``MonoCode.letBind []) #[toExpr v, toExpr rhs, ← reifyCode cache body]
    | .jp j ps jb body =>
      pure <| mkAppN (.const ``MonoCode.jp []) #[toExpr j, toExpr ps,
        ← reifyCode cache jb, ← reifyCode cache body]
    | .cases scrut alts default =>
      let mut alternatives := []
      for (tag, ps, body) in alts do
        let b ← reifyCode cache body
        let inner := mkAppN (.const ``Prod.mk [.zero, .zero])
          #[toTypeExpr (List MonoVar), type, toExpr ps, b]
        alternatives := alternatives ++ [mkAppN (.const ``Prod.mk [.zero, .zero])
          #[toTypeExpr Nat, toTypeExpr (List MonoVar × MonoCode), toExpr tag, inner]]
      let d ← match default with
        | none => pure <| mkApp (.const ``Option.none [.zero]) type
        | some body => pure <| mkAppN (.const ``Option.some [.zero]) #[type, ← reifyCode cache body]
      pure <| mkAppN (.const ``MonoCode.cases []) #[toExpr scrut,
        mkListLit (toTypeExpr (Nat × List MonoVar × MonoCode)) alternatives, d]
    | other => pure (toExpr other)
  let memo ← cache.get
  if let some previous := memo[value]? then return previous
  let name := `VaultV1.Proofs.ArtifactFrontier.code |>.appendIndexAfter memo.size
  let result ← defineLiteral name type value
  cache.set (memo.insert value result)
  return result

run_cmd do
  let env ← getEnv
  let program ← match lowerEntrypoint env ``VaultV1.entrypoint with
    | .ok value => pure value
    | .error error => throwError error
  let evidence ← match LowerTrace.emit env ``VaultV1.entrypoint program with
    | .ok value => pure value
    | .error error => throwError error
  let cache ← IO.mkRef ({} : Std.HashMap Expr Expr)
  let mut declarations := []
  for decl in evidence.monoProg.decls do
    declarations := declarations ++ [mkAppN (.const ``MonoDecl.mk [])
      #[toExpr decl.name, toExpr decl.params, ← reifyCode cache decl.body]]
  let _ ← defineLiteral `VaultV1.Proofs.ArtifactFrontier.source (toTypeExpr MonoProgram)
    (mkAppN (.const ``MonoProgram.mk []) #[toExpr evidence.monoProg.entry,
      mkListLit (toTypeExpr MonoDecl) declarations])
  let mut nodes := #[]
  for node in evidence.lowerCert.nodes do
    nodes := nodes.push <| mkAppN (.const ``LowerNode.mk [])
      #[toExpr node.id, ← reifyCode cache node.srcCode, toExpr node.irLoc,
        toExpr node.varMap, toExpr node.jpMap, toExpr node.callDepth?, toExpr node.rule,
        toExpr node.succs, toExpr node.kont]
  let _ ← defineLiteral `VaultV1.Proofs.ArtifactFrontier.certificate (toTypeExpr LowerCert)
    (mkAppN (.const ``LowerCert.mk []) #[mkArrayLit (toTypeExpr LowerNode) nodes,
      toExpr evidence.lowerCert.entry, toExpr evidence.lowerCert.helpers])
  let _ ← defineLiteral `VaultV1.Proofs.ArtifactFrontier.target (toTypeExpr Program) (toExpr program)
  let _ ← defineLiteral `VaultV1.Proofs.ArtifactFrontier.rodata (toTypeExpr MonoRodata) (toExpr evidence.rodata)
  let some root := findDecl evidence.monoProg evidence.monoProg.entry | throwError "missing entry"
  let .letBind 1 (.atom .erased) (.jp 2 [3] error
    (.letBind 4 (.atom (.lit (.uint64 448)))
      (.letBind 5 (.app `LeanSVM.rawStackAlloc [.var 4, .var 1]) suffix))) := root.body
      | throwError "entry allocation shape changed; re-audit frontier proof"
  let _ ← defineLiteral `VaultV1.Proofs.ArtifactFrontier.errorCode (toTypeExpr MonoCode) (← reifyCode cache error)
  let _ ← defineLiteral `VaultV1.Proofs.ArtifactFrontier.suffixCode (toTypeExpr MonoCode) (← reifyCode cache suffix)

/-- The actual extracted entrypoint begins with its sole shared workspace allocation. -/
theorem root_shape : findDecl source source.entry =
    some ⟨source.entry, [0], firstAllocation errorCode suffixCode⟩ := by rfl

theorem allocator_is_primitive : findDecl source `LeanSVM.rawStackAlloc = none := by rfl

theorem helpers_checked : checkHelpers source = true := by decide +kernel

theorem error_checked : safeCode source.entry errorCode = true := by decide +kernel

theorem suffix_checked : safeCode source.entry suffixCode = true := by decide +kernel

theorem depths_checked : checkDepths certificate = true := by decide +kernel

noncomputable def context : LowerCtx := ⟨source, rodata, target, certificate⟩

/-- No runtime cursor/frontier premise: it follows for every input from the
actual source syntax, replay certificate, and source small-step semantics. -/
theorem reachable_frontier (x : Input) : ReachableFrontierAt context x :=
  frontier (ctx := context) (error := errorCode) (suffix := suffixCode) root_shape allocator_is_primitive (AllocationFree.helpers_checked helpers_checked)
    error_checked suffix_checked depths_checked x

end VaultV1.Proofs.ArtifactFrontier
