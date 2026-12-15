import VaultV1.Proofs.ArtifactOptimizer
open LeanSVM.Compiler LeanSVM.Compiler.OptimizeProofs
open VaultV1.Proofs.ArtifactOptimizer
namespace VaultV1.Proofs.MachineOptimizerForward0Rows
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000
def forwardRow (factMap : List (BlockId × List SymFact)) (reach : List BlockId)
    (f : Func) (pair : Block × Block) : Bool :=
  let (b, b') := pair
  (b.id == b'.id) && (b.params == b'.params) &&
  if !reach.contains b.id then true
  else
    match checkForwardStmts (lookupSymFacts factMap b.id) [] b.stmts.toList b'.stmts.toList with
    | none => false
    | some endFacts =>
      checkForwardTerm endFacts b.term b'.term &&
      b'.term.edges.all fun (tgt, args) =>
        reach.contains tgt &&
        match findBlock? f.blocks.toList tgt with
        | some tb =>
          listNoDup tb.params.toList &&
          (tb.params.size == args.size) &&
          (lookupSymFacts factMap tgt).all (checkSymFactEdgeOne endFacts tb.params.toList args.toList)
        | none => false

theorem checker_eq (f f' : Func) (factMap : List (BlockId × List SymFact))
    (reach : List BlockId) :
    checkForwardOptStep f f' factMap reach =
      ((f.params == f'.params) &&
      checkBlocksCFG f.params f.blocks.toList &&
      checkBlocksCFG f'.params f'.blocks.toList &&
      (f.blocks.size == f'.blocks.size) &&
      reach.contains 0 &&
      (lookupSymFacts factMap 0).isEmpty &&
      (List.zip f.blocks.toList f'.blocks.toList).all (forwardRow factMap reach f)) := by rfl
end VaultV1.Proofs.MachineOptimizerForward0Rows
