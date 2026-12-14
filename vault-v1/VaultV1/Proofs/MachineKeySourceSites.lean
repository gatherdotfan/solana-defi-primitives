import VaultV1.Proofs.MachineKeySourceReach

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineKeySourceSites
open ArtifactMachine MachineScalarFacts MachineKeySourceCertificate

def required : Stmt → List Formula
  | .call _ "fn_1_" args =>
    ([228,229,231,530] : List VReg).filter (fun r => args.contains r) |>.map formula
  | .call _ "fn_4_" args =>
    if args == #[602,228] then [formula 228]
    else if args == #[603,229] then [formula 229]
    else if args == #[604,231] then [formula 231]
    else if args == #[606,530] then [formula 530]
    else []
  | _ => []

def checkStmts (fs : List Formula) : List Stmt → Bool
  | [] => true
  | s :: rest => (required s).all (fun f => fs.contains f) &&
      checkStmts (transfer fs s) rest

theorem checked : program.entry.blocks.toList.all
    (fun b => checkStmts (facts b.id) b.stmts.toList) = true := by decide +kernel

private theorem at_prefix (fs : List Formula) (pre : List Stmt) (s : Stmt)
    (rest : List Stmt) (check : checkStmts fs (pre ++ s :: rest) = true) :
    ∀ f ∈ required s, f ∈ blockTransfer fs pre := by
  induction pre generalizing fs with
  | nil =>
    have first := (Bool.and_eq_true_iff.mp check).1
    intro f member
    exact List.contains_iff_mem.mp (List.all_eq_true.mp first f member)
  | cons a pre ih =>
    exact ih (transfer fs a) (Bool.and_eq_true_iff.mp check).2

theorem reached {x : LowerObservation.Input} {f fc saved ir env s rest}
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (s :: rest)) ir env) : FactsHold (required s) ir := by
  rcases MachineKeySourceReach.reached reach with impossible | ⟨b, member, pre, equation, known⟩
  · exact False.elim (impossible rfl)
  · have check := List.all_eq_true.mp checked b member
    rw [equation] at check
    intro formula member
    exact known formula (at_prefix _ pre s rest check formula member)

end VaultV1.Proofs.MachineKeySourceSites
