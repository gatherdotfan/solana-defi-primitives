import VaultV1.Proofs.MachineScalarReach
open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineScalarSites
open ArtifactMachine MachineScalarFacts MachineScalarCertificate

def required : Stmt → List Formula
  | .syscall _ "sol_try_find_program_address" args =>
    if args == #[503,323,445,505,501] then [.imm 514 .add64 172 96]
    else if args == #[503,258,445,505,501] then [.imm 520 .add64 172 8]
    else if args == #[534,209,212,535,536] then [.imm 530 .add64 171 8]
    else []
  | .call _ "fn_5_" _ => [.imm 600 .add64 0 96]
  | .call _ "fn_4_" args =>
    if args == #[602,228] then [.imm 602 .add64 0 104]
    else if args == #[603,229] then [.imm 603 .add64 0 136]
    else if args == #[604,231] then [.imm 604 .add64 0 168]
    else if args == #[606,530] then [.imm 606 .add64 0 200]
    else []
  | .call _ "fn_1_" args =>
    if args == #[82,61] then [.imm 82 .add64 34 40]
    else if args == #[99,100] then [.imm 99 .add64 34 8, .imm 100 .add64 35 8]
    else if args == #[103,100] then [.imm 103 .add64 34 192, .imm 100 .add64 35 8]
    else if args == #[105,106] then [.imm 105 .add64 34 96, .imm 106 .add64 0 16]
    else if args == #[108,106] then [.imm 108 .add64 34 128, .imm 106 .add64 0 16]
    else if args == #[111,106] then [.imm 111 .add64 34 160, .imm 106 .add64 0 16]
    else if args == #[595,212] then [.imm 595 .add64 0 48]
    else if args == #[285,212] then [261,273,281,285].map formula
    else if args == #[461,228] then [421,450,461].map formula
    else if args == #[463,229] then [421,450,461,463].map formula
    else if args == #[465,231] then [421,450,461,465].map formula
    else if args == #[520,505] then [.imm 520 .add64 172 8]
    else if args == #[543,535] then [.imm 543 .add64 0 16]
    else if args == #[328,309] then [.imm 328 .add64 171 40]
    else if args == #[347,309] then [.imm 347 .add64 0 48]
    else if args == #[293,228] then [261,273,275,287].map formula ++
      [.imm 293 .add64 287 100]
    else if args == #[300,229] then [261,273,275,287].map formula ++
      [.imm 300 .add64 287 133]
    else if args == #[307,231] then [261,273,275,287].map formula ++
      [.imm 307 .add64 287 166]
    else []
  | .load _ _ 264 _ => [261,263,264].map formula
  | .load _ _ 272 _ => [261,265,270,271,272].map formula
  | .load _ _ 277 _ => [261,273,277].map formula
  | .load _ _ 287 _ => [261,273,275,287].map formula
  | .load _ _ 454 _ => [421,453,454].map formula
  | .load _ _ 461 _ => [421,450,461].map formula
  | .load _ _ 522 _ => [421,522].map formula
  | _ => []

def checkStmts (fs : List Formula) : List Stmt → Bool
  | [] => true
  | s :: rest => (required s).all (fun f => fs.contains f) && checkStmts (transfer fs s) rest

theorem checked : program.entry.blocks.toList.all
    (fun b => checkStmts (facts b.id) b.stmts.toList) = true := by decide +kernel

private theorem at_prefix (fs : List Formula) (pre : List Stmt) (s : Stmt) (rest : List Stmt)
    (check : checkStmts fs (pre ++ s :: rest) = true) :
    ∀ f ∈ required s, f ∈ blockTransfer fs pre := by
  induction pre generalizing fs with
  | nil =>
    have first := (Bool.and_eq_true_iff.mp check).1
    intro f member
    exact List.contains_iff_mem.mp (List.all_eq_true.mp first f member)
  | cons a pre ih =>
    exact ih (transfer fs a) (Bool.and_eq_true_iff.mp check).2

/-- The selected formulas are established at their exact use sites, including
relations generated earlier in that same block. -/
theorem reached {x : LowerObservation.Input} {f fc saved ir env s rest}
    (reach : Reach program entryCert helperCerts x f fc 0 saved (.stmts (s :: rest)) ir env) :
    FactsHold (required s) ir := by
  rcases MachineScalarReach.reached reach with impossible | ⟨b, member, pre, equation, known⟩
  · exact False.elim (impossible rfl)
  · have check := List.all_eq_true.mp checked b member
    rw [equation] at check
    intro formula member
    exact known formula (at_prefix _ pre s rest check formula member)

end VaultV1.Proofs.MachineScalarSites
