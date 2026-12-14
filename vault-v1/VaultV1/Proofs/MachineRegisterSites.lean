import VaultV1.Proofs.MachineRegisterTable
open LeanSVM LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs LowerNarrowMask CertifiedAdmissibility
namespace VaultV1.Proofs.MachineRegisterSites
open ArtifactMachine MachineRegisterFacts MachineRegisterCertificate MachineRegisterTable

def scan (fs : List NarrowFact) : List Stmt → List (Stmt × List NarrowFact)
  | [] => []
  | s :: rest => (s, fs) :: scan (transfer fs s) rest

def required (sym : String) (args : Array VReg) : Option (List NarrowFact) :=
  if sym == "sol_invoke_signed_c" then
    if args == #[557,570,17,561,17] then some
      [.stackBase 557 (-168), .stackBase 570 (-112), .reg (.eqImm 17 1), .stackBase 561 (-16)] else none
  else if sym == "sol_try_find_program_address" then
    if args == #[503,323,445,505,501] then some
      [.stackBase 503 (-368), .reg (.eqImm 323 3), .stackBase 445 (-424),
       .stackBase 505 (-304), .stackBase 501 (-375)]
    else if args == #[503,258,445,505,501] then some
      [.stackBase 503 (-368), .reg (.eqImm 258 4), .stackBase 445 (-424),
       .stackBase 505 (-304), .stackBase 501 (-375)]
    else if args == #[534,209,212,535,536] then some
      [.stackBase 534 (-256), .reg (.eqImm 209 2), .stackBase 535 (-208), .stackBase 536 (-176)]
    else none
  else if sym == "sol_get_rent_sysvar" then some [] else none

def siteCheck (s : Stmt) (facts : List NarrowFact) : Bool :=
  match s with
  | .syscall _ sym args => match required sym args with
    | none => false
    | some needs => needs.all facts.contains
  | _ => true

/-- Every actual syscall's required constants/stack values are entailed by the
checked dataflow certificate at its exact statement position. -/
theorem checked_sites : program.entry.blocks.toList.all (fun b =>
    (scan (atBlock table b.id) b.stmts.toList).all fun (s, fs) => siteCheck s fs) = true := by
  decide +kernel

private theorem scan_prefix (fs : List NarrowFact) (pre : List Stmt) (s : Stmt) (rest : List Stmt) :
    (s, blockTransfer fs pre) ∈ scan fs (pre ++ s :: rest) := by
  induction pre generalizing fs with
  | nil => exact List.mem_cons_self
  | cons head pre ih =>
    exact List.mem_cons_of_mem _ (ih (transfer fs head))

/-- Actual reachability supplies the checked values at the call; no desired
register value or state-relation predicate is a premise. -/
theorem reached_requirements {x : LowerObservation.Input} {f : Func} {fc : FuncCert} {depth : Nat}
    {saved : List (UInt64 × Nat × Nat)} {ir : IRState} {env : SvmMeta}
    {dst : Option VReg} {sym : String} {args : Array VReg} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst sym args :: rest)) ir env) :
    ∃ needs, required sym args = some needs ∧ NarrowFactsHold needs ir := by
  have zero := (MachineReach.syscall_entry reach).2.2.1
  have invariant := MachineRegisterCertificate.reached checked reach
  rcases invariant with nonzero | ⟨b, member, pre, equation, sound⟩
  · exact False.elim (nonzero zero)
  · have atSite := scan_prefix (atBlock table b.id) pre (.syscall dst sym args) rest
    rw [← equation] at atSite
    have checkBlock := List.all_eq_true.mp checked_sites b member
    have checkSite := List.all_eq_true.mp checkBlock _ atSite
    change (match required sym args with | none => false | some needs => needs.all (blockTransfer (atBlock table b.id) pre).contains) = true at checkSite
    cases req : required sym args with
    | none => simp only [req, Bool.false_eq_true] at checkSite
    | some needs =>
      refine ⟨needs, rfl, ?_⟩
      intro fact included
      rw [req] at checkSite
      exact sound fact (List.contains_iff_mem.mp (List.all_eq_true.mp checkSite fact included))

end VaultV1.Proofs.MachineRegisterSites
