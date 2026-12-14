import VaultV1.Proofs.MachineEarlyProgramPointerSeeds
open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineEarlyProgramPointerCertificate
open ArtifactMachine MachineEarlyProgramPointerSeeds

/-- Offline-inferred program-pointer provenance table, checked against the actual CFG. -/
def tracked : List VReg := [48,61]

def groups : List (List BlockId × List VReg) :=
  [([27,29,31,33], [48]), ([36,38,40,42,43,45,47], [48,61])]

def facts (bid : BlockId) : List VReg :=
  ((groups.flatMap fun (ids, regs) => ids.map fun id => (id,regs)).lookup bid).getD []

def output (bid : BlockId) : List VReg :=
  if bid = 24 then [48] else if bid = 33 then [48,61] else facts bid

def checkBlock (b : Block) : Bool :=
  (facts b.id).all (fun r => tracked.contains r) &&
  b.params.toList.all (fun r => !tracked.contains r) &&
  (facts b.id).all (fun r => b.stmts.toList.all (fun s => s.defReg? != some r)) &&
  b.term.succs.toList.all (fun target => (facts target).all (fun r => (output b.id).contains r))

theorem checked : facts 0 = [] ∧ program.entry.blocks.toList.all checkBlock = true := by decide +kernel

theorem selected (b : Block) (member : b ∈ program.entry.blocks.toList)
    (r : VReg) (fact : r ∈ facts b.id) : r ∈ tracked := by
  have h := List.all_eq_true.mp checked.2 b member
  have hsel := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).1
  exact List.contains_iff_mem.mp (List.all_eq_true.mp hsel r fact)

theorem parameters (b : Block) (member : b ∈ program.entry.blocks.toList)
    (r : VReg) (trackedMember : r ∈ tracked) : r ∉ b.params.toList := by
  have h := List.all_eq_true.mp checked.2 b member
  have hp := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).2
  intro member
  have bad := List.all_eq_true.mp hp r member
  rw [List.contains_iff_mem.mpr trackedMember] at bad
  cases bad

theorem no_definitions (b : Block) (member : b ∈ program.entry.blocks.toList)
    (r : VReg) (fact : r ∈ facts b.id) (s : Stmt) (statement : s ∈ b.stmts.toList) :
    s.defReg? ≠ some r := by
  have h := List.all_eq_true.mp checked.2 b member
  have hd := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  simpa using List.all_eq_true.mp (List.all_eq_true.mp hd r fact) s statement

theorem edge (b : Block) (member : b ∈ program.entry.blocks.toList)
    (target : BlockId) (successor : target ∈ b.term.succs.toList)
    (r : VReg) (fact : r ∈ facts target) : r ∈ output b.id := by
  have h := List.all_eq_true.mp checked.2 b member
  have he := (Bool.and_eq_true_iff.mp h).2
  exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp he target successor) r fact)

end VaultV1.Proofs.MachineEarlyProgramPointerCertificate
