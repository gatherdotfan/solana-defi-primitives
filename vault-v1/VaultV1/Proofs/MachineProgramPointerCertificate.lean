import VaultV1.Proofs.MachineProgramPointerSeeds
open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineProgramPointerCertificate
open ArtifactMachine MachineProgramPointerSeeds

/-- Offline-inferred program-pointer provenance table, checked against the actual CFG. -/
def tracked : List VReg := [190,212]

def groups : List (List BlockId × List VReg) :=
[([0, 2, 4, 6, 9, 11, 12, 13, 15, 16, 17, 19, 20, 22, 24, 27, 29, 31, 33, 34, 36, 38, 40, 42, 43, 45, 47, 50, 52, 54, 55, 56, 57, 60, 61, 62, 64, 68, 69, 70, 71, 73, 75, 76, 78, 79, 80, 82, 83, 85, 87, 89, 91, 93, 95, 100, 102, 103, 105, 107, 326], []),
 ([1, 128, 129, 131, 133, 135, 137, 139, 141, 144, 146, 148, 150, 152, 154, 156, 158, 160, 162, 164, 166, 168, 169, 172, 173, 176, 177, 180, 181, 182, 183, 185, 187, 189, 191, 193, 194, 195, 197, 199, 200, 201, 202, 204, 206, 207, 209, 211, 213, 214, 216, 218, 220, 222, 224, 226, 228, 230, 232, 234, 236, 238, 240, 242, 244, 246, 248, 250, 251, 252, 254, 256, 257, 259, 261, 264, 266, 268, 270, 271, 274, 275, 278, 279, 282, 284, 286, 288, 290, 292, 294, 296, 298, 300, 302, 304, 305, 306, 307, 308, 309, 311, 312, 313, 314, 315, 316, 318, 320], [190, 212]),
 ([110, 112, 114, 116, 118, 120, 122, 124, 126], [190])]

def facts (bid : BlockId) : List VReg :=
  ((groups.flatMap fun (ids, regs) => ids.map fun id => (id,regs)).lookup bid).getD []

def output (bid : BlockId) : List VReg :=
  if bid = 107 then [190] else if bid = 126 then [190,212] else facts bid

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

end VaultV1.Proofs.MachineProgramPointerCertificate
