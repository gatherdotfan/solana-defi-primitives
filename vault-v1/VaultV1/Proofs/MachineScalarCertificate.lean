import VaultV1.Proofs.MachineScalarFacts
open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineScalarCertificate
open ArtifactMachine MachineScalarFacts

/-- Relational formulas inferred offline and checked against every actual optimized CFG edge. -/
def formula : Nat → Formula
  | 261 => .imm 261 .add64 177 (88)
  | 263 => .imm 263 .add64 257 (-2)
  | 264 => .bin 264 .add64 261 263
  | 265 => .u16 265
  | 270 => .imm 270 .lsh64 265 (1)
  | 271 => .imm 271 .add64 270 (2)
  | 272 => .bin 272 .add64 261 271
  | 273 => .u16 273
  | 275 => .imm 275 .add64 273 (2)
  | 277 => .bin 277 .add64 261 273
  | 281 => .imm 281 .add64 273 266
  | 285 => .bin 285 .add64 261 281
  | 287 => .bin 287 .add64 261 275
  | 421 => .imm 421 .add64 172 (88)
  | 450 => .imm 450 .add64 340 (5)
  | 453 => .imm 453 .add64 340 (1)
  | 454 => .bin 454 .add64 421 453
  | 461 => .bin 461 .add64 421 450
  | 463 => .imm 463 .add64 461 33
  | 465 => .imm 465 .add64 461 66
  | 522 => .bin 522 .add64 421 340
  | _ => .u16 265

def groups : List (List BlockId × List Nat) :=
[ ([0, 2, 4, 6, 9, 11, 12, 13, 15, 16, 17, 19, 20, 22, 24, 27, 29, 31, 33, 34, 36, 38, 40, 42, 43, 45, 47, 50, 52, 54, 55, 56, 57, 60, 61, 62, 64, 68, 69, 70, 71, 73, 75, 76, 78, 79, 80, 82, 83, 85, 87, 89, 91, 93, 95, 100, 102, 103, 105, 107, 110, 112, 114, 116, 118, 120, 122, 124, 126, 128, 129, 131, 133, 135, 137, 139, 141, 144, 146, 148, 150, 152, 154, 326], []),
  ([1, 169, 172, 173, 176, 177, 180, 181, 182, 183, 187, 189, 191, 193, 194, 195, 197, 199, 200, 201, 202, 204, 206, 207, 209, 211, 213, 214, 216, 218, 220, 222, 224, 226, 228, 230, 232, 234, 236], [261, 263, 264, 265, 270, 271, 272, 273, 275, 277, 287]),
  ([156, 158], [261, 263, 264, 265]),
  ([160], [261, 263, 264, 265, 270, 271, 272, 273]),
  ([162], [261, 263, 264, 265, 270, 271, 272, 273, 275]),
  ([164, 166, 168], [261, 263, 264, 265, 270, 271, 272, 273, 275, 277]),
  ([185, 238, 240, 242, 244, 246, 248, 250, 251, 252], [261, 263, 264, 265, 270, 271, 272, 273, 275, 277, 287, 421]),
  ([254], [261, 263, 264, 265, 270, 271, 272, 273, 275, 277, 287, 421, 450]),
  ([256, 257, 259, 261], [261, 263, 264, 265, 270, 271, 272, 273, 275, 277, 287, 421, 450, 453, 454]),
  ([264, 266, 268, 270, 271, 274, 275, 278, 279, 282, 284, 286, 288, 290, 292], [261, 263, 264, 265, 270, 271, 272, 273, 275, 277, 287, 421, 450, 453, 454, 461]),
  ([294, 296, 298, 300, 302, 304, 305, 306, 307, 308, 309, 311, 312, 313, 314, 315, 316, 318, 320], [261, 263, 264, 265, 270, 271, 272, 273, 275, 277, 287, 421, 450, 453, 454, 461, 522]) ]

def baseFacts (bid : BlockId) : List Formula :=
  if bid = 57 then [.imm 100 .add64 35 8]
  else if bid = 166 then (((groups.flatMap fun (ids, fs) => ids.map fun id => (id,fs)).lookup bid).getD []).map formula ++ [formula 281]
  else if bid = 264 || bid = 266 then (((groups.flatMap fun (ids, fs) => ids.map fun id => (id,fs)).lookup bid).getD []).map formula ++ [formula 463, formula 465]
  else if bid = 292 || bid = 294 then (((groups.flatMap fun (ids, fs) => ids.map fun id => (id,fs)).lookup bid).getD []).map formula ++ [.imm 520 .add64 172 8]
  else if bid = 298 then (((groups.flatMap fun (ids, fs) => ids.map fun id => (id,fs)).lookup bid).getD []).map formula ++ [.imm 530 .add64 171 8]
  else (((groups.flatMap fun (ids, fs) => ids.map fun id => (id,fs)).lookup bid).getD []).map formula

/-- Carry the actual Vault key address into both creation marshalling blocks. -/
def facts (bid : BlockId) : List Formula :=
  baseFacts bid ++
    if ([302,304,305,306,311] : List BlockId).contains bid then [.imm 543 .add64 0 16] else []

noncomputable def checkBlock (b : Block) : Bool :=
  b.term.succs.toList.all (fun target => match findBlock? program.entry.blocks.toList target with
    | none => false
    | some tb => (facts target).all (fun f =>
      (parameterFilter tb.params (blockTransfer (facts b.id) b.stmts.toList)).contains f))

theorem checked : facts 0 = [] ∧ program.entry.blocks.toList.all checkBlock = true := by decide +kernel

theorem edge (b : Block) (member : b ∈ program.entry.blocks.toList)
    (target : BlockId) (successor : target ∈ b.term.succs.toList) (tb : Block)
    (found : findBlock? program.entry.blocks.toList target = some tb)
    (f : Formula) (fact : f ∈ facts target) :
    f ∈ parameterFilter tb.params (blockTransfer (facts b.id) b.stmts.toList) := by
  have all := List.all_eq_true.mp checked.2 b member
  have selected := List.all_eq_true.mp all target successor
  simp only [found] at selected
  exact List.contains_iff_mem.mp (List.all_eq_true.mp selected f fact)

end VaultV1.Proofs.MachineScalarCertificate
