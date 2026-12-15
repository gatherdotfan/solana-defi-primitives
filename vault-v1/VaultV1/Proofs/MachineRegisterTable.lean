import VaultV1.Proofs.MachineRegisterCertificate
open LeanSVM LeanSVM.Compiler LowerNarrowMask
namespace VaultV1.Proofs.MachineRegisterTable
open ArtifactMachine MachineRegisterCertificate

/-- Finite dataflow certificate for selected actual entry registers. Its data
was inferred offline; the equality below checks it against the real optimized
program in Lean's kernel before any dynamic conclusion uses it. -/
def groups : List (List BlockId × List NarrowFact) :=
[([0, 2, 4, 6], []),
 ([1, 183, 187, 189, 191, 193, 194, 195, 197, 199, 200, 201, 202, 204, 206, 207, 209, 211, 213, 214, 216, 218, 220, 222,
   224, 226, 228, 230, 232, 234, 236, 238, 240, 242, 244, 246, 248, 250],
  [.reg (.eqImm 17 1),
   .reg (.eqImm 323 3),
   .reg (.eqImm 258 4),
   .reg (.eqImm 209 2)]),
 ([9, 11, 12, 13, 15, 16, 17, 19, 20, 22, 24, 27, 29, 31, 33, 34, 36, 38, 40, 42, 43, 45, 47, 50, 52, 54, 55, 56, 57,
   60, 61, 62, 64, 68, 69, 70, 71, 73, 75, 76, 78, 79, 80, 82, 83, 85, 87, 89, 91, 93, 95, 100, 102, 103, 105, 107, 110,
   112, 114, 116, 118, 120, 122, 124, 326],
  [.reg (.eqImm 17 1)]),
 ([126, 128, 129, 131, 133, 135, 137, 139, 141, 144, 146, 148, 150, 152],
  [.reg (.eqImm 17 1),
   .reg (.eqImm 209 2)]),
 ([154, 156, 158, 160, 162, 164, 166, 168, 169, 172, 173, 176, 177, 180, 181, 182],
  [.reg (.eqImm 17 1),
   .reg (.eqImm 258 4),
   .reg (.eqImm 209 2)]),
 ([185, 251, 252, 254, 256, 257, 259, 261, 264, 266, 268, 270, 271, 274, 275, 278, 279, 282, 284, 286, 288],
  [.reg (.eqImm 17 1),
   .reg (.eqImm 323 3),
   .reg (.eqImm 258 4),
   .reg (.eqImm 209 2),
   .stackBase 445 (-424)]),
 ([290, 292, 294, 296, 298],
  [.reg (.eqImm 17 1),
   .reg (.eqImm 323 3),
   .reg (.eqImm 258 4),
   .reg (.eqImm 209 2),
   .stackBase 445 (-424),
   .stackBase 503 (-368),
   .stackBase 505 (-304),
   .stackBase 501 (-375),
   .stackBase 499 (-376),
   .stackBase 497 (-384)]),
 ([300, 302, 304],
  [.reg (.eqImm 17 1),
   .reg (.eqImm 323 3),
   .reg (.eqImm 258 4),
   .reg (.eqImm 209 2),
   .stackBase 445 (-424),
   .stackBase 503 (-368),
   .stackBase 505 (-304),
   .stackBase 501 (-375),
   .stackBase 534 (-256),
   .stackBase 535 (-208),
   .stackBase 536 (-176)]),
 ([305, 306, 307, 308, 309, 311, 312, 313, 314, 315, 316, 318, 320],
  [.reg (.eqImm 17 1),
   .reg (.eqImm 323 3),
   .reg (.eqImm 258 4),
   .reg (.eqImm 209 2),
   .stackBase 445 (-424),
   .stackBase 503 (-368),
   .stackBase 505 (-304),
   .stackBase 501 (-375),
   .stackBase 534 (-256),
   .stackBase 535 (-208),
   .stackBase 536 (-176),
   .stackBase 557 (-168),
   .stackBase 559 (-56),
   .stackBase 566 (-128),
   .stackBase 570 (-112),
   .stackBase 561 (-16)])]

def table : Table := groups.flatMap fun (ids, facts) => ids.map fun bid => (bid, facts)

theorem checked : check program.entry table = true := by decide +kernel

end VaultV1.Proofs.MachineRegisterTable
