import VaultV1.Proofs.ArtifactMachine
open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.ProgramEndToEnd
namespace VaultV1.Proofs.MachineHelperPlacement
set_option maxRecDepth 8192
private theorem placed_middle (pre code suf : Array SBPF.Insn) :
    checkPlaced (pre ++ code ++ suf) code pre.size = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have h : i < code.size := List.mem_range.mp hi
  have hlt : pre.size + i < (pre ++ code).size := by simp only [Array.size_append]; omega
  have hge : pre.size ≤ pre.size + i := by omega
  simp only [Array.getElem?_append_left hlt, Array.getElem?_append_right hge,
    Nat.add_sub_cancel_left, decide_eq_true_eq]

def checkPlacedCodes (whole : Array SBPF.Insn) : List (Array SBPF.Insn) → Nat → Bool
  | [], _ => true
  | code :: rest, offset =>
    checkPlaced whole code offset && checkPlacedCodes whole rest (offset + code.size)

private theorem fold_suffix (codes : List (Array SBPF.Insn)) (pre : Array SBPF.Insn) :
    ∃ suf, codes.foldl (· ++ ·) pre = pre ++ suf := by
  induction codes generalizing pre with
  | nil => exact ⟨#[], by simp⟩
  | cons code rest ih =>
    obtain ⟨suf, hsuf⟩ := ih (pre ++ code)
    exact ⟨code ++ suf, by simpa only [List.foldl_cons, Array.append_assoc] using hsuf⟩

theorem all_placed (pre : Array SBPF.Insn) (codes : List (Array SBPF.Insn)) :
    checkPlacedCodes (codes.foldl (· ++ ·) pre) codes pre.size = true := by
  induction codes generalizing pre with
  | nil => rfl
  | cons code rest ih =>
    simp only [List.foldl_cons, checkPlacedCodes, Bool.and_eq_true]
    constructor
    · obtain ⟨suf, hsuf⟩ := fold_suffix rest (pre ++ code)
      rw [hsuf]
      exact placed_middle pre code suf
    · simpa only [Array.size_append] using ih (pre ++ code)

open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CertifiedEmission
open VaultV1.Proofs.ArtifactMachine

theorem actual_helpers :
    let codes := (List.zip helperCerts program.helpers.toList).map
      (fun (hc, hf) => generateFuncCodeWithAlloc hf hc.alloc)
    checkPlacedCodes (certifiedInsns program entryCert helperCerts) codes
      (generateFuncCodeWithAlloc program.entry entryCert.alloc).size = true := by
  simpa only [certifiedInsns, List.foldl_map] using
    all_placed (generateFuncCodeWithAlloc program.entry entryCert.alloc)
      ((List.zip helperCerts program.helpers.toList).map
        (fun (hc, hf) => generateFuncCodeWithAlloc hf hc.alloc))
end VaultV1.Proofs.MachineHelperPlacement
