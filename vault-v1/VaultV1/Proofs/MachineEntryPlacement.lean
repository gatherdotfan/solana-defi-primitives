import VaultV1.Proofs.ArtifactMachine
open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ProgramEndToEnd
open LeanSVM.Compiler.CertifiedEmission
namespace VaultV1.Proofs.MachineEntryPlacement
open ArtifactMachine

private theorem foldl_suffix (xs : List (FuncCert × Func)) :
    ∀ base : Array SBPF.Insn, ∃ suffix,
      xs.foldl (fun acc (hc, hf) => acc ++ generateFuncCodeWithAlloc hf hc.alloc) base =
        base ++ suffix := by
  induction xs with
  | nil =>
    intro base
    exact ⟨#[], by simp⟩
  | cons pair rest ih =>
    intro base
    obtain ⟨suffix, h⟩ := ih (base ++ generateFuncCodeWithAlloc pair.2 pair.1.alloc)
    exact ⟨generateFuncCodeWithAlloc pair.2 pair.1.alloc ++ suffix,
      by simpa only [List.foldl_cons, Array.append_assoc] using h⟩

private theorem placed_prefix (base suffix : Array SBPF.Insn) :
    checkPlaced (base ++ suffix) base 0 = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have lt : i < base.size := List.mem_range.mp hi
  simp only [Nat.zero_add, Array.getElem?_append_left lt,
    decide_eq_true_eq]

theorem checked :
    checkPlaced (certifiedInsns program entryCert helperCerts)
      (generateFuncCodeWithAlloc entryCert.func entryCert.alloc) 0 = true := by
  obtain ⟨suffix, h⟩ := foldl_suffix
    (List.zip helperCerts program.helpers.toList)
    (generateFuncCodeWithAlloc program.entry entryCert.alloc)
  unfold certifiedInsns
  rw [h]
  rw [← entry_function]
  exact placed_prefix _ _
end VaultV1.Proofs.MachineEntryPlacement
