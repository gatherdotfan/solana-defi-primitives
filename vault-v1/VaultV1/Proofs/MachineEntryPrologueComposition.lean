import VaultV1.Proofs.MachineEntryPrologueMove
open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.ProgramEdgeRefinement LeanSVM.Compiler.Proofs
namespace VaultV1.Proofs.MachineEntryPrologueComposition
set_option maxRecDepth 8192
private theorem path_one (code : Array SBPF.Insn)
    (h0 : code[0]? = some (.label "entrypoint"))
    (h1 : code[1]? = some (.alu64Reg .mov .r6 .r1)) :
    checkPath code (code.size + 1) 0 [.alu64Reg .mov .r6 .r1] 2 = true := by
  have hsize : 1 < code.size := (Array.getElem?_eq_some_iff.mp h1).1
  obtain ⟨n, hn⟩ : ∃ n, code.size = n + 2 := ⟨code.size - 2, by omega⟩
  rw [hn]
  simp [checkPath, h0, h1, moveInsn]

private theorem label_zero (code : Array SBPF.Insn)
    (h0 : code[0]? = some (.label "entrypoint")) :
    findLabelIdx code "entrypoint" = some 0 := by
  have hl : code.toList[0]? = some (.label "entrypoint") := by simpa only [Array.getElem?_toList] using h0
  cases hlist : code.toList with
  | nil => simp [hlist] at hl
  | cons i rest =>
    have heq : i = .label "entrypoint" := by simpa [hlist] using hl
    subst i
    simp [findLabelIdx, findLabelList, hlist]

open VaultV1.Proofs.ArtifactMachine
private theorem entry_flag : entryCert.func.isEntry = true := by decide +kernel
private theorem move_code : prologueCode entryCert = [.alu64Reg .mov .r6 .r1] := MachineEntryPrologueMove.checked

theorem checked
    (h0 : (generateFuncCodeWithAlloc entryCert.func entryCert.alloc)[0]? = some (.label "entrypoint"))
    (h1 : (generateFuncCodeWithAlloc entryCert.func entryCert.alloc)[1]? = some (.alu64Reg .mov .r6 .r1)) :
    checkEntryPrologue entryCert = true := by
  unfold checkEntryPrologue
  dsimp only
  rw [move_code]
  simp only [entry_flag, h0, label_zero _ h0, path_one _ h0 h1,
    decide_true, Bool.true_and, List.length_cons, List.length_nil, Nat.zero_add]
end VaultV1.Proofs.MachineEntryPrologueComposition
