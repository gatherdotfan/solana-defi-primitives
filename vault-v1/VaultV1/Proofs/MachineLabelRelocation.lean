import VaultV1.Proofs.ArtifactMachine
open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.Proofs
set_option maxRecDepth 8192
namespace VaultV1.Proofs.MachineLabelRelocation
private theorem find_append_none (lbl : String) (xs ys : List SBPF.Insn)
    (hxs : findLabelList lbl xs = none) :
    findLabelList lbl (xs ++ ys) = (findLabelList lbl ys).map (· + xs.length) := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    cases x
    case label n =>
      by_cases h : n == lbl
      · simp [findLabelList, h] at hxs
      · simp [findLabelList, h] at hxs ⊢
        rw [ih hxs]
        cases findLabelList lbl ys <;> simp [Nat.add_assoc]
    all_goals (
      simp only [findLabelList, Option.map_eq_none_iff] at hxs
      simp only [List.cons_append, findLabelList, List.length_cons]
      rw [ih hxs]
      cases findLabelList lbl ys <;> simp [Nat.add_assoc]
    )

private theorem find_append_some (xs ys : List SBPF.Insn) (lbl : String) (idx : Nat)
    (hfind : findLabelList lbl xs = some idx) :
    findLabelList lbl (xs ++ ys) = some idx := by
  induction xs generalizing idx with
  | nil => cases hfind
  | cons x rest ih =>
    cases x
    case label n =>
      simp only [List.cons_append, findLabelList] at hfind ⊢
      split at hfind
      · rename_i heq; simp [heq] at hfind ⊢; exact hfind
      · rename_i hne; simp only [hne]
        cases h2 : findLabelList lbl rest with
        | none => rw [h2] at hfind; cases hfind
        | some j =>
          rw [h2] at hfind; injection hfind with hidx
          rw [ih j h2]; simp [hidx]
    all_goals (
      simp only [List.cons_append, findLabelList] at hfind ⊢
      cases h2 : findLabelList lbl rest with
      | none => rw [h2] at hfind; cases hfind
      | some j =>
        rw [h2] at hfind; injection hfind with hidx
        rw [ih j h2]; simp [hidx]
    )

theorem relocate_label (pre code suf : Array SBPF.Insn) (lbl : String) (idx : Nat)
    (absent : findLabelIdx pre lbl = none)
    (hlocal : findLabelIdx code lbl = some idx) :
    findLabelIdx (pre ++ code ++ suf) lbl = some (pre.size + idx) := by
  unfold findLabelIdx at absent hlocal ⊢
  simp only [Array.toList_append]
  have hprecode : findLabelList lbl (pre.toList ++ code.toList) = some (pre.size + idx) := by
    rw [find_append_none lbl pre.toList code.toList absent, hlocal]
    simp [Nat.add_comm]
  exact find_append_some (pre.toList ++ code.toList) suf.toList lbl (pre.size + idx) hprecode

theorem checkLabels_relocate (pre code suf : Array SBPF.Insn)
    (localChecked : ProgramEndToEnd.checkLabels code code 0 = true)
    (absent : ∀ (i : Nat) (name : String), code[i]? = some (SBPF.Insn.label name) → findLabelIdx pre name = none) :
    ProgramEndToEnd.checkLabels (pre ++ code ++ suf) code pre.size = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have hlocal := List.all_eq_true.mp localChecked i hi
  cases hc : code[i]? with
  | none => simp
  | some insn =>
    cases insn <;> simp only [hc] at hlocal ⊢
    case label name =>
      have hidx : findLabelIdx code name = some i := by simpa using (of_decide_eq_true hlocal)
      have hwhole := relocate_label pre code suf name i (absent i name hc) hidx
      simpa only [decide_eq_true_eq] using hwhole
    all_goals exact hlocal

end VaultV1.Proofs.MachineLabelRelocation
