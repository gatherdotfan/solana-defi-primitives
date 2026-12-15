import VaultV1.Proofs.ArtifactMachine
open LeanSVM.Compiler LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ProgramEndToEnd
namespace VaultV1.Proofs.MachineEmissionCheck
open ArtifactMachine
theorem entry_emission : checkEmission program.entry entryCert = true := by
  simp only [checkEmission, ArtifactMachine.entry_function, decide_eq_true_eq]
private theorem zipped_emission (certs : List FuncCert) (funcs : List Func)
    (matched : certs.map FuncCert.func = funcs) :
    (List.zip certs funcs).all (fun (fc, f) => checkEmission f fc) = true := by
  induction certs generalizing funcs with
  | nil => cases funcs <;> simp at matched ⊢
  | cons fc rest ih =>
    cases funcs with
    | nil => simp at matched
    | cons f fs =>
      have head : fc.func = f := by simpa using congrArg List.head? matched
      have tail : rest.map FuncCert.func = fs := by simpa using congrArg List.tail matched
      subst f
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true]
      exact ⟨by simp [checkEmission], ih fs tail⟩

theorem helpers_emission :
    (List.zip helperCerts program.helpers.toList).all
      (fun (fc, f) => checkEmission f fc) = true :=
  zipped_emission helperCerts program.helpers.toList helper_functions

end VaultV1.Proofs.MachineEmissionCheck
