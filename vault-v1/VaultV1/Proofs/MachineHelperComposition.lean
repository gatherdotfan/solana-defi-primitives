import VaultV1.Proofs.MachineHelperPlacement
import VaultV1.Proofs.MachineHelperPrologues
import VaultV1.Proofs.MachineHelperBodies
import VaultV1.Proofs.MachineEmissionCheck
open LeanSVM.Compiler LeanSVM.Compiler.ProgramEndToEnd LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.Proofs
open VaultV1.Proofs.ArtifactMachine
namespace VaultV1.Proofs.MachineHelperComposition

private theorem paired_parts (p : Program) (certs : List FuncCert) (funcs : List Func)
    (matched : certs.map FuncCert.func = funcs)
    (prologues : certs.all checkHelperPrologue = true)
    (bodies : certs.all (checkFunction p) = true) :
    (List.zip certs funcs).all (fun (hc, hf) =>
      checkEmission hf hc && checkHelperPrologue hc && checkFunction p hc) = true := by
  induction certs generalizing funcs with
  | nil => cases funcs <;> simp at matched ⊢
  | cons hc rest ih =>
    cases funcs with
    | nil => simp at matched
    | cons hf fs =>
      have head : hc.func = hf := by simpa using congrArg List.head? matched
      have tail : rest.map FuncCert.func = fs := by simpa using congrArg List.tail matched
      simp only [List.all_cons, Bool.and_eq_true] at prologues bodies
      subst hf
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
        prologues.1, bodies.1, and_true]
      constructor
      · simp [checkEmission]
      · exact ih fs tail prologues.2 bodies.2

theorem actual_parts :
    (List.zip helperCerts program.helpers.toList).all (fun (hc, hf) =>
      checkEmission hf hc && checkHelperPrologue hc && checkFunction program hc) = true :=
  paired_parts program helperCerts program.helpers.toList helper_functions
    MachineHelperPrologues.checked MachineHelperBodies.checked

def unresolved (whole : Array LeanSVM.SBPF.Insn) :
    List (FuncCert × Func) → Nat → Bool
  | [], _ => true
  | (fc, f) :: rest, offset =>
    let code := generateFuncCodeWithAlloc fc.func fc.alloc
    checkLabels whole code offset &&
    decide (findLabelIdx whole f.labelPrefix = some offset) &&
    checkFunctionLayout whole fc offset &&
    unresolved whole rest (offset + code.size)

private theorem compose (p : Program) (whole : Array LeanSVM.SBPF.Insn)
    (pairs : List (FuncCert × Func)) (offset : Nat)
    (parts : pairs.all (fun (hc, hf) =>
      checkEmission hf hc && checkHelperPrologue hc && checkFunction p hc) = true)
    (placed : MachineHelperPlacement.checkPlacedCodes whole
      (pairs.map (fun (hc, _hf) => generateFuncCodeWithAlloc hc.func hc.alloc)) offset = true)
    (rest : unresolved whole pairs offset = true) :
    checkProgramHelpers p whole pairs offset = true := by
  induction pairs generalizing offset with
  | nil => rfl
  | cons pair more ih =>
    cases pair with
    | mk hc hf =>
      simp only [List.all_cons, Bool.and_eq_true, List.map_cons,
        MachineHelperPlacement.checkPlacedCodes, unresolved] at parts placed rest
      simp only [checkProgramHelpers, Bool.and_eq_true, and_assoc]
      exact ⟨parts.1.1.1, parts.1.1.2, parts.1.2, placed.1,
        rest.1.1.1, rest.1.1.2, rest.1.2,
        ih (offset + (generateFuncCodeWithAlloc hc.func hc.alloc).size)
          parts.2 placed.2 rest.2⟩

open LeanSVM.Compiler.CertifiedEmission

theorem checked (remaining : unresolved
    (certifiedInsns program entryCert helperCerts)
    (List.zip helperCerts program.helpers.toList)
    (generateFuncCodeWithAlloc entryCert.func entryCert.alloc).size = true) :
    checkProgramHelpers program (certifiedInsns program entryCert helperCerts)
      (List.zip helperCerts program.helpers.toList)
      (generateFuncCodeWithAlloc entryCert.func entryCert.alloc).size = true := by
  exact compose program (certifiedInsns program entryCert helperCerts)
    (List.zip helperCerts program.helpers.toList)
    (generateFuncCodeWithAlloc entryCert.func entryCert.alloc).size
    actual_parts MachineHelperPlacement.checked remaining

end VaultV1.Proofs.MachineHelperComposition
