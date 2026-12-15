import VaultV1.Proofs.MachinePdaLocalLengths
import VaultV1.Proofs.MachineRegisterSites

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.ProgramCallRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.CertifiedAdmissibility
namespace VaultV1.Proofs.MachineCpiInstructionDataLength
open ArtifactMachine MachinePdaLocalLengths

def siteOK (off : Int16) (sym : String) (args : Array VReg) :
    List Stmt → Option UInt64 → Bool
  | [], _ => true
  | s :: rest, fact =>
      (match s with
      | .syscall _ actualSym actualArgs =>
          if actualSym == sym && actualArgs == args then
            fact == some 12 || fact == some 36
          else true
      | _ => true) && siteOK off sym args rest (stepWord off fact s)

private theorem siteOK_prefix (off : Int16) (sym : String) (args : Array VReg)
    (pre rest : List Stmt) (fact : Option UInt64) (dst : Option VReg)
    (checked : siteOK off sym args
      (pre ++ .syscall dst sym args :: rest) fact = true) :
    pre.foldl (stepWord off) fact = some 12 ∨
      pre.foldl (stepWord off) fact = some 36 := by
  induction pre generalizing fact with
  | nil =>
    have pair : (fact = some 12 ∨ fact = some 36) ∧
        siteOK off sym args rest (stepWord off fact (.syscall dst sym args)) = true := by
      simpa [siteOK, Bool.or_eq_true, Bool.and_eq_true] using checked
    simpa using pair.1
  | cons s pre ih =>
    have tail : siteOK off sym args
      (pre ++ .syscall dst sym args :: rest) (stepWord off fact s) = true := by
      simp only [List.cons_append, siteOK, Bool.and_eq_true] at checked
      exact checked.2
    simpa only [List.foldl_cons] using ih (stepWord off fact s) tail

noncomputable def certified : Bool :=
  program.entry.blocks.toList.all (fun b =>
    siteOK (-136) "sol_invoke_signed_c" #[557,570,17,561,17]
      b.stmts.toList none)

theorem checked : certified = true := by decide +kernel

/-- At either reached native CPI, the optimized instruction's data length is
the System Program Allocate (12 bytes) or Assign (36 bytes) encoding. -/
theorem reached {x : LowerObservation.Input} {f fc depth saved ir env dst rest}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_invoke_signed_c" #[557,570,17,561,17] :: rest)) ir env) :
    loadBytes ir.mem (x.initStackSp - 136) .b8 = 12 ∨
      loadBytes ir.mem (x.initStackSp - 136) .b8 = 36 := by
  have zero := MachineReach.syscall_entry reach
  rcases zero with ⟨_, _, depthZero, _, stackEq⟩
  have live := MachinePdaLocalLengths.reached (-136) reach
  rw [depthZero] at live
  rcases live with impossible | ⟨b, member, pre, equation, held⟩
  · exact False.elim (impossible rfl)
  · have allBlock := List.all_eq_true.mp checked b member
    have atSite := siteOK_prefix (-136) "sol_invoke_signed_c"
      #[557,570,17,561,17] pre rest none dst (by
        simpa only [certified, equation] using allBlock)
    unfold scanWord at held
    rcases atSite with h | h
    · rw [h] at held
      left
      simpa only [WordHold, stackEq,
        show signExt16 (-136) = -(136 : UInt64) by decide,
        UInt64.add_neg_eq_sub] using held
    · rw [h] at held
      right
      simpa only [WordHold, stackEq,
        show signExt16 (-136) = -(136 : UInt64) by decide,
        UInt64.add_neg_eq_sub] using held

theorem reached_any {x : LowerObservation.Input} {f fc depth saved ir env dst args rest}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_invoke_signed_c" args :: rest)) ir env) :
    loadBytes ir.mem (x.initStackSp - 136) .b8 = 12 ∨
      loadBytes ir.mem (x.initStackSp - 136) .b8 = 36 := by
  obtain ⟨needs, req, _⟩ := MachineRegisterSites.reached_requirements reach
  change (if args == #[557,570,17,561,17] then some
    [.stackBase 557 (-168), .stackBase 570 (-112), .reg (.eqImm 17 1),
      .stackBase 561 (-16)] else none) = some needs at req
  split at req
  · rename_i same
    have argsEq : args = #[557,570,17,561,17] := eq_of_beq same
    subst args
    exact reached reach
  · cases req

end VaultV1.Proofs.MachineCpiInstructionDataLength
