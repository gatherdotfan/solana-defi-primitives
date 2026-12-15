import VaultV1.Proofs.MachinePdaCrossBlockPointerWord
import VaultV1.Proofs.MachineRegisterSites

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.ProgramCallRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.CertifiedAdmissibility
namespace VaultV1.Proofs.MachineCpiInstructionPointers
open ArtifactMachine

theorem meta_pointer_checked :
    MachinePdaCrossBlockPointerWord.certified (-160) (-128)
      "sol_invoke_signed_c" #[557,570,17,561,17] = true := by
  decide +kernel

theorem data_pointer_checked :
    MachinePdaCrossBlockPointerWord.certified (-144) (-56)
      "sol_invoke_signed_c" #[557,570,17,561,17] = true := by
  decide +kernel

/-- Both optimized CPI instruction records point to the actual workspace
meta and data buffers after the helper calls. -/
theorem reached_site {x : LowerObservation.Input} {f fc depth saved ir env dst rest}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_invoke_signed_c" #[557,570,17,561,17] :: rest)) ir env) :
    loadBytes ir.mem (x.initStackSp - 160) .b8 = x.initStackSp - 128 ∧
      loadBytes ir.mem (x.initStackSp - 144) .b8 = x.initStackSp - 56 := by
  have metaWord := MachinePdaCrossBlockPointerWord.reached_site meta_pointer_checked reach
  have data := MachinePdaCrossBlockPointerWord.reached_site data_pointer_checked reach
  constructor
  · simpa only [show signExt16 (-160) = -(160 : UInt64) by decide,
      show signExt16 (-128) = -(128 : UInt64) by decide,
      UInt64.add_neg_eq_sub] using metaWord
  · simpa only [show signExt16 (-144) = -(144 : UInt64) by decide,
      show signExt16 (-56) = -(56 : UInt64) by decide,
      UInt64.add_neg_eq_sub] using data

theorem reached_any {x : LowerObservation.Input} {f fc depth saved ir env dst args rest}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall dst "sol_invoke_signed_c" args :: rest)) ir env) :
    loadBytes ir.mem (x.initStackSp - 160) .b8 = x.initStackSp - 128 ∧
      loadBytes ir.mem (x.initStackSp - 144) .b8 = x.initStackSp - 56 := by
  obtain ⟨needs, req, _⟩ := MachineRegisterSites.reached_requirements reach
  change (if args == #[557,570,17,561,17] then some
    [.stackBase 557 (-168), .stackBase 570 (-112), .reg (.eqImm 17 1),
      .stackBase 561 (-16)] else none) = some needs at req
  split at req
  · rename_i same
    have argsEq : args = #[557,570,17,561,17] := eq_of_beq same
    subst args
    exact reached_site reach
  · cases req

end VaultV1.Proofs.MachineCpiInstructionPointers
