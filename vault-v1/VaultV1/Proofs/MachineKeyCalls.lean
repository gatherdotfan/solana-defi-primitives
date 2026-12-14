import VaultV1.Proofs.MachineKeyEqAllRegions

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineKeyCalls
open ArtifactMachine

/-- Every reached key equality or key copy call initializes both helper
parameters with proven 32-byte regions. This discharges the call premise for
the helper persistence theorem across the whole optimized program. -/
theorem all {x : LowerObservation.Input} {specs ixLen}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs) :
    MachineKeyHelperPersistence.CallRegions x := by
  intro f fc saved dst name args rest ir env hf reach found key
  have member : hf ∈ program.helpers.toList := List.mem_of_find?_eq_some found
  have label : hf.labelPrefix = name :=
    eq_of_beq (List.find?_some (p := fun h : Func => h.labelPrefix == name) found)
  rcases key with equal | copy
  · have checked := List.all_eq_true.mp MachineKeyCallInventory.checked_equal_helper hf member
    simp only [equal, beq_self_eq_true, ↓reduceIte,
      Bool.and_eq_true, beq_iff_eq] at checked
    have named : name = "fn_1_" := label.symm.trans checked.1
    rw [named] at reach found
    exact MachineKeyEqAllRegions.reached_parameters layout headroom reach found equal
  · have checked := List.all_eq_true.mp MachineKeyCallInventory.checked_helper hf member
    simp only [copy, beq_self_eq_true, ↓reduceIte,
      Bool.and_eq_true, beq_iff_eq] at checked
    have named : name = "fn_4_" := label.symm.trans checked.1
    rw [named] at reach found
    exact MachineKeyCopyRegions.reached_parameters layout headroom reach found copy

end VaultV1.Proofs.MachineKeyCalls
