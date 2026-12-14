import VaultV1.Proofs.MachineRegisterSites

open LeanSVM LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs LowerNarrowMask CertifiedAdmissibility
namespace VaultV1.Proofs.MachineHelperCallRegister
open ArtifactMachine MachineRegisterFacts MachineRegisterCertificate MachineRegisterTable MachineRegisterSites

def writeInfoSite (s : Stmt) (facts : List NarrowFact) : Bool :=
  match s with
  | .call _ "fn_3_" args =>
    args == #[570,5] && facts.contains (.stackBase 570 (-112))
  | _ => true

theorem checked : program.entry.blocks.toList.all (fun b =>
    (scan (atBlock table b.id) b.stmts.toList).all fun (s, fs) =>
      writeInfoSite s fs) = true := by decide +kernel

private theorem scan_prefix (fs : List NarrowFact) (pre : List Stmt)
    (s : Stmt) (rest : List Stmt) :
    (s, blockTransfer fs pre) ∈ scan fs (pre ++ s :: rest) := by
  induction pre generalizing fs with
  | nil => exact List.mem_cons_self
  | cons head pre ih =>
    exact List.mem_cons_of_mem _ (ih (transfer fs head))

/-- Both actual writeAccountInfo helper invocations take the same workspace
output pointer, proved over operational entry reachability. -/
theorem reached_write_info {x : LowerObservation.Input} {f : Func} {fc : FuncCert}
    {saved : List (UInt64 × Nat × Nat)} {ir : IRState} {env : SvmMeta}
    {dst : Option VReg} {args : Array VReg} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_3_" args :: rest)) ir env) :
    args = #[570,5] ∧ ir.vregs 570 = x.initStackSp +
      LeanSVM.Compiler.Proofs.signExt16 (-112) := by
  have inv := MachineRegisterCertificate.reached MachineRegisterTable.checked reach
  rcases inv with impossible | ⟨b, member, pre, equation, sound⟩
  · exact False.elim (impossible rfl)
  · have atSite := scan_prefix (atBlock table b.id) pre (.call dst "fn_3_" args) rest
    rw [← equation] at atSite
    have checkBlock := List.all_eq_true.mp checked b member
    have checkSite := List.all_eq_true.mp checkBlock _ atSite
    change (args == #[570,5] &&
      (blockTransfer (atBlock table b.id) pre).contains (.stackBase 570 (-112))) = true
      at checkSite
    obtain ⟨argsEq, fact⟩ := Bool.and_eq_true_iff.mp checkSite
    have value := sound (.stackBase 570 (-112)) (List.contains_iff_mem.mp fact)
    change ir.vregs 570 = ir.stackPtr + LeanSVM.Compiler.Proofs.signExt16 (-112) at value
    have sp : ir.stackPtr = x.initStackSp := by
      rcases MachineReach.shape reach with ⟨_, _, _, _, p⟩ | ⟨_, _, dOne, _, _, _⟩
      · exact p
      · omega
    exact ⟨eq_of_beq argsEq, by rw [value, sp]⟩

end VaultV1.Proofs.MachineHelperCallRegister
