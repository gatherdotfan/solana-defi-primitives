import VaultV1.Proofs.MachineKeyWorkspaceReach

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerProofs ProgramCallRefinement ProgramRefinement CompileProofs CertifiedAdmissibility
namespace VaultV1.Proofs.MachineKeyCopyWorkspace
open ArtifactMachine MachineKeyWorkspaceFacts MachineKeyWorkspaceCertificate

def required : Stmt → Bool
  | .call _ "fn_4_" #[565,212] => true
  | _ => false

def checkStmts (fs : Bool) : List Stmt → Bool
  | [] => true
  | s :: rest => (!required s || fs) && checkStmts (transfer fs s) rest

theorem checked : program.entry.blocks.toList.all
    (fun b => checkStmts (facts b.id) b.stmts.toList) = true := by decide +kernel

private theorem at_prefix (fs : Bool) (pre : List Stmt) (s : Stmt)
    (rest : List Stmt) (check : checkStmts fs (pre ++ s :: rest) = true)
    (needed : required s = true) : blockTransfer fs pre = true := by
  induction pre generalizing fs with
  | nil =>
    have first := (Bool.and_eq_true_iff.mp check).1
    simpa [needed, blockTransfer] using first
  | cons a pre ih =>
    exact ih (transfer fs a) (Bool.and_eq_true_iff.mp check).2

theorem reached_value {x : LowerObservation.Input} {f fc saved ir env}
    {dst : Option VReg} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_4_" #[565,212] :: rest)) ir env) :
    ir.vregs 565 = x.initStackSp + Proofs.signExt16 (-52) := by
  rcases MachineKeyWorkspaceReach.reached reach with impossible |
    ⟨b,member,pre,equation,knownAtPrefix⟩
  · exact False.elim (impossible rfl)
  · have check := List.all_eq_true.mp checked b member
    rw [equation] at check
    have selected := at_prefix _ pre _ rest check (by rfl)
    have value := knownAtPrefix selected
    have stack : ir.stackPtr = x.initStackSp := by
      rcases MachineReach.shape reach with ⟨_,_,_,_,result⟩ |
        ⟨_,_,depthOne,_,_,_⟩
      · exact result
      · omega
    simpa [MachineKeyWorkspaceFacts.known, stack] using value

theorem region {x : LowerObservation.Input} {f fc saved ir env}
    {dst : Option VReg} {rest : List Stmt}
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_4_" #[565,212] :: rest)) ir env) :
    MachineHelperBounds.Region x.initStackSp (ir.vregs 565) 32 := by
  have value := reached_value reach
  have offset : Proofs.signExt16 (-52) = -(52 : UInt64) := by decide
  have arithmetic (sp : UInt64) : sp + Proofs.signExt16 (-52) =
      sp - 448 + UInt64.ofNat 396 := by
    rw [offset, UInt64.sub_eq_add_neg, UInt64.add_assoc]
    have numeric : -(448 : UInt64) + UInt64.ofNat 396 = -(52 : UInt64) := by decide
    rw [numeric]
  rw [value, arithmetic]
  exact MachineKeySlotRegion.workspace_key x.initStackSp 396 (by decide)

end VaultV1.Proofs.MachineKeyCopyWorkspace
