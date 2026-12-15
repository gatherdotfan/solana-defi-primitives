import VaultV1.Proofs.MachineCpiDescriptorHelperFrame

open LeanSVM LeanSVM.Compiler
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.LowerSyscallFraming
namespace VaultV1.Proofs.MachineCpiRouteCertificate
open ArtifactMachine

/-- Kernel-checked incoming edges for the only creation blocks between the
final descriptor writes and the two native System CPI sites. -/
def checkEdge (b : Block) : Bool :=
  b.term.succs.toList.all fun target =>
    if target == 304 then b.id == 302
    else if target == 305 || target == 306 then b.id == 304
    else if target == 311 then b.id == 306
    else true

theorem checked : program.entry.blocks.toList.all checkEdge = true := by
  decide +kernel

theorem incoming (b : Block) (member : b ∈ program.entry.blocks.toList)
    (target : BlockId) (edge : target ∈ b.term.succs.toList) :
    (target = 304 → b.id = 302) ∧
    (target = 305 → b.id = 304) ∧
    (target = 306 → b.id = 304) ∧
    (target = 311 → b.id = 306) := by
  have atBlock := List.all_eq_true.mp checked b member
  have atEdge := List.all_eq_true.mp atBlock target edge
  constructor
  · intro eq
    subst target
    simpa [checkEdge] using atEdge
  constructor
  · intro eq
    subst target
    simpa [checkEdge] using atEdge
  constructor
  · intro eq
    subst target
    simpa [checkEdge] using atEdge
  · intro eq
    subst target
    simpa [checkEdge] using atEdge

/-- Every optimized native CPI instruction is located in one of these two
creation blocks. This is a finite inventory, not a reachability premise. -/
def cpiSite (b : Block) : Bool :=
  b.stmts.toList.all fun s => match s with
  | .syscall _ "sol_invoke_signed_c" _ => b.id == 304 || b.id == 311
  | _ => true

theorem checked_cpi_sites : program.entry.blocks.toList.all cpiSite = true := by
  decide +kernel

theorem cpi_block (b : Block) (member : b ∈ program.entry.blocks.toList)
    (dst : Option VReg) (args : Array VReg)
    (present : Stmt.syscall dst "sol_invoke_signed_c" args ∈ b.stmts.toList) :
    b.id = 304 ∨ b.id = 311 := by
  have all := List.all_eq_true.mp checked_cpi_sites b member
  have selected := List.all_eq_true.mp all _ present
  simpa [cpiSite] using selected

noncomputable def allocateBlock : Block :=
  (findBlock? program.entry.blocks.toList 304).getD default

noncomputable def assignBlock : Block :=
  (findBlock? program.entry.blocks.toList 311).getD default

theorem actual_allocate : findBlock? program.entry.blocks.toList 304 = some allocateBlock := by
  decide +kernel

theorem actual_assign : findBlock? program.entry.blocks.toList 311 = some assignBlock := by
  decide +kernel

/-- Checked segmentation of the exact optimized Allocate block: ordinary
prefix, account-info helper, ordinary instruction tail, native CPI. -/
theorem allocate_segments :
    (allocateBlock.stmts.toList.take 13).all
      (fun s => MachineCpiDescriptorHelperFrame.upperStoreOnly s && leafStatement s) = true ∧
    (allocateBlock.stmts.toList.drop 13).head? =
      some (.call none "fn_3_" #[570,5]) ∧
    ((allocateBlock.stmts.toList.drop 14).take 5).all
      (fun s => MachineCpiDescriptorHelperFrame.upperStoreOnly s && leafStatement s) = true ∧
    allocateBlock.stmts.toList.drop 19 =
      [.syscall (some 576) "sol_invoke_signed_c" #[557,570,17,561,17]] := by
  decide +kernel

theorem allocate_shape :
    allocateBlock.stmts.toList =
      allocateBlock.stmts.toList.take 13 ++
        [.call none "fn_3_" #[570,5]] ++
        (allocateBlock.stmts.toList.drop 14).take 5 ++
        [.syscall (some 576) "sol_invoke_signed_c" #[557,570,17,561,17]] := by
  decide +kernel

theorem allocate_shape_cons :
    allocateBlock.stmts.toList =
      allocateBlock.stmts.toList.take 13 ++
        (.call none "fn_3_" #[570,5] ::
          (allocateBlock.stmts.toList.drop 14).take 5 ++
          [.syscall (some 576) "sol_invoke_signed_c" #[557,570,17,561,17]]) := by
  decide +kernel

/-- Checked segmentation of the exact optimized Assign block: ordinary
prefix, key-copy helper, ordinary middle, account-info helper, ordinary
instruction tail, native CPI. -/
theorem assign_segments :
    (assignBlock.stmts.toList.take 3).all
      (fun s => MachineCpiDescriptorHelperFrame.upperStoreOnly s && leafStatement s) = true ∧
    (assignBlock.stmts.toList.drop 3).head? =
      some (.call none "fn_4_" #[565,212]) ∧
    ((assignBlock.stmts.toList.drop 4).take 3).all
      (fun s => MachineCpiDescriptorHelperFrame.upperStoreOnly s && leafStatement s) = true ∧
    (assignBlock.stmts.toList.drop 7).head? =
      some (.call none "fn_3_" #[570,5]) ∧
    ((assignBlock.stmts.toList.drop 8).take 5).all
      (fun s => MachineCpiDescriptorHelperFrame.upperStoreOnly s && leafStatement s) = true ∧
    assignBlock.stmts.toList.drop 13 =
      [.syscall (some 591) "sol_invoke_signed_c" #[557,570,17,561,17]] := by
  decide +kernel

theorem assign_shape :
    assignBlock.stmts.toList =
      assignBlock.stmts.toList.take 3 ++
        [.call none "fn_4_" #[565,212]] ++
        (assignBlock.stmts.toList.drop 4).take 3 ++
        [.call none "fn_3_" #[570,5]] ++
        (assignBlock.stmts.toList.drop 8).take 5 ++
        [.syscall (some 591) "sol_invoke_signed_c" #[557,570,17,561,17]] := by
  decide +kernel

theorem assign_shape_cons :
    assignBlock.stmts.toList =
      assignBlock.stmts.toList.take 3 ++
        (.call none "fn_4_" #[565,212] ::
          (assignBlock.stmts.toList.drop 4).take 3 ++
          [.call none "fn_3_" #[570,5]] ++
          (assignBlock.stmts.toList.drop 8).take 5 ++
          [.syscall (some 591) "sol_invoke_signed_c" #[557,570,17,561,17]]) := by
  decide +kernel

private theorem segment_frame (ss : List Stmt) (fuel : Nat)
    (ir post : IRState) (env final : SvmMeta)
    (room : 568 ≤ ir.stackPtr.toNat)
    (checked : ss.all (fun s => MachineCpiDescriptorHelperFrame.upperStoreOnly s &&
      leafStatement s) = true)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel ss ir env =
      some (post, final)) :
    ∀ a, Buffer (ir.stackPtr - 256) 48 a → post.mem a = ir.mem a := by
  exact MachineCpiDescriptorHelperFrame.ordinary_statements_of_check
    fuel ss ir post env final room checked run

theorem allocate_prefix_frame (fuel : Nat) (ir post : IRState)
    (env final : SvmMeta) (room : 568 ≤ ir.stackPtr.toNat)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
      (allocateBlock.stmts.toList.take 13) ir env = some (post, final)) :
    ∀ a, Buffer (ir.stackPtr - 256) 48 a → post.mem a = ir.mem a := by
  exact segment_frame _ fuel ir post env final room allocate_segments.1 run

theorem allocate_tail_frame (fuel : Nat) (ir post : IRState)
    (env final : SvmMeta) (room : 568 ≤ ir.stackPtr.toNat)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
      ((allocateBlock.stmts.toList.drop 14).take 5) ir env = some (post, final)) :
    ∀ a, Buffer (ir.stackPtr - 256) 48 a → post.mem a = ir.mem a := by
  exact segment_frame _ fuel ir post env final room allocate_segments.2.2.1 run

theorem assign_prefix_frame (fuel : Nat) (ir post : IRState)
    (env final : SvmMeta) (room : 568 ≤ ir.stackPtr.toNat)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
      (assignBlock.stmts.toList.take 3) ir env = some (post, final)) :
    ∀ a, Buffer (ir.stackPtr - 256) 48 a → post.mem a = ir.mem a := by
  exact segment_frame _ fuel ir post env final room assign_segments.1 run

theorem assign_middle_frame (fuel : Nat) (ir post : IRState)
    (env final : SvmMeta) (room : 568 ≤ ir.stackPtr.toNat)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
      ((assignBlock.stmts.toList.drop 4).take 3) ir env = some (post, final)) :
    ∀ a, Buffer (ir.stackPtr - 256) 48 a → post.mem a = ir.mem a := by
  exact segment_frame _ fuel ir post env final room assign_segments.2.2.1 run

theorem assign_tail_frame (fuel : Nat) (ir post : IRState)
    (env final : SvmMeta) (room : 568 ≤ ir.stackPtr.toNat)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
      ((assignBlock.stmts.toList.drop 8).take 5) ir env = some (post, final)) :
    ∀ a, Buffer (ir.stackPtr - 256) 48 a → post.mem a = ir.mem a := by
  exact segment_frame _ fuel ir post env final room assign_segments.2.2.2.2.1 run

end VaultV1.Proofs.MachineCpiRouteCertificate
