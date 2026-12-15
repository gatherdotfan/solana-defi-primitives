import VaultV1.Proofs.MachineSeedVisibilityFrame
import VaultV1.Proofs.MachineExecutionReach
import VaultV1.Proofs.MachineExtendedParserMemory

open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ProgramCallRefinement
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.LowerSyscallFraming
namespace VaultV1.Proofs.MachineSeedPreparation
open ArtifactMachine MachineFrameGeometry MachinePdaDescriptors
set_option maxRecDepth 4096

noncomputable def vaultBlock : Block := (findBlock? program.entry.blocks.toList 298).getD default

theorem actual_vault : findBlock? program.entry.blocks.toList 298 = some vaultBlock := by decide +kernel

theorem vault_shape : vaultBlock.stmts.toList = vaultBlock.stmts.toList.take 10 ++
    [.syscall (some 541) "sol_try_find_program_address" #[534,209,212,535,536]] := by decide +kernel

/-- The actual final PDA call produces a state whose first two signer-seed
references are visible. Its outputs cannot overwrite their descriptor table. -/
theorem pda_output {x : LowerObservation.Input} {specs ixLen fc saved ir env fuel post final}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (room : 568 ≤ x.initStackSp.toNat) (stackLow : x.initStackSp.toNat ≤ ACC_MEM_LO.toNat)
    (reach : Reach program entryCert helperCerts x program.entry fc 0 saved (.block 298) ir env)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
      vaultBlock.stmts.toList ir env = some (post,final)) :
    RefBytesVisible (privateRegion x.initStackSp) (SvmState.ofMemMeta post.mem final)
      (x.initStackSp - 256) 2 := by
  have body := Reach.body reach actual_vault
  rw [vault_shape] at body run
  rw [MachineCpiPrefixReach.eval_append] at run
  cases first : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
      (vaultBlock.stmts.toList.take 10) ir env with
  | none => simp only [first,Option.bind_none] at run; cases run
  | some pair =>
    rcases pair with ⟨middle,host⟩
    simp only [first,Option.bind_some] at run
    have atCall := MachineExecutionReach.executed_prefix fuel _ _ ir middle env host body first
    have visible := MachinePdaNamespaceVisibility.vault_references layout headroom room stackLow atCall
    rw [evalIRProgStmts_cons_eq] at run
    dsimp only at run
    split at run
    · cases run
    · rename_i rv mem metadata called
      have args := MachinePdaCpiArgs.reached_vault_args atCall
      rw [args] at called
      have frame := MachinePdaDescriptorCarry.vault_prefix_descriptors_preserved
        x.initStackSp _ _ _ room middle.mem host rv mem metadata called
      rw [evalIRProgStmts_nil] at run
      cases run
      have result := MachineSeedVisibilityFrame.two _ room (SvmState.ofMemMeta middle.mem host)
        (SvmState.ofMemMeta mem final) frame visible
      exact result

theorem readonly_checked : program.entry.blocks.toList.all (fun b =>
    if b.id == 300 || b.id == 306 then
      b.stmts.toList.all MachineExtendedParserMemory.readonly else true) = true := by decide +kernel

theorem readonly_memory {b : Block} {fuel ir post env final}
    (member : b ∈ program.entry.blocks.toList) (selected : b.id = 300 ∨ b.id = 306)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
      b.stmts.toList ir env = some (post,final)) : post.mem = ir.mem := by
  have checked := List.all_eq_true.mp readonly_checked b member
  have read : b.stmts.toList.all MachineExtendedParserMemory.readonly = true := by
    rcases selected with first | second
    · simpa [first] using checked
    · simpa [second] using checked
  exact MachineExtendedParserMemory.statements fuel b.stmts.toList ir post env final
    (List.all_eq_true.mp read) run

private theorem sub_nat (sp : UInt64) (room : 568 ≤ sp.toNat) (d : Nat) (bound : d ≤ 568) (positive : 0 < d) :
    (sp - UInt64.ofNat d).toNat = sp.toNat - d := by
  simpa using MachineWriteInfoExecution.stack_byte_nat sp room d 0 bound positive

def guardState (s : SvmState) (sp bump : UInt64) : SvmState :=
  (s.writeU64 (sp - 224) bump).writeU64 (sp - 216) 1

/-- Installing the bump descriptor extends the two visible PDA seeds with one
visible workspace byte; it does not change the first two descriptors. -/
theorem guard_references (sp : UInt64) (room : 568 ≤ sp.toNat) (s : SvmState)
    (visible : RefBytesVisible (privateRegion sp) s (sp - 256) 2) :
    RefBytesVisible (privateRegion sp) (guardState s sp (sp - 176)) (sp - 256) 3 := by
  have p := sub_nat sp room 224 (by decide) (by decide)
  have n := sub_nat sp room 216 (by decide) (by decide)
  have base := sub_nat sp room 256 (by decide) (by decide)
  simp only [UInt64.reduceOfNat] at p n base
  have limit := sp.toNat_lt
  have frame : ∀ a, Buffer (sp - 256) 32 a → (guardState s sp (sp - 176)).mem a = s.mem a := by
    intro a inside
    change (sp - 256).toNat ≤ a.toNat ∧ a.toNat < (sp - 256).toNat + 32 at inside
    rw [base] at inside
    unfold guardState
    rw [mem_writeU64_outside_span _ _ _ _ (by rw [n]; omega) (by
      change ¬ ((sp - 216).toNat ≤ a.toNat ∧ a.toNat < (sp - 216).toNat + 8)
      rw [n]; omega)]
    exact mem_writeU64_outside_span _ _ _ _ (by rw [p]; omega) (by
      change ¬ ((sp - 224).toNat ≤ a.toNat ∧ a.toNat < (sp - 224).toNat + 8)
      rw [p]; omega)
  have first := MachineSeedVisibilityFrame.two sp room s _ frame visible
  simp only [RefBytesVisible] at first ⊢
  refine ⟨first.1,first.2.1,?_,trivial⟩
  have ptrAddress : sp - 256 + 16 + 16 = sp - 224 := by
    simp only [UInt64.sub_eq_add_neg,UInt64.add_assoc]; rfl
  have lenAddress : sp - 256 + 16 + 16 + 8 = sp - 216 := by
    simp only [UInt64.sub_eq_add_neg,UInt64.add_assoc]; rfl
  rw [ptrAddress, show sp - 224 + 8 = sp - 216 by
    simp only [UInt64.sub_eq_add_neg,UInt64.add_assoc]; rfl]
  unfold guardState
  rw [SvmState.readU64_writeU64_same,
    readU64_writeU64_disjoint_span _ _ _ _ (by rw [n]; omega) (by rw [p]; omega)
      (Or.inr (by change (sp - 224).toNat + 8 ≤ (sp - 216).toNat; rw [p,n]; omega)),
    SvmState.readU64_writeU64_same]
  have bytes := MachineCpiVisibility.bytes_of_offsets _ _ _
    (MachineCpiVisibility.workspace_offsets sp room 272 1 (by decide))
  have address : sp - 448 + UInt64.ofNat 272 = sp - 176 := by
    simp only [UInt64.sub_eq_add_neg,UInt64.add_assoc]; rfl
  rw [address] at bytes
  exact bytes

end VaultV1.Proofs.MachineSeedPreparation
