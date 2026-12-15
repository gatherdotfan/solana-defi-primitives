import VaultV1.Proofs.MachineCpiRouteCertificate
import VaultV1.Proofs.MachineCpiDescriptorNative

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.CertifiedAdmissibility
open LeanSVM.Compiler.LowerSyscallFraming
namespace VaultV1.Proofs.MachineCpiBlockExecution
set_option maxRecDepth 1024
open ArtifactMachine MachineCpiDescriptorHelperFrame MachineCpiRouteCertificate

/-- At the reached first native CPI, a source-built Allocate image gives the
exact 48-byte descriptor frame for every returning runtime result. The
source/IR image identification is stated explicitly. -/
theorem reached_allocate_return_frame {x : LowerObservation.Input}
    {f fc depth saved ir env rest rv post env'}
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall (some 576) "sol_invoke_signed_c"
        #[557,570,17,561,17] :: rest)) ir env)
    (s u : SvmState) (vault system seeds : UInt64)
    (g : MachineCpiInputs.Geometry x.initStackSp
      (x.initStackSp - 448 + 280) vault system)
    (pin : Create.SystemKey s system)
    (image : u = Create.allocationState s system vault seeds
      (x.initStackSp - 448 + 280))
    (siteMem : ir.mem = u.mem) (siteMeta : env = u.toMeta)
    (native : u.cpiHandler = defaultCpiHandler)
    (baseline : u.cpiBaselineMem = none)
    (linked : u.linkedCalleeProgs = [])
    (run : solanaSyscallSem.call "sol_invoke_signed_c"
      (evalCallArgs ir #[557,570,17,561,17]) ir.mem env =
      some (rv,post,env')) :
    ∀ a, Buffer (x.initStackSp - 256) 48 a → post a = ir.mem a := by
  have argsEq := MachinePdaCpiArgs.reached_cpi_source_args reach
  rw [argsEq, siteMem, siteMeta] at run
  have frame := MachineCpiDescriptorNative.allocation_call_preserves
    x.initStackSp (x.initStackSp - 448 + 280) vault system seeds
    s u g pin image native baseline linked rv post env' run
  intro a inside
  exact (frame a inside).trans (congrFun siteMem.symm a)

/-- Executing only the ordinary prefix reaches its next instruction and
preserves every descriptor byte, independently of any later CPI outcome. -/
theorem ordinary_prefix_run_reach_frame {x : LowerObservation.Input} {f fc depth saved}
    (fuel : Nat) (pre suffix : List Stmt) (ir middle : IRState)
    (env : SvmMeta) (room : 568 ≤ ir.stackPtr.toNat)
    (ordinary : ∀ s ∈ pre, upperStoreOnly s = true ∧ leafStatement s = true)
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (pre ++ suffix)) ir env)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
      pre ir env = some (middle,env)) :
    Reach program entryCert helperCerts x f fc depth saved
      (.stmts suffix) middle env ∧
    (∀ a, Buffer (ir.stackPtr - 256) 48 a → middle.mem a = ir.mem a) ∧
    middle.stackPtr = ir.stackPtr := by
  induction pre generalizing ir with
  | nil =>
    rw [evalIRProgStmts_nil] at run
    cases run
    exact ⟨by simpa using reach, by intros; rfl, rfl⟩
  | cons s pre ih =>
    have first := ordinary s (List.mem_cons_self ..)
    have tail : ∀ t ∈ pre, upperStoreOnly t = true ∧ leafStatement t = true :=
      fun t member => ordinary t (List.mem_cons_of_mem _ member)
    rw [evalIRProgStmts_cons_eq] at run
    cases s with
    | syscall => simp [leafStatement] at first
    | call => simp [leafStatement] at first
    | _ =>
      dsimp only at run
      split at run
      · cases run
      · rename_i next stepRun
        have nextReach : Reach program entryCert helperCerts x f fc depth saved
            (.stmts (pre ++ suffix)) next env := by
          apply Reach.plain (by simpa only [List.cons_append] using reach)
          exact stepRun
        have spEq := LowerNarrowMask.evalIRStmt_stackPtr_eq _ _ _ stepRun
        have nextRoom : 568 ≤ next.stackPtr.toNat := by rw [spEq]; exact room
        obtain ⟨atSuffix, frame, middleStack⟩ :=
          ih next nextRoom tail nextReach run
        refine ⟨atSuffix, ?_, middleStack.trans spEq⟩
        intro a inside
        have nextInside : Buffer (next.stackPtr - 256) 48 a := by
          rw [spEq]
          exact inside
        exact (frame a nextInside).trans
          (upperStoreOnly_sound _ ir next room first.1 stepRun a inside)

/-- Peel an executed ordinary prefix while retaining its operational Reach
state and the exact descriptor-byte frame. -/
theorem ordinary_prefix_reach_frame {x : LowerObservation.Input} {f fc depth saved}
    (fuel : Nat) (pre suffix : List Stmt) (ir post : IRState)
    (env final : SvmMeta) (room : 568 ≤ ir.stackPtr.toNat)
    (ordinary : ∀ s ∈ pre, upperStoreOnly s = true ∧ leafStatement s = true)
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (pre ++ suffix)) ir env)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
      (pre ++ suffix) ir env = some (post,final)) :
    ∃ middle, Reach program entryCert helperCerts x f fc depth saved
      (.stmts suffix) middle env ∧
      evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel suffix
        middle env = some (post,final) ∧
      (∀ a, Buffer (ir.stackPtr - 256) 48 a → middle.mem a = ir.mem a) ∧
      middle.stackPtr = ir.stackPtr := by
  induction pre generalizing ir with
  | nil => exact ⟨ir, by simpa using reach, by simpa using run, by intros; rfl, rfl⟩
  | cons s pre ih =>
    have first := ordinary s (List.mem_cons_self ..)
    have tail : ∀ t ∈ pre, upperStoreOnly t = true ∧ leafStatement t = true :=
      fun t member => ordinary t (List.mem_cons_of_mem _ member)
    rw [List.cons_append, evalIRProgStmts_cons_eq] at run
    cases s with
    | syscall => simp [leafStatement] at first
    | call => simp [leafStatement] at first
    | _ =>
      dsimp only at run
      split at run
      · cases run
      · rename_i next stepRun
        have nextReach : Reach program entryCert helperCerts x f fc depth saved
            (.stmts (pre ++ suffix)) next env := by
          apply Reach.plain (by simpa only [List.cons_append] using reach)
          exact stepRun
        have spEq := LowerNarrowMask.evalIRStmt_stackPtr_eq _ _ _ stepRun
        have nextRoom : 568 ≤ next.stackPtr.toNat := by rw [spEq]; exact room
        obtain ⟨middle, atSuffix, suffixRun, frame, middleStack⟩ :=
          ih next nextRoom tail nextReach run
        refine ⟨middle, atSuffix, suffixRun, ?_, middleStack.trans spEq⟩
        intro a inside
        have nextInside : Buffer (next.stackPtr - 256) 48 a := by
          rw [spEq]
          exact inside
        exact (frame a nextInside).trans
          (upperStoreOnly_sound _ ir next room first.1 stepRun a inside)

/-- Actual operational entry into optimized block 304 reaches the Allocate
marshalling helper with its entire seed-descriptor table unchanged. -/
theorem allocate_block_to_helper {x : LowerObservation.Input}
    {ir post : IRState} {env final : SvmMeta} {fuel : Nat}
    (room : 568 ≤ ir.stackPtr.toNat)
    (reach : Reach program entryCert helperCerts x program.entry entryCert 0 []
      (.block 304) ir env)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
      allocateBlock.stmts.toList ir env = some (post,final)) :
    ∃ middle, Reach program entryCert helperCerts x program.entry entryCert 0 []
      (.stmts (.call none "fn_3_" #[570,5] ::
        (allocateBlock.stmts.toList.drop 14).take 5 ++
        [.syscall (some 576) "sol_invoke_signed_c" #[557,570,17,561,17]])) middle env ∧
      evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
        (.call none "fn_3_" #[570,5] ::
          (allocateBlock.stmts.toList.drop 14).take 5 ++
          [.syscall (some 576) "sol_invoke_signed_c" #[557,570,17,561,17]])
        middle env = some (post,final) ∧
      (∀ a, Buffer (ir.stackPtr - 256) 48 a → middle.mem a = ir.mem a) ∧
      middle.stackPtr = ir.stackPtr := by
  have body := Reach.body reach actual_allocate
  have atPrefix : Reach program entryCert helperCerts x program.entry entryCert 0 []
      (.stmts (allocateBlock.stmts.toList.take 13 ++
        (.call none "fn_3_" #[570,5] ::
          (allocateBlock.stmts.toList.drop 14).take 5 ++
          [.syscall (some 576) "sol_invoke_signed_c" #[557,570,17,561,17]]))) ir env := by
    rw [allocate_shape_cons] at body
    exact body
  have full : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
      (allocateBlock.stmts.toList.take 13 ++
        (.call none "fn_3_" #[570,5] ::
          (allocateBlock.stmts.toList.drop 14).take 5 ++
          [.syscall (some 576) "sol_invoke_signed_c" #[557,570,17,561,17]]))
      ir env = some (post,final) := by
    rw [allocate_shape_cons] at run
    exact run
  exact ordinary_prefix_reach_frame fuel _ _ ir post env final room
    (fun s member => Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp allocate_segments.1 s member)) atPrefix full

/-- Reached Allocate helper entry after executing only the ordinary prefix.
No later helper or CPI success is needed. -/
theorem allocate_prefix_reaches_helper {x : LowerObservation.Input}
    {ir middle : IRState} {env : SvmMeta} {fuel : Nat}
    (room : 568 ≤ ir.stackPtr.toNat)
    (reach : Reach program entryCert helperCerts x program.entry entryCert 0 []
      (.block 304) ir env)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
      (allocateBlock.stmts.toList.take 13) ir env = some (middle,env)) :
    Reach program entryCert helperCerts x program.entry entryCert 0 []
      (.stmts (.call none "fn_3_" #[570,5] ::
        (allocateBlock.stmts.toList.drop 14).take 5 ++
        [.syscall (some 576) "sol_invoke_signed_c" #[557,570,17,561,17]])) middle env ∧
      (∀ a, Buffer (ir.stackPtr - 256) 48 a → middle.mem a = ir.mem a) ∧
      middle.stackPtr = ir.stackPtr := by
  have body := Reach.body reach actual_allocate
  rw [allocate_shape_cons] at body
  exact ordinary_prefix_run_reach_frame fuel _ _ ir middle env room
    (fun s member => Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp allocate_segments.1 s member)) body run

/-- Reached Assign pubkey-copy helper entry after executing only its ordinary
prefix. The preceding Allocate result may have changed account bytes. -/
theorem assign_prefix_reaches_copy {x : LowerObservation.Input}
    {ir middle : IRState} {env : SvmMeta} {fuel : Nat}
    (room : 568 ≤ ir.stackPtr.toNat)
    (reach : Reach program entryCert helperCerts x program.entry entryCert 0 []
      (.block 311) ir env)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
      (assignBlock.stmts.toList.take 3) ir env = some (middle,env)) :
    Reach program entryCert helperCerts x program.entry entryCert 0 []
      (.stmts (.call none "fn_4_" #[565,212] ::
        (assignBlock.stmts.toList.drop 4).take 3 ++
        [.call none "fn_3_" #[570,5]] ++
        (assignBlock.stmts.toList.drop 8).take 5 ++
        [.syscall (some 591) "sol_invoke_signed_c" #[557,570,17,561,17]])) middle env ∧
      (∀ a, Buffer (ir.stackPtr - 256) 48 a → middle.mem a = ir.mem a) ∧
      middle.stackPtr = ir.stackPtr := by
  have body := Reach.body reach actual_assign
  rw [assign_shape_cons] at body
  exact ordinary_prefix_run_reach_frame fuel _ _ ir middle env room
    (fun s member => Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp assign_segments.1 s member)) body run

/-- At the reached Allocate helper call, the exact helper execution and every
ordinary tail store leave all six signer descriptors unchanged. -/
theorem allocate_helper_tail_frame {x : LowerObservation.Input}
    {f fc saved ir env final post}
    (room : 568 ≤ x.initStackSp.toNat)
    (stack : ir.stackPtr = x.initStackSp)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call none "fn_3_" #[570,5] ::
        (allocateBlock.stmts.toList.drop 14).take 5 ++
        [.syscall (some 576) "sol_invoke_signed_c" #[557,570,17,561,17]])) ir env)
    (fuel : Nat)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
      (.call none "fn_3_" #[570,5] ::
        (allocateBlock.stmts.toList.drop 14).take 5) ir env = some (post,final)) :
    ∀ a, Buffer (x.initStackSp - 256) 48 a → post.mem a = ir.mem a := by
  rw [evalIRProgStmts_cons_eq] at run
  simp only [MachineWriteInfoExecution.actual_helper] at run
  split at run
  · rename_i size
    cases helper : evalIRProgBlocks program solanaSyscallSem
        MachineWriteInfoExecution.writeFunction fuel 0
        (initFuncIRState MachineWriteInfoExecution.writeFunction
          (#[570,5].toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
          ir.rodataBase ir.rodataBytes) env with
    | stuck => simp only [helper] at run; cases run
    | halted rv mem' env' =>
      simp only [helper] at run
      have helperFrame := reached_write_info reach room fuel rv mem' env' helper
      have tailFrame := allocate_tail_frame fuel (ir.setMem mem') post env' final
        (by simpa only [IRState.setMem_stackPtr, stack] using room) run
      intro a inside
      have nextInside : Buffer ((ir.setMem mem').stackPtr - 256) 48 a := by
        simpa only [IRState.setMem_stackPtr, stack] using inside
      have afterTail := tailFrame a nextInside
      simpa only [IRState.setMem_mem] using
        afterTail.trans (helperFrame a inside)
  · cases run

/-- The reached Assign account-info helper and its exact ordinary tail also
preserve the full seed descriptor table. -/
theorem assign_info_tail_frame {x : LowerObservation.Input}
    {f fc saved ir env final post}
    (room : 568 ≤ x.initStackSp.toNat)
    (stack : ir.stackPtr = x.initStackSp)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call none "fn_3_" #[570,5] ::
        (assignBlock.stmts.toList.drop 8).take 5 ++
        [.syscall (some 591) "sol_invoke_signed_c" #[557,570,17,561,17]])) ir env)
    (fuel : Nat)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
      (.call none "fn_3_" #[570,5] ::
        (assignBlock.stmts.toList.drop 8).take 5) ir env = some (post,final)) :
    ∀ a, Buffer (x.initStackSp - 256) 48 a → post.mem a = ir.mem a := by
  rw [evalIRProgStmts_cons_eq] at run
  simp only [MachineWriteInfoExecution.actual_helper] at run
  split at run
  · rename_i size
    cases helper : evalIRProgBlocks program solanaSyscallSem
        MachineWriteInfoExecution.writeFunction fuel 0
        (initFuncIRState MachineWriteInfoExecution.writeFunction
          (#[570,5].toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
          ir.rodataBase ir.rodataBytes) env with
    | stuck => simp only [helper] at run; cases run
    | halted rv mem' env' =>
      simp only [helper] at run
      have helperFrame := reached_write_info reach room fuel rv mem' env' helper
      have tailFrame := assign_tail_frame fuel (ir.setMem mem') post env' final
        (by simpa only [IRState.setMem_stackPtr, stack] using room) run
      intro a inside
      have nextInside : Buffer ((ir.setMem mem').stackPtr - 256) 48 a := by
        simpa only [IRState.setMem_stackPtr, stack] using inside
      have afterTail := tailFrame a nextInside
      simpa only [IRState.setMem_mem] using
        afterTail.trans (helperFrame a inside)
  · cases run

/-- The reached Assign pubkey-copy helper and its exact ordinary middle
stores preserve the seed-descriptor table before account-info marshalling. -/
theorem assign_copy_middle_frame {x : LowerObservation.Input}
    {f fc saved ir env final post}
    (room : 568 ≤ x.initStackSp.toNat)
    (stack : ir.stackPtr = x.initStackSp)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call none "fn_4_" #[565,212] ::
        (assignBlock.stmts.toList.drop 4).take 3 ++
        [.call none "fn_3_" #[570,5]] ++
        (assignBlock.stmts.toList.drop 8).take 5 ++
        [.syscall (some 591) "sol_invoke_signed_c" #[557,570,17,561,17]])) ir env)
    (fuel : Nat)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
      (.call none "fn_4_" #[565,212] ::
        (assignBlock.stmts.toList.drop 4).take 3) ir env = some (post,final)) :
    ∀ a, Buffer (x.initStackSp - 256) 48 a → post.mem a = ir.mem a := by
  rw [evalIRProgStmts_cons_eq] at run
  simp only [MachinePubkeyCopyExecution.actual_helper] at run
  split at run
  · rename_i size
    cases helper : evalIRProgBlocks program solanaSyscallSem
        MachinePubkeyCopyExecution.copyFunction fuel 0
        (initFuncIRState MachinePubkeyCopyExecution.copyFunction
          (#[565,212].toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
          ir.rodataBase ir.rodataBytes) env with
    | stuck => simp only [helper] at run; cases run
    | halted rv mem' env' =>
      simp only [helper] at run
      have helperFrame := reached_copy_key reach room fuel rv mem' env' helper
      have middleFrame := assign_middle_frame fuel (ir.setMem mem') post env' final
        (by simpa only [IRState.setMem_stackPtr, stack] using room) run
      intro a inside
      have nextInside : Buffer ((ir.setMem mem').stackPtr - 256) 48 a := by
        simpa only [IRState.setMem_stackPtr, stack] using inside
      have afterMiddle := middleFrame a nextInside
      simpa only [IRState.setMem_mem] using
        afterMiddle.trans (helperFrame a inside)
  · cases run

/-- An actual reached Assign key-copy call followed by its three ordinary
stores reaches the account-info helper with all seed descriptors preserved.
Only this prefix is executed; the later CPI may still reject or trap. -/
theorem assign_copy_reaches_info {x : LowerObservation.Input}
    {f fc saved ir env middle}
    (room : 568 ≤ x.initStackSp.toNat)
    (stack : ir.stackPtr = x.initStackSp)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call none "fn_4_" #[565,212] ::
        (assignBlock.stmts.toList.drop 4).take 3 ++
        [.call none "fn_3_" #[570,5]] ++
        (assignBlock.stmts.toList.drop 8).take 5 ++
        [.syscall (some 591) "sol_invoke_signed_c" #[557,570,17,561,17]])) ir env)
    (fuel : Nat)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
      (.call none "fn_4_" #[565,212] ::
        (assignBlock.stmts.toList.drop 4).take 3) ir env = some (middle,env)) :
    Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call none "fn_3_" #[570,5] ::
        (assignBlock.stmts.toList.drop 8).take 5 ++
        [.syscall (some 591) "sol_invoke_signed_c" #[557,570,17,561,17]])) middle env ∧
      (∀ a, Buffer (x.initStackSp - 256) 48 a → middle.mem a = ir.mem a) ∧
      middle.stackPtr = ir.stackPtr := by
  rw [evalIRProgStmts_cons_eq] at run
  simp only [MachinePubkeyCopyExecution.actual_helper] at run
  split at run
  · rename_i size
    cases helper : evalIRProgBlocks program solanaSyscallSem
        MachinePubkeyCopyExecution.copyFunction fuel 0
        (initFuncIRState MachinePubkeyCopyExecution.copyFunction
          (#[565,212].toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
          ir.rodataBase ir.rodataBytes) env with
    | stuck => simp only [helper] at run; cases run
    | halted rv mem' env' =>
      simp only [helper] at run
      have result := MachinePubkeyCopyExecution.returns (ir.vregs 565) (ir.vregs 212)
        (ir.stackPtr + 4096) ir.rodataBase ir.rodataBytes ir.mem env fuel
        rv mem' env' helper
      have hostEq : env' = env := result.2.2
      subst env'
      have copyFrame := reached_copy_key reach room fuel rv mem' env helper
      have afterCopy : Reach program entryCert helperCerts x f fc 0 saved
          (.stmts ((assignBlock.stmts.toList.drop 4).take 3 ++
            [.call none "fn_3_" #[570,5]] ++
            (assignBlock.stmts.toList.drop 8).take 5 ++
            [.syscall (some 591) "sol_invoke_signed_c" #[557,570,17,561,17]]))
          (ir.setMem mem') env := by
        exact Reach.resume reach MachinePubkeyCopyExecution.actual_helper (by decide) helper
      have nextRoom : 568 ≤ (ir.setMem mem').stackPtr.toNat := by
        simpa only [IRState.setMem_stackPtr, stack] using room
      have peeled := ordinary_prefix_run_reach_frame fuel
        ((assignBlock.stmts.toList.drop 4).take 3)
        (.call none "fn_3_" #[570,5] ::
          (assignBlock.stmts.toList.drop 8).take 5 ++
          [.syscall (some 591) "sol_invoke_signed_c" #[557,570,17,561,17]])
        (ir.setMem mem') middle env nextRoom
        (fun s member => Bool.and_eq_true_iff.mp
          (List.all_eq_true.mp assign_segments.2.2.1 s member))
        (by simpa only [List.append_assoc, List.singleton_append] using afterCopy) run
      refine ⟨peeled.1, ?_, ?_⟩
      · intro a inside
        have fromCopy : Buffer ((ir.setMem mem').stackPtr - 256) 48 a := by
          simpa only [IRState.setMem_stackPtr, stack] using inside
        have fromMiddle := peeled.2.1 a fromCopy
        simpa only [IRState.setMem_mem] using fromMiddle.trans (copyFrame a inside)
      · simpa only [IRState.setMem_stackPtr] using peeled.2.2
  · cases run

/-- From the reached Assign account-info helper, execution of only the helper
and its ordinary tail reaches the second native CPI with every descriptor
byte preserved. The CPI outcome is unrestricted. -/
theorem assign_info_reaches_cpi {x : LowerObservation.Input}
    {f fc saved ir env middle}
    (room : 568 ≤ x.initStackSp.toNat)
    (stack : ir.stackPtr = x.initStackSp)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call none "fn_3_" #[570,5] ::
        (assignBlock.stmts.toList.drop 8).take 5 ++
        [.syscall (some 591) "sol_invoke_signed_c" #[557,570,17,561,17]])) ir env)
    (fuel : Nat)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
      (.call none "fn_3_" #[570,5] ::
        (assignBlock.stmts.toList.drop 8).take 5) ir env = some (middle,env)) :
    Reach program entryCert helperCerts x f fc 0 saved
      (.stmts [.syscall (some 591) "sol_invoke_signed_c"
        #[557,570,17,561,17]]) middle env ∧
      (∀ a, Buffer (x.initStackSp - 256) 48 a → middle.mem a = ir.mem a) ∧
      middle.stackPtr = ir.stackPtr := by
  rw [evalIRProgStmts_cons_eq] at run
  simp only [MachineWriteInfoExecution.actual_helper] at run
  split at run
  · rename_i size
    cases helper : evalIRProgBlocks program solanaSyscallSem
        MachineWriteInfoExecution.writeFunction fuel 0
        (initFuncIRState MachineWriteInfoExecution.writeFunction
          (#[570,5].toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
          ir.rodataBase ir.rodataBytes) env with
    | stuck => simp only [helper] at run; cases run
    | halted rv mem' env' =>
      simp only [helper] at run
      have result := MachineWriteInfoExecution.returns (ir.vregs 570) (ir.vregs 5)
        (ir.stackPtr + 4096) ir.rodataBase ir.rodataBytes ir.mem env fuel
        rv mem' env' helper
      have hostEq : env' = env := result.2.2
      subst env'
      have helperFrame := reached_write_info reach room fuel rv mem' env helper
      have afterHelper : Reach program entryCert helperCerts x f fc 0 saved
          (.stmts ((assignBlock.stmts.toList.drop 8).take 5 ++
            [.syscall (some 591) "sol_invoke_signed_c" #[557,570,17,561,17]]))
          (ir.setMem mem') env := by
        exact Reach.resume reach MachineWriteInfoExecution.actual_helper (by decide) helper
      have nextRoom : 568 ≤ (ir.setMem mem').stackPtr.toNat := by
        simpa only [IRState.setMem_stackPtr, stack] using room
      have peeled := ordinary_prefix_run_reach_frame fuel
        ((assignBlock.stmts.toList.drop 8).take 5)
        [.syscall (some 591) "sol_invoke_signed_c" #[557,570,17,561,17]]
        (ir.setMem mem') middle env nextRoom
        (fun s member => Bool.and_eq_true_iff.mp
          (List.all_eq_true.mp assign_segments.2.2.2.2.1 s member))
        afterHelper run
      refine ⟨peeled.1, ?_, ?_⟩
      · intro a inside
        have fromHelper : Buffer ((ir.setMem mem').stackPtr - 256) 48 a := by
          simpa only [IRState.setMem_stackPtr, stack] using inside
        have fromTail := peeled.2.1 a fromHelper
        simpa only [IRState.setMem_mem] using fromTail.trans (helperFrame a inside)
      · simpa only [IRState.setMem_stackPtr] using peeled.2.2
  · cases run

/-- From the reached Allocate account-info helper, execution of only the
helper and its ordinary tail reaches the first native CPI with every
descriptor byte preserved, independent of the CPI outcome. -/
theorem allocate_info_reaches_cpi {x : LowerObservation.Input}
    {f fc saved ir env middle}
    (room : 568 ≤ x.initStackSp.toNat)
    (stack : ir.stackPtr = x.initStackSp)
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call none "fn_3_" #[570,5] ::
        (allocateBlock.stmts.toList.drop 14).take 5 ++
        [.syscall (some 576) "sol_invoke_signed_c" #[557,570,17,561,17]])) ir env)
    (fuel : Nat)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel
      (.call none "fn_3_" #[570,5] ::
        (allocateBlock.stmts.toList.drop 14).take 5) ir env = some (middle,env)) :
    Reach program entryCert helperCerts x f fc 0 saved
      (.stmts [.syscall (some 576) "sol_invoke_signed_c"
        #[557,570,17,561,17]]) middle env ∧
      (∀ a, Buffer (x.initStackSp - 256) 48 a → middle.mem a = ir.mem a) ∧
      middle.stackPtr = ir.stackPtr := by
  rw [evalIRProgStmts_cons_eq] at run
  simp only [MachineWriteInfoExecution.actual_helper] at run
  split at run
  · rename_i size
    cases helper : evalIRProgBlocks program solanaSyscallSem
        MachineWriteInfoExecution.writeFunction fuel 0
        (initFuncIRState MachineWriteInfoExecution.writeFunction
          (#[570,5].toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
          ir.rodataBase ir.rodataBytes) env with
    | stuck => simp only [helper] at run; cases run
    | halted rv mem' env' =>
      simp only [helper] at run
      have result := MachineWriteInfoExecution.returns (ir.vregs 570) (ir.vregs 5)
        (ir.stackPtr + 4096) ir.rodataBase ir.rodataBytes ir.mem env fuel
        rv mem' env' helper
      have hostEq : env' = env := result.2.2
      subst env'
      have helperFrame := reached_write_info reach room fuel rv mem' env helper
      have afterHelper : Reach program entryCert helperCerts x f fc 0 saved
          (.stmts ((allocateBlock.stmts.toList.drop 14).take 5 ++
            [.syscall (some 576) "sol_invoke_signed_c" #[557,570,17,561,17]]))
          (ir.setMem mem') env := by
        exact Reach.resume reach MachineWriteInfoExecution.actual_helper (by decide) helper
      have nextRoom : 568 ≤ (ir.setMem mem').stackPtr.toNat := by
        simpa only [IRState.setMem_stackPtr, stack] using room
      have peeled := ordinary_prefix_run_reach_frame fuel
        ((allocateBlock.stmts.toList.drop 14).take 5)
        [.syscall (some 576) "sol_invoke_signed_c" #[557,570,17,561,17]]
        (ir.setMem mem') middle env nextRoom
        (fun s member => Bool.and_eq_true_iff.mp
          (List.all_eq_true.mp allocate_segments.2.2.1 s member))
        afterHelper run
      refine ⟨peeled.1, ?_, ?_⟩
      · intro a inside
        have fromHelper : Buffer ((ir.setMem mem').stackPtr - 256) 48 a := by
          simpa only [IRState.setMem_stackPtr, stack] using inside
        have fromTail := peeled.2.1 a fromHelper
        simpa only [IRState.setMem_mem] using fromTail.trans (helperFrame a inside)
      · simpa only [IRState.setMem_stackPtr] using peeled.2.2
  · cases run

end VaultV1.Proofs.MachineCpiBlockExecution
