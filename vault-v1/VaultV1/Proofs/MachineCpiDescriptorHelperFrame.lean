import VaultV1.Proofs.MachineWriteInfoExecution
import VaultV1.Proofs.MachinePubkeyCopyExecution

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerSyscallFraming
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerProofs
namespace VaultV1.Proofs.MachineCpiDescriptorHelperFrame
open ArtifactMachine

/-- Both optimized marshalling helpers leave the entire live 48-byte seed
descriptor table untouched. This includes all six descriptor words. -/
theorem write_info (sp : UInt64) (room : 568 ≤ sp.toNat)
    (mem : UInt64 → UInt8) (acc a : UInt64)
    (inside : Buffer (sp - 256) 48 a) :
    SourceAccountInfo.infoMemory mem (sp - 112) acc a = mem a := by
  apply MachineWriteInfoExecution.memory_outside
  intro k hk same
  have desc : (sp - 256).toNat = sp.toNat - 256 := by
    have h := MachineWriteInfoExecution.stack_byte_nat sp room 256 0 (by decide) (by decide)
    simpa using h
  have out := MachineWriteInfoExecution.stack_byte_nat sp room 112 k (by decide) (by omega)
  change (sp - 112 + UInt64.ofNat k).toNat = sp.toNat - 112 + k at out
  rw [same] at inside
  change (sp - 256).toNat ≤ (sp - 112 + UInt64.ofNat k).toNat ∧
    (sp - 112 + UInt64.ofNat k).toNat < (sp - 256).toNat + 48 at inside
  rw [desc, out] at inside
  omega

theorem copy_key (sp : UInt64) (room : 568 ≤ sp.toNat)
    (mem : UInt64 → UInt8) (src a : UInt64)
    (inside : Buffer (sp - 256) 48 a) :
    MachinePubkeyCopyExecution.copyMemory mem (sp - 52) src a = mem a := by
  apply MachinePubkeyCopyExecution.memory_outside
  intro k hk same
  have desc : (sp - 256).toNat = sp.toNat - 256 := by
    have h := MachineWriteInfoExecution.stack_byte_nat sp room 256 0 (by decide) (by decide)
    simpa using h
  have out := MachineWriteInfoExecution.stack_byte_nat sp room 52 k (by decide) (by omega)
  change (sp - 52 + UInt64.ofNat k).toNat = sp.toNat - 52 + k at out
  rw [same] at inside
  change (sp - 256).toNat ≤ (sp - 52 + UInt64.ofNat k).toNat ∧
    (sp - 52 + UInt64.ofNat k).toNat < (sp - 256).toNat + 48 at inside
  rw [desc, out] at inside
  omega

/-- Every upper-workspace store after the final bump descriptor has been
written is disjoint from the 48-byte descriptor table. -/
theorem upper_store (sp : UInt64) (room : 568 ≤ sp.toNat)
    (mem : UInt64 → UInt8) (d : Nat) (sz : LeanSVM.SBPF.MemSize)
    (value : UInt64) (a : UInt64) (inside : Buffer (sp - 256) 48 a)
    (lower : 8 ≤ d) (upper : d ≤ 168) (width : memSizeNat sz ≤ 8) :
    storeBytes mem (sp - UInt64.ofNat d) sz value a = mem a := by
  apply storeBytes_eq_outside
  intro k hk same
  have dBase : (sp - 256).toNat = sp.toNat - 256 := by
    have h := MachineWriteInfoExecution.stack_byte_nat sp room 256 0 (by decide) (by decide)
    simpa using h
  have addr := MachineWriteInfoExecution.stack_byte_nat sp room d k (by omega) (by omega)
  change (sp - UInt64.ofNat d + UInt64.ofNat k).toNat = sp.toNat - d + k at addr
  rw [same] at inside
  change (sp - 256).toNat ≤ (sp - UInt64.ofNat d + UInt64.ofNat k).toNat ∧
    (sp - UInt64.ofNat d + UInt64.ofNat k).toNat < (sp - 256).toNat + 48 at inside
  rw [dBase, addr] at inside
  omega

theorem reached_upper_store (ir post : IRState) (sz : LeanSVM.SBPF.MemSize)
    (off : Int16) (src : VReg) (d : Nat)
    (room : 568 ≤ ir.stackPtr.toNat) (lower : 8 ≤ d) (upper : d ≤ 168)
    (width : memSizeNat sz ≤ 8) (offset : signExt16 off = -(UInt64.ofNat d))
    (run : evalIRStmt (.storeStack sz off src) ir = some post) :
    ∀ a, Buffer (ir.stackPtr - 256) 48 a → post.mem a = ir.mem a := by
  simp only [evalIRStmt] at run
  cases run
  intro a inside
  simpa only [IRState.setMem_mem, offset, UInt64.add_neg_eq_sub] using
    upper_store ir.stackPtr room ir.mem d sz (ir.vregs src) a inside lower upper width

theorem reached_upper_store_imm (ir post : IRState) (sz : LeanSVM.SBPF.MemSize)
    (off : Int16) (imm : Int32) (d : Nat)
    (room : 568 ≤ ir.stackPtr.toNat) (lower : 8 ≤ d) (upper : d ≤ 168)
    (width : memSizeNat sz ≤ 8) (offset : signExt16 off = -(UInt64.ofNat d))
    (run : evalIRStmt (.storeStackImm sz off imm) ir = some post) :
    ∀ a, Buffer (ir.stackPtr - 256) 48 a → post.mem a = ir.mem a := by
  simp only [evalIRStmt] at run
  cases run
  intro a inside
  simpa only [IRState.setMem_mem, offset, UInt64.add_neg_eq_sub] using
    upper_store ir.stackPtr room ir.mem d sz (signExt32 imm) a inside lower upper width

/-- This checks the optimized blocks from the first CPI through the second:
their ordinary memory writes are confined to stack offsets -168 through -8.
The helper calls and native CPI have separate frame theorems above. -/
def upperStoreOnly : Stmt → Bool
  | .storeStack sz off _ =>
      decide (8 ≤ -off.toInt ∧ -off.toInt ≤ 168 ∧ memSizeNat sz ≤ 8)
  | .storeStackImm sz off _ =>
      decide (8 ≤ -off.toInt ∧ -off.toInt ≤ 168 ∧ memSizeNat sz ≤ 8)
  | .store .. | .storeImm .. => false
  | _ => true

theorem checked_cpi_blocks :
    (program.entry.blocks.toList.filter
      (fun b => ([304, 305, 306, 307, 308, 309, 310, 311] : List BlockId).contains b.id)).all
      (fun b => b.stmts.toList.all upperStoreOnly) = true := by
  decide +kernel

private theorem offset_spec (off : Int16)
    (lower : 8 ≤ -off.toInt) (upper : -off.toInt ≤ 168) :
    ∃ d : Nat, 8 ≤ d ∧ d ≤ 168 ∧ signExt16 off = -(UInt64.ofNat d) := by
  let d := (-off.toInt).toNat
  have dLower : 8 ≤ d := by dsimp [d]; omega
  have dUpper : d ≤ 168 := by dsimp [d]; omega
  have neg : off.toInt = -(d : Int) := by dsimp [d]; omega
  refine ⟨d, dLower, dUpper, ?_⟩
  rw [LeanSVM.Compiler.LowerHelperABI.signExt16_ofInt, neg,
    UInt64.ofInt_neg, MachineFrameGeometry.ofInt_nat]

/-- Soundness of the finite ordinary-store inventory for the complete
descriptor table. Calls and syscalls are handled by their separate frames. -/
theorem upperStoreOnly_sound (s : Stmt) (ir post : IRState)
    (room : 568 ≤ ir.stackPtr.toNat)
    (safe : upperStoreOnly s = true)
    (run : evalIRStmt s ir = some post) :
    ∀ a, Buffer (ir.stackPtr - 256) 48 a → post.mem a = ir.mem a := by
  cases s with
  | store => simp [upperStoreOnly] at safe
  | storeImm => simp [upperStoreOnly] at safe
  | storeStack sz off src =>
    have bounds : 8 ≤ -off.toInt ∧ -off.toInt ≤ 168 ∧ memSizeNat sz ≤ 8 := by
      simpa only [upperStoreOnly, decide_eq_true_eq] using safe
    obtain ⟨d, low, high, sign⟩ := offset_spec off bounds.1 bounds.2.1
    exact reached_upper_store ir post sz off src d room low high bounds.2.2 sign run
  | storeStackImm sz off imm =>
    have bounds : 8 ≤ -off.toInt ∧ -off.toInt ≤ 168 ∧ memSizeNat sz ≤ 8 := by
      simpa only [upperStoreOnly, decide_eq_true_eq] using safe
    obtain ⟨d, low, high, sign⟩ := offset_spec off bounds.1 bounds.2.1
    exact reached_upper_store_imm ir post sz off imm d room low high bounds.2.2 sign run
  | binOp op dst lhs rhs =>
    simp only [evalIRStmt] at run
    split at run
    · cases run
    · split at run
      · cases run
      · cases run
        intro _ _
        rfl
  | binImm op dst lhs imm =>
    simp only [evalIRStmt] at run
    split at run
    · cases run
    · split at run
      · cases run
      · cases run
        intro _ _
        rfl
  | syscall => simp [evalIRStmt] at run
  | call => simp [evalIRStmt] at run
  | _ =>
    cases run
    intro _ _
    rfl

/-- Any ordinary optimized statement sequence certified by the inventory
preserves the full descriptor table, with no bound on its length. -/
theorem ordinary_statements (fuel : Nat) (ss : List Stmt)
    (ir post : IRState) (env final : SvmMeta)
    (room : 568 ≤ ir.stackPtr.toNat)
    (all : ∀ s ∈ ss, upperStoreOnly s = true ∧ leafStatement s = true)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel ss ir env =
      some (post, final)) :
    ∀ a, Buffer (ir.stackPtr - 256) 48 a → post.mem a = ir.mem a := by
  induction ss generalizing ir env with
  | nil =>
    rw [evalIRProgStmts_nil] at run
    cases run
    intro _ _
    rfl
  | cons s rest ih =>
    have first := all s (List.mem_cons_self ..)
    have tail : ∀ t ∈ rest, upperStoreOnly t = true ∧ leafStatement t = true :=
      fun t member => all t (List.mem_cons_of_mem _ member)
    rw [evalIRProgStmts_cons_eq] at run
    cases s with
    | syscall => simp [leafStatement] at first
    | call => simp [leafStatement] at first
    | _ =>
      dsimp only at run
      split at run
      · cases run
      · rename_i next stepRun
        have spEq := LowerNarrowMask.evalIRStmt_stackPtr_eq _ _ _ stepRun
        have nextRoom : 568 ≤ next.stackPtr.toNat := by rw [spEq]; exact room
        have preserved := ih _ _ nextRoom tail run
        intro a inside
        have nextInside : Buffer (next.stackPtr - 256) 48 a := by
          rw [spEq]
          exact inside
        exact (preserved a nextInside).trans
          (upperStoreOnly_sound _ ir next room first.1 stepRun a inside)

theorem ordinary_statements_of_check (fuel : Nat) (ss : List Stmt)
    (ir post : IRState) (env final : SvmMeta)
    (room : 568 ≤ ir.stackPtr.toNat)
    (checked : ss.all (fun s => upperStoreOnly s && leafStatement s) = true)
    (run : evalIRProgBlocks.evalIRProgStmts program solanaSyscallSem fuel ss ir env =
      some (post, final)) :
    ∀ a, Buffer (ir.stackPtr - 256) 48 a → post.mem a = ir.mem a := by
  apply ordinary_statements fuel ss ir post env final room
  · intro s member
    exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked s member)
  · exact run

/-- The actual reached account-info helper return preserves every descriptor
byte, regardless of the account's contents or aliasing. -/
theorem reached_write_info {x : LowerObservation.Input} {f fc saved ir env dst args rest}
    (reach : CertifiedAdmissibility.Reach program entryCert helperCerts
      x f fc 0 saved (.stmts (.call dst "fn_3_" args :: rest)) ir env)
    (room : 568 ≤ x.initStackSp.toNat)
    (fuel : Nat) (value : UInt64) (post : UInt64 → UInt8) (env' : SvmMeta)
    (run : evalIRProgBlocks program solanaSyscallSem
      MachineWriteInfoExecution.writeFunction fuel 0
      (initFuncIRState MachineWriteInfoExecution.writeFunction
        (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
        ir.rodataBase ir.rodataBytes) env = .halted value post env') :
    ∀ a, Buffer (x.initStackSp - 256) 48 a → post a = ir.mem a := by
  have effect := MachineWriteInfoExecution.reached_return reach fuel value post env' run
  rw [effect.2.1]
  intro a inside
  exact write_info x.initStackSp room ir.mem _ a inside

/-- The actual reached pubkey-copy helper return likewise preserves the full
descriptor table, including an overlapping source buffer. -/
theorem reached_copy_key {x : LowerObservation.Input} {f fc saved ir env dst rest}
    (reach : CertifiedAdmissibility.Reach program entryCert helperCerts
      x f fc 0 saved (.stmts (.call dst "fn_4_" #[565,212] :: rest)) ir env)
    (room : 568 ≤ x.initStackSp.toNat)
    (fuel : Nat) (value : UInt64) (post : UInt64 → UInt8) (env' : SvmMeta)
    (run : evalIRProgBlocks program solanaSyscallSem
      MachinePubkeyCopyExecution.copyFunction fuel 0
      (initFuncIRState MachinePubkeyCopyExecution.copyFunction
        (#[565,212].toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
        ir.rodataBase ir.rodataBytes) env = .halted value post env') :
    ∀ a, Buffer (x.initStackSp - 256) 48 a → post a = ir.mem a := by
  have output := MachineKeyCopyWorkspace.reached_value reach
  change evalIRProgBlocks program solanaSyscallSem MachinePubkeyCopyExecution.copyFunction fuel 0
    (initFuncIRState MachinePubkeyCopyExecution.copyFunction
      [ir.vregs 565, ir.vregs 212] ir.mem (ir.stackPtr + 4096)
      ir.rodataBase ir.rodataBytes) env = .halted value post env' at run
  rw [output,
    show signExt16 (-52) = -(52 : UInt64) by decide,
    UInt64.add_neg_eq_sub] at run
  have effect := MachinePubkeyCopyExecution.returns (x.initStackSp - 52) (ir.vregs 212)
    (ir.stackPtr + 4096) ir.rodataBase ir.rodataBytes ir.mem env fuel
    value post env' run
  rw [effect.2.1]
  intro a inside
  exact copy_key x.initStackSp room ir.mem _ a inside

end VaultV1.Proofs.MachineCpiDescriptorHelperFrame
