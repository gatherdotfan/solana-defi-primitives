import VaultV1.Proofs.MachineWriteInfoExecution
import VaultV1.Proofs.MachineKeyCopyWorkspace

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.CertifiedAdmissibility
namespace VaultV1.Proofs.MachinePubkeyCopyExecution
open ArtifactMachine

/-- Exact optimized 32-byte pubkey copy helper. -/
def copyFunction : Func :=
{ name := "LeanSVM.pubkeyCopy", labelPrefix := "fn_4_",
  isEntry := false, params := #[0,1],
  blocks := #[{ id := 0,
                params := #[],
                stmts := #[.load .b8 2 1 0, .store .b8 0 0 2,
                  .load .b8 5 1 8, .store .b8 0 8 5,
                  .load .b8 9 1 16, .store .b8 0 16 9,
                  .load .b8 13 1 24, .store .b8 0 24 13,
                  .constImm 15 0],
                term := .ret 15 }],
  stackAllocBytes := 0, nextVReg := 16 }

theorem actual_helper : findHelper? program.helpers.toList "fn_4_" = some copyFunction := by
  rfl

/-- The loads are interleaved with stores, matching the actual helper even if
the source and destination overlap. -/
def copyMemory (mem : UInt64 → UInt8) (dst src : UInt64) : UInt64 → UInt8 :=
  let m1 := storeBytes mem dst .b8 (loadBytes mem src .b8)
  let m2 := storeBytes m1 (dst + 8) .b8 (loadBytes m1 (src + 8) .b8)
  let m3 := storeBytes m2 (dst + 16) .b8 (loadBytes m2 (src + 16) .b8)
  storeBytes m3 (dst + 24) .b8 (loadBytes m3 (src + 24) .b8)

theorem execute_one (dst src sp rodataBase : UInt64) (rodataBytes : ByteArray)
    (mem : UInt64 → UInt8) (env : SvmMeta) (fuel : Nat) :
    evalIRProgBlocks program solanaSyscallSem copyFunction (fuel + 1) 0
      (initFuncIRState copyFunction [dst, src] mem sp rodataBase rodataBytes) env =
    .halted 0 (copyMemory mem dst src) env := by
  simp +decide [evalIRProgBlocks, copyFunction, findBlock?, evalIRProgStmts_cons_eq,
    evalIRProgStmts_nil, evalIRStmt, evalIRTerm, initFuncIRState,
    bindParallelVals, IRState.setVReg, IRState.setMem, copyMemory,
    signExt16]
  simp only [show Int64.toUInt64 0 = 0 by decide,
    show Int64.toUInt64 8 = 8 by decide,
    show Int64.toUInt64 16 = 16 by decide,
    show Int64.toUInt64 24 = 24 by decide, UInt64.add_zero]

theorem returns (dst src sp rodataBase : UInt64) (rodataBytes : ByteArray)
    (mem : UInt64 → UInt8) (env : SvmMeta) (fuel : Nat)
    (value : UInt64) (post : UInt64 → UInt8) (env' : SvmMeta)
    (run : evalIRProgBlocks program solanaSyscallSem copyFunction fuel 0
      (initFuncIRState copyFunction [dst, src] mem sp rodataBase rodataBytes) env =
        .halted value post env') :
    value = 0 ∧ post = copyMemory mem dst src ∧ env' = env := by
  cases fuel with
  | zero => simp [evalIRProgBlocks] at run
  | succ fuel =>
    rw [execute_one] at run
    cases run
    exact ⟨rfl, rfl, rfl⟩

theorem memory_outside (mem : UInt64 → UInt8) (dst src a : UInt64)
    (outside : ∀ k : Nat, k < 32 → a ≠ dst + UInt64.ofNat k) :
    copyMemory mem dst src a = mem a := by
  have span (off : Nat) (fits : off + 8 ≤ 32) :
      ∀ k < memSizeNat .b8, a ≠ dst + UInt64.ofNat off + UInt64.ofNat k := by
    intro k hk
    have h := outside (off + k) (by change k < 8 at hk; omega)
    simpa only [UInt64.add_assoc, UInt64.ofNat_add] using h
  unfold copyMemory
  rw [storeBytes_eq_outside _ (dst + 24) .b8 _ a (span 24 (by decide))]
  rw [storeBytes_eq_outside _ (dst + 16) .b8 _ a (span 16 (by decide))]
  rw [storeBytes_eq_outside _ (dst + 8) .b8 _ a (span 8 (by decide))]
  apply storeBytes_eq_outside
  intro k hk
  simpa using span 0 (by decide) k hk

theorem group_header_preserved (sp : UInt64) (room : 568 ≤ sp.toNat)
    (mem : UInt64 → UInt8) (src : UInt64) (off : Nat)
    (header : off = 8 ∨ off = 16) :
    loadBytes (copyMemory mem (sp - 52) src)
      (sp - UInt64.ofNat off) .b8 =
    loadBytes mem (sp - UInt64.ofNat off) .b8 := by
  apply loadBytes_eq_of_mem_agree
  intro j jBound
  change j < 8 at jBound
  apply memory_outside
  intro k kBound same
  have jSmall : j < off := by rcases header with h | h <;> omega
  have lhs := MachineWriteInfoExecution.stack_byte_nat sp room off j (by omega) jSmall
  have rhs := MachineWriteInfoExecution.stack_byte_nat sp room 52 k (by decide) (by omega)
  change (sp - 52 + UInt64.ofNat k).toNat = sp.toNat - 52 + k at rhs
  rw [same] at lhs
  omega

theorem reached_workspace_header_preserved {x : LowerObservation.Input}
    {f fc saved ir env dst rest}
    (reach : Reach program entryCert helperCerts x f fc 0 saved
      (.stmts (.call dst "fn_4_" #[565,212] :: rest)) ir env)
    (room : 568 ≤ x.initStackSp.toNat)
    (fuel : Nat) (value : UInt64) (post : UInt64 → UInt8) (env' : SvmMeta)
    (run : evalIRProgBlocks program solanaSyscallSem copyFunction fuel 0
      (initFuncIRState copyFunction
        (#[565,212].toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
        ir.rodataBase ir.rodataBytes) env = .halted value post env') :
    loadBytes post (x.initStackSp - 16) .b8 =
      loadBytes ir.mem (x.initStackSp - 16) .b8 ∧
    loadBytes post (x.initStackSp - 8) .b8 =
      loadBytes ir.mem (x.initStackSp - 8) .b8 := by
  have output := MachineKeyCopyWorkspace.reached_value reach
  change evalIRProgBlocks program solanaSyscallSem copyFunction fuel 0
    (initFuncIRState copyFunction [ir.vregs 565, ir.vregs 212] ir.mem
      (ir.stackPtr + 4096) ir.rodataBase ir.rodataBytes) env =
      .halted value post env' at run
  rw [output,
    show LeanSVM.Compiler.Proofs.signExt16 (-52) = -(52 : UInt64) by decide,
    UInt64.add_neg_eq_sub] at run
  have effect := returns (x.initStackSp - 52) (ir.vregs 212)
    (ir.stackPtr + 4096) ir.rodataBase ir.rodataBytes ir.mem env fuel
    value post env' run
  rw [effect.2.1]
  exact ⟨group_header_preserved x.initStackSp room ir.mem _ 16 (Or.inr rfl),
    group_header_preserved x.initStackSp room ir.mem _ 8 (Or.inl rfl)⟩

end VaultV1.Proofs.MachinePubkeyCopyExecution
