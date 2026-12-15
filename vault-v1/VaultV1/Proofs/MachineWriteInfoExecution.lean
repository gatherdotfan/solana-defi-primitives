import VaultV1.Proofs.MachineWriteInfoHelper
import VaultV1.Proofs.SourceAccountInfo

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerProofs
namespace VaultV1.Proofs.MachineWriteInfoExecution
open ArtifactMachine

/-- Exact optimized writeAccountInfo helper, isolated for symbolic execution. -/
def writeFunction : Func :=
{ name := "LeanSVM.CPI.writeAccountInfo",
  labelPrefix := "fn_3_", isEntry := false, params := #[0, 1],
  blocks := #[{ id := 0,
                params := #[],
                stmts := #[.load .b8 4 1 80, .load .b1 7 1 1,
                .load .b1 10 1 2, .load .b1 13 1 3,
                .binImm .add64 15 1 8, .store .b8 0 0 15,
                .binImm .add64 17 1 72, .store .b8 0 8 17,
                .store .b8 0 16 4, .binImm .add64 23 1 88,
                .store .b8 0 24 23, .binImm .add64 27 1 40,
                .store .b8 0 32 27, .storeImm .b8 0 40 0,
                .store .b1 0 48 7, .store .b1 0 49 10,
                .store .b1 0 50 13, .constImm 37 0],
                term := .ret 37 }],
  stackAllocBytes := 0,
  nextVReg := 38 }

theorem actual_helper : findHelper? program.helpers.toList "fn_3_" = some writeFunction := by
  rfl

theorem execute_one (info acc sp rodataBase : UInt64) (rodataBytes : ByteArray)
    (mem : UInt64 → UInt8) (env : SvmMeta) (fuel : Nat) :
    evalIRProgBlocks program solanaSyscallSem writeFunction (fuel + 1) 0
      (initFuncIRState writeFunction [info, acc] mem sp rodataBase rodataBytes) env =
    .halted 0 (SourceAccountInfo.infoMemory mem info acc) env := by
  simp +decide [evalIRProgBlocks, writeFunction, findBlock?, evalIRProgStmts_cons_eq,
    evalIRProgStmts_nil, evalIRStmt, evalIRTerm, initFuncIRState,
    bindParallelVals, IRState.setVReg, IRState.setMem,
    SourceAccountInfo.infoMemory, loadBytes, evalBinImm, evalAlu64,
    BinOp.toAluOp, signExt16, signExt32]
  simp only [show Int64.toUInt64 0 = 0 by decide,
    show Int64.toUInt64 1 = 1 by decide,
    show Int64.toUInt64 2 = 2 by decide,
    show Int64.toUInt64 3 = 3 by decide,
    show Int64.toUInt64 8 = 8 by decide,
    show Int64.toUInt64 16 = 16 by decide,
    show Int64.toUInt64 24 = 24 by decide,
    show Int64.toUInt64 32 = 32 by decide,
    show Int64.toUInt64 40 = 40 by decide,
    show Int64.toUInt64 48 = 48 by decide,
    show Int64.toUInt64 49 = 49 by decide,
    show Int64.toUInt64 50 = 50 by decide,
    show Int64.toUInt64 72 = 72 by decide,
    show Int64.toUInt64 80 = 80 by decide,
    show Int64.toUInt64 88 = 88 by decide,
    UInt64.add_zero]

/-- Every successful execution of the actual optimized helper has the exact
source helper memory effect and leaves host metadata unchanged. -/
theorem returns (info acc sp rodataBase : UInt64) (rodataBytes : ByteArray)
    (mem : UInt64 → UInt8) (env : SvmMeta) (fuel : Nat)
    (value : UInt64) (post : UInt64 → UInt8) (env' : SvmMeta)
    (run : evalIRProgBlocks program solanaSyscallSem writeFunction fuel 0
      (initFuncIRState writeFunction [info, acc] mem sp rodataBase rodataBytes) env =
        .halted value post env') :
    value = 0 ∧ post = SourceAccountInfo.infoMemory mem info acc ∧ env' = env := by
  cases fuel with
  | zero => simp [evalIRProgBlocks] at run
  | succ fuel =>
    rw [execute_one] at run
    cases run
    exact ⟨rfl, rfl, rfl⟩

/-- At an operationally reached call, the helper's exact source memory effect
uses the authenticated first account and the live workspace output pointer. -/
theorem reached_return {x : LowerObservation.Input} {f fc saved ir env dst args rest}
    (reach : CertifiedAdmissibility.Reach program entryCert helperCerts
      x f fc 0 saved (.stmts (.call dst "fn_3_" args :: rest)) ir env)
    (fuel : Nat) (value : UInt64) (post : UInt64 → UInt8) (env' : SvmMeta)
    (run : evalIRProgBlocks program solanaSyscallSem writeFunction fuel 0
      (initFuncIRState writeFunction (args.toList.map ir.vregs) ir.mem
        (ir.stackPtr + 4096) ir.rodataBase ir.rodataBytes) env =
        .halted value post env') :
    value = 0 ∧
      post = SourceAccountInfo.infoMemory ir.mem (x.initStackSp - 112)
        (LeanSVM.Verify.accPtr x.ptr [] 0) ∧ env' = env := by
  obtain ⟨argsEq, output⟩ := MachineHelperCallRegister.reached_write_info reach
  have source := MachineFirstAccountSuffix.reached_write_info_source reach
  rw [argsEq] at run
  change evalIRProgBlocks program solanaSyscallSem writeFunction fuel 0
    (initFuncIRState writeFunction [ir.vregs 570, ir.vregs 5] ir.mem
      (ir.stackPtr + 4096) ir.rodataBase ir.rodataBytes) env =
      .halted value post env' at run
  rw [output, source,
    show LeanSVM.Compiler.Proofs.signExt16 (-112) = -(112 : UInt64) by decide,
    UInt64.add_neg_eq_sub] at run
  exact returns (x.initStackSp - 112) (LeanSVM.Verify.accPtr x.ptr [] 0)
    (ir.stackPtr + 4096) ir.rodataBase ir.rodataBytes ir.mem env fuel
    value post env' run

/-- The source and optimized helper's common memory effect modifies only the
51-byte account-info output record. -/
theorem memory_outside (mem : UInt64 → UInt8) (info acc a : UInt64)
    (outside : ∀ k : Nat, k < 51 → a ≠ info + UInt64.ofNat k) :
    SourceAccountInfo.infoMemory mem info acc a = mem a := by
  have span (off : Nat) (sz : LeanSVM.SBPF.MemSize)
      (fits : off + memSizeNat sz ≤ 51) :
      ∀ k < memSizeNat sz, a ≠ info + UInt64.ofNat off + UInt64.ofNat k := by
    intro k hk
    have h := outside (off + k) (by omega)
    simpa only [UInt64.add_assoc, UInt64.ofNat_add] using h
  unfold SourceAccountInfo.infoMemory
  rw [storeBytes_eq_outside _ (info + 50) .b1 _ a (span 50 .b1 (by decide))]
  rw [storeBytes_eq_outside _ (info + 49) .b1 _ a (span 49 .b1 (by decide))]
  rw [storeBytes_eq_outside _ (info + 48) .b1 _ a (span 48 .b1 (by decide))]
  rw [storeBytes_eq_outside _ (info + 40) .b8 _ a (span 40 .b8 (by decide))]
  rw [storeBytes_eq_outside _ (info + 32) .b8 _ a (span 32 .b8 (by decide))]
  rw [storeBytes_eq_outside _ (info + 24) .b8 _ a (span 24 .b8 (by decide))]
  rw [storeBytes_eq_outside _ (info + 16) .b8 _ a (span 16 .b8 (by decide))]
  rw [storeBytes_eq_outside _ (info + 8) .b8 _ a (span 8 .b8 (by decide))]
  apply storeBytes_eq_outside
  intro k hk
  simpa using span 0 .b8 (by decide) k hk

theorem stack_byte_nat (sp : UInt64) (room : 568 ≤ sp.toNat)
    (d k : Nat) (dBound : d ≤ 568) (kBound : k < d) :
    (sp - UInt64.ofNat d + UInt64.ofNat k).toNat = sp.toNat - d + k := by
  have dNat : (UInt64.ofNat d).toNat = d := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have kNat : (UInt64.ofNat k).toNat = k := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [UInt64.toNat_add, UInt64.toNat_sub_of_le sp (UInt64.ofNat d)
    (UInt64.le_iff_toNat_le.mpr (by rw [dNat]; omega)), dNat, kNat,
    Nat.mod_eq_of_lt]
  have limit := sp.toNat_lt
  omega

/-- The exact optimized helper leaves both signer-group header words intact. -/
theorem group_header_preserved (sp : UInt64) (room : 568 ≤ sp.toNat)
    (mem : UInt64 → UInt8) (acc : UInt64) (off : Nat)
    (header : off = 8 ∨ off = 16) :
    loadBytes (SourceAccountInfo.infoMemory mem (sp - 112) acc)
      (sp - UInt64.ofNat off) .b8 =
    loadBytes mem (sp - UInt64.ofNat off) .b8 := by
  apply loadBytes_eq_of_mem_agree
  intro j jBound
  change j < 8 at jBound
  apply memory_outside
  intro k kBound same
  have offBound : off ≤ 16 := by omega
  have jSmall : j < off := by rcases header with h | h <;> omega
  have lhs := stack_byte_nat sp room off j (by omega) jSmall
  have rhs := stack_byte_nat sp room 112 k (by decide) (by omega)
  change (sp - 112 + UInt64.ofNat k).toNat = sp.toNat - 112 + k at rhs
  rw [same] at lhs
  omega

theorem reached_group_header_preserved {x : LowerObservation.Input}
    {f fc saved ir env dst args rest}
    (reach : CertifiedAdmissibility.Reach program entryCert helperCerts
      x f fc 0 saved (.stmts (.call dst "fn_3_" args :: rest)) ir env)
    (room : 568 ≤ x.initStackSp.toNat)
    (fuel : Nat) (value : UInt64) (post : UInt64 → UInt8) (env' : SvmMeta)
    (run : evalIRProgBlocks program solanaSyscallSem writeFunction fuel 0
      (initFuncIRState writeFunction (args.toList.map ir.vregs) ir.mem
        (ir.stackPtr + 4096) ir.rodataBase ir.rodataBytes) env =
        .halted value post env') :
    loadBytes post (x.initStackSp - 16) .b8 =
      loadBytes ir.mem (x.initStackSp - 16) .b8 ∧
    loadBytes post (x.initStackSp - 8) .b8 =
      loadBytes ir.mem (x.initStackSp - 8) .b8 := by
  have result := reached_return reach fuel value post env' run
  rw [result.2.1]
  exact ⟨group_header_preserved x.initStackSp room ir.mem _ 16 (Or.inr rfl),
    group_header_preserved x.initStackSp room ir.mem _ 8 (Or.inl rfl)⟩

end VaultV1.Proofs.MachineWriteInfoExecution
