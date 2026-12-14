import VaultV1.Proofs.SourceMemory

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs

namespace VaultV1.Proofs.SourceAccountInfo
open SourceHelpers SourceMemory

/-- The source snapshots all account fields before writing the ABI record, so
this memory effect remains exact even when the record aliases the account. -/
def infoMemory (mem : UInt64 → UInt8) (info acc : Ptr) : UInt64 → UInt8 :=
  let len := loadBytes mem (acc + 80) .b8
  let sig := mem (acc + 1)
  let wrt := mem (acc + 2)
  let exe := mem (acc + 3)
  let m := storeBytes mem info .b8 (acc + 8)
  let m := storeBytes m (info + 8) .b8 (acc + 72)
  let m := storeBytes m (info + 16) .b8 len
  let m := storeBytes m (info + 24) .b8 (acc + 88)
  let m := storeBytes m (info + 32) .b8 (acc + 40)
  let m := storeBytes m (info + 40) .b8 0
  let m := storeBytes m (info + 48) .b1 sig.toUInt64
  let m := storeBytes m (info + 49) .b1 wrt.toUInt64
  storeBytes m (info + 50) .b1 exe.toUInt64

/-- Actual extracted helper, not a handwritten substitute AST: every load,
store and return is checked against the reified extraction. -/
theorem writeAccountInfo_returns (info acc : Ptr) (mc : MonoMach) (out : MonoVar)
    (body : MonoCode) (caller : MonoEnv) (kont : MonoKont) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running (helperBody ``CPI.writeAccountInfo)
        (((MonoEnv.empty.bind 0 (.scalar info)).bind 1 (.scalar acc)).bind 2 .erased)
        (.call out body caller :: kont) mc)
      (.running body (caller.bind out (okVal .erased)) kont
        { mc with mem := infoMemory mc.mem info acc }) := by
  repeat' first
    | refine .step (.letVal rfl) ?_
    | refine .step (.casesTake rfl) ?_
  refine .step (.retFrame rfl) ?_
  simp only [word_mask, infoMemory, okVal, loadBytes]
  exact .refl _

private theorem writeU8_state (s : SvmState) (addr : UInt64) (value : UInt8) :
    s.writeU8 addr value = { s with mem := storeBytes s.mem addr .b1 value.toUInt64 } := by
  change { s with mem := (s.writeU8 addr value).mem } = _
  exact congrArg (fun mem => { s with mem }) (svmState_writeU8_eq_storeBytes s addr value)

/-- The actual Lean handler has exactly the memory and metadata result proved
for its extracted helper. -/
theorem writeAccountInfo_source (info acc : Ptr) (s : SvmState) :
    CPI.writeAccountInfo info acc s = .ok () { s with mem := infoMemory s.mem info acc } := by
  simp [CPI.writeAccountInfo, AccountView.dataLen, AccountView.keyPtr, AccountView.ownerPtr,
    AccountView.dataPtr, rawLoadU64, rawLoadU8, storeU64, rawStoreU64, storeU8, rawStoreU8,
    Bind.bind, SolanaM.bind, writeU64_state, writeU8_state, svmState_readU64_eq_loadBytes,
    SvmState.readU8, infoMemory, ABI.accDataLenOffset, ABI.accIsSignerOffset,
    ABI.accIsWritableOffset, ABI.accIsExecutableOffset, ABI.accKeyOffset,
    ABI.accLamportsOffset, ABI.accDataOffset, ABI.accOwnerOffset]

end VaultV1.Proofs.SourceAccountInfo
