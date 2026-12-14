import VaultV1.Proofs.SourceHelpers

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs

namespace VaultV1.Proofs.SourceMemory
open SourceHelpers

def copyMemory (mem : UInt64 → UInt8) (dst src : Ptr) : UInt64 → UInt8 :=
  let m0 := storeBytes mem dst .b8 (loadBytes mem src .b8)
  let m1 := storeBytes m0 (dst + 8) .b8 (loadBytes m0 (src + 8) .b8)
  let m2 := storeBytes m1 (dst + 16) .b8 (loadBytes m1 (src + 16) .b8)
  storeBytes m2 (dst + 24) .b8 (loadBytes m2 (src + 24) .b8)

/-- Actual extracted sequential copy, including aliasing: each load sees the
preceding store exactly as in the Lean source. -/
theorem pubkeyCopy_returns (dst src : Ptr) (mc : MonoMach) (out : MonoVar)
    (body : MonoCode) (caller : MonoEnv) (kont : MonoKont) :
    MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
      (.running (helperBody ``pubkeyCopy)
        (((MonoEnv.empty.bind 0 (.scalar dst)).bind 1 (.scalar src)).bind 2 .erased)
        (.call out body caller :: kont) mc)
      (.running body (caller.bind out (okVal .erased)) kont
        { mc with mem := copyMemory mc.mem dst src }) := by
  repeat' first
    | refine .step (.letVal rfl) ?_
    | refine .step (.casesTake rfl) ?_
  refine .step (.retFrame rfl) ?_
  simp only [word_mask, copyMemory, okVal]
  exact .refl _

theorem writeU64_state (s : SvmState) (addr value : UInt64) :
    s.writeU64 addr value = { s with mem := storeBytes s.mem addr .b8 value } := by
  change { s with mem := (s.writeU64 addr value).mem } = _
  exact congrArg (fun mem => { s with mem }) (svmState_writeU64_eq_storeBytes s addr value)

/-- Source memory agrees exactly with the corresponding Mono helper result. -/
theorem pubkeyCopy_source (dst src : Ptr) (s : SvmState) :
    pubkeyCopy dst src s = .ok () { s with mem := copyMemory s.mem dst src } := by
  simp [pubkeyCopy, rawLoadU64, rawStoreU64, Bind.bind, SolanaM.bind,
    writeU64_state, svmState_readU64_eq_loadBytes, copyMemory]

end VaultV1.Proofs.SourceMemory
