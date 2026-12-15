import VaultV1.Proofs.MachineCpiDescriptorReach
import VaultV1.Proofs.MachineCpiPremises

open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.ProgramCallRefinement
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.CertifiedAdmissibility
namespace VaultV1.Proofs.MachineAllocateLengthReach
open ArtifactMachine MachineFrameGeometry MachineCpiInputs
set_option maxRecDepth 4096

/-- The actual AccountInfo points to disjoint scratch length, serialized length
and account data spans. No post-state length is a geometry premise. -/
theorem allocation_geometry {sp buffer vault system : Ptr}
    (g : Geometry sp buffer vault system) (info : CpiAccountInfo)
    (ip : info.infoPtr = buffer + 56)
    (lam : info.lamportsPtr = vault + ABI.accLamportsOffset)
    (dat : info.dataPtr = AccountView.dataPtr vault) : Create.AllocateGeometry info := by
  have iNat : (info.infoPtr + 16).toNat = buffer.toNat + 72 := by
    rw [ip]
    simp only [UInt64.add_assoc, UInt64.reduceAdd]
    exact u64_add_toNat_noWrap (by change buffer.toNat + 72 < 2 ^ 64; have := g.bufferBound; omega)
  have lNat : (info.lamportsPtr + 8).toNat = vault.toNat + 80 := by
    rw [lam]
    simpa only [ABI.accLamportsOffset, UInt64.add_assoc, UInt64.reduceAdd, UInt64.reduceOfNat]
      using g.vaultOffset 80 (by decide)
  have dNat : info.dataPtr.toNat = vault.toNat + 88 := by
    rw [dat]
    exact g.vaultOffset 88 (by decide)
  have below := g.bufferBelow
  have above := g.vaultAbove
  have bound := g.vaultBound
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [iNat]; have := g.bufferBound; omega
  · rw [lNat]; omega
  · rw [dNat]; omega
  · exact Or.inr (by rw [iNat,lNat]; change buffer.toNat + 72 + 8 ≤ vault.toNat + 80; omega)
  · exact Or.inr (by rw [iNat,dNat]; change buffer.toNat + 72 + 8 ≤ vault.toNat + 88; omega)
  · exact Or.inr (by rw [lNat,dNat]; change vault.toNat + 80 + 8 ≤ vault.toNat + 88; omega)

/-- A returned native runtime call has code zero; native errors are traps in
this IR semantics. This does not assume that a call returns. -/
theorem native_return_zero (mem : (UInt64 → UInt8)) (host : SvmMeta) (args : LowerSyscallFraming.Args)
    (native : MachineNativeMeta.Native host) (rv : UInt64) (post : (UInt64 → UInt8)) (final : SvmMeta)
    (run : solanaSyscallSem.call "sol_invoke_signed_c" args mem host = some (rv,post,final)) : rv = 0 := by
  rw [CompilerCpiRuntime.call_exact mem host args native.handler native.baseline native.linked] at run
  dsimp only at run
  repeat' first | (split at run) | (cases run)
  rfl

/-- Exact serialized length after the real successful Allocate image and native
writeback. The empty-account and writable checks follow from the execution. -/
theorem image_length (sp buffer vault system seeds : Ptr) (s : SvmState)
    (g : Geometry sp buffer vault system) (pin : Create.SystemKey s system)
    (native : s.cpiHandler = defaultCpiHandler) (post : (UInt64 → UInt8)) (final : SvmMeta)
    (run : solanaSyscallSem.call "sol_invoke_signed_c" (MachineCpiSite.args buffer)
      (Create.allocationState s system vault seeds buffer).mem
      (Create.allocationState s system vault seeds buffer).toMeta = some (0,post,final)) :
    loadBytes post (vault + ABI.accDataLenOffset) .b8 = 144 := by
  let u := Create.allocationState s system vault seeds buffer
  change (match sysInvokeSignedC buffer (buffer + 56) 1 (buffer + 152) 1
    (SvmState.ofMemMeta u.mem u.toMeta) with
    | .ok code t => some (code,t.mem,t.toMeta)
    | .err _ _ => none) = some (0,post,final) at run
  rw [SvmState.ofMemMeta_toMeta] at run
  cases result : sysInvokeSignedC buffer (buffer + 56) 1 (buffer + 152) 1 u with
  | err code t => simp only [result] at run; cases run
  | ok code t =>
    simp only [result, Option.some.injEq, Prod.mk.injEq] at run
    obtain ⟨rfl,memory,_⟩ := run
    obtain ⟨len,_,op,size,info,infos,ip,lam,dat⟩ :=
      Create.allocation_wire s system vault seeds buffer g.bufferBound
    have geom := allocation_geometry g info ip lam dat
    have exactMem := MachineCpiPremises.allocation_memory u t buffer info native
      (Create.allocation_is_system s system vault seeds buffer g.bufferBound
        g.systemBound g.systemSeparate pin) len op size infos geom result
    have length := (Create.allocation_proposal_lengths u.mem info geom).2
    rw [← exactMem, memory, lam] at length
    have word := (memReadU64_eq_readU64 (SvmState.ofMemMeta post final)
      (vault + ABI.accLamportsOffset + 8)).trans (svmState_readU64_eq_loadBytes _ _)
    change memReadU64 post (vault + ABI.accLamportsOffset + 8) =
      loadBytes post (vault + ABI.accLamportsOffset + 8) .b8 at word
    rw [word] at length
    simpa only [ABI.accLamportsOffset, ABI.accDataLenOffset, UInt64.add_assoc,
      UInt64.reduceAdd] using length

/-- The actual reached Allocate syscall produces the exact 144-byte serialized
Vault length. Its native source image is derived, not supplied by the caller. -/
theorem allocate_length {x : LowerObservation.Input} {specs ixLen f fc depth saved ir env args rest}
    (layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr specs ixLen)
    (headroom : MachineWideHeadroom.Headroom x.ptr specs)
    (room : 568 ≤ x.initStackSp.toNat) (stackLow : x.initStackSp.toNat ≤ ACC_MEM_LO.toNat)
    (reach : Reach program entryCert helperCerts x f fc depth saved
      (.stmts (.syscall (some 576) "sol_invoke_signed_c" args :: rest)) ir env)
    (native : MachineNativeMeta.Native env)
    (rv : UInt64) (post : (UInt64 → UInt8)) (final : SvmMeta)
    (run : solanaSyscallSem.call "sol_invoke_signed_c" (evalCallArgs ir args) ir.mem env =
      some (rv,post,final)) :
    loadBytes post (accPtr x.ptr [] 0 + ABI.accDataLenOffset) .b8 = 144 := by
  have zero := native_return_zero ir.mem env (evalCallArgs ir args) native rv post final run
  subst rv
  rcases MachineCpiPrefixReach.cpi_origin reach with ⟨start,host,_,_,origin,executed⟩ |
      ⟨_,_,impossible,_⟩
  · have g := MachineCpiNativeInputsReach.geometry layout headroom room stackLow (Or.inl rfl) origin
    have pin := MachineCpiSystemGuard.at_block (Or.inl rfl) origin
    have image := MachineCpiMarshallingReach.allocate_from_reached_block origin 0 ir env executed
    let source := Create.allocationState (SvmState.ofMemMeta start.mem host) (start.vregs 176)
      (accPtr x.ptr [] 0) (start.vregs 534) (x.initStackSp - 168)
    have metadata : source.toMeta = host := by rfl
    have hostEq : env = source.toMeta := image.2.trans metadata.symm
    have nativeStart : (SvmState.ofMemMeta start.mem host).cpiHandler = defaultCpiHandler := by
      change host.cpiHandler = defaultCpiHandler
      rw [← image.2]
      exact native.handler
    have arguments := MachinePdaCpiArgs.reached_cpi_source_args reach
    have address : x.initStackSp - 448 + 280 = x.initStackSp - 168 := by
      simp only [UInt64.sub_eq_add_neg, UInt64.add_assoc]
      rfl
    rw [address] at arguments
    rw [arguments, image.1, hostEq] at run
    exact image_length _ _ _ _ _ _ g pin nativeStart post final run
  · cases impossible

end VaultV1.Proofs.MachineAllocateLengthReach
