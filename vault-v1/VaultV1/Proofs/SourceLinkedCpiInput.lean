import VaultV1.Proofs.SourceEntrypointComplete
import VaultV1.Proofs.MachineRuntimeFrame
import VaultV1.Proofs.MachineEntryAccess
import VaultV1.Proofs.MachineWriteInfoHelper
import VaultV1.Proofs.Create
import LeanSVM.Verify.LinkedCpiAuto
open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.LowerSource LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.ProgramBlockRefinement LeanSVM.Compiler.ProgramEndToEnd
open LeanSVM.Compiler.CertifiedAdmissibility
open LeanSVM.Verify.LinkedCpiAuto
open VaultV1 VaultV1.Proofs
namespace VaultV1.Proofs.SourceLinkedCpiInput

def adjusted (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (programId : Pubkey) (handler : VerifyCpiHandler)
    (linked : List (List UInt8)) : SvmState :=
  { serializeTxWithLinkedCpi c metas signers ix programId handler linked with
      stackSp := LeanSVM.Compiler.LowerStackAlloc.framePointer }

def observed (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (programId : Pubkey) (handler : VerifyCpiHandler)
    (linked : List (List UInt8)) : Input :=
  Input.ofSvmState ACC_MEM_LO (adjusted c metas signers ix programId handler linked)
    LeanSVM.Compiler.LowerStackAlloc.framePointer 0
    (MachineFrameGeometry.privateRegion LeanSVM.Compiler.LowerStackAlloc.framePointer)

/-- Source-to-extracted execution also covers bounded calls with an installed
linked CPI handler, including every public instruction path and native abort. -/
theorem bounded_outcomes (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (programId : Pubkey) (handler : VerifyCpiHandler)
    (linked : List (List UInt8)) (bounds : AgaveTxBounds c metas signers ix) :
    let s := adjusted c metas signers ix programId handler linked
    let x := observed c metas signers ix programId handler linked
    (∃ y, MonoHalts ArtifactFrontier.source ArtifactFrontier.rodata x y ∧
      EntrypointSemantics.OutputRep x y
        (SolanaM.runEntry (entrypoint ACC_MEM_LO) s).1
        (SolanaM.runEntry (entrypoint ACC_MEM_LO) s).2) ∨
    ∃ error t, entrypoint ACC_MEM_LO s = .err error t ∧
      MonoStepStar ArtifactFrontier.source ArtifactFrontier.rodata
        (MonoState.init ArtifactFrontier.source x) .trapped := by
  have room : 448 < (adjusted c metas signers ix programId handler linked).stackSp.toNat := by
    change 448 < LeanSVM.Compiler.LowerStackAlloc.framePointer.toNat
    have g := MachineRuntimeFrame.authentic_stack_geometry
    omega
  have below : (adjusted c metas signers ix programId handler linked).stackSp.toNat < ACC_MEM_LO.toNat := by
    change LeanSVM.Compiler.LowerStackAlloc.framePointer.toNat < ACC_MEM_LO.toNat
    decide
  have aligned : (adjusted c metas signers ix programId handler linked).stackSp.toNat % 8 = 0 := by
    exact MachineRuntimeFrame.authentic_stack_geometry.2.2.2.2.2
  have layout := Create.serialized_stack_update (sp := LeanSVM.Compiler.LowerStackAlloc.framePointer)
    (serializeTxWithLinkedCpi_valid_input_of_bounds c metas signers ix programId
      handler linked bounds)
  exact SourceEntrypointComplete.all_observations
    (observed c metas signers ix programId handler linked)
    (adjusted c metas signers ix programId handler linked)
    (txAccSpecs c metas signers) (UInt64.ofNat ix.size)
    (EntrypointSemantics.InputRep.ofSvmState ACC_MEM_LO
      (adjusted c metas signers ix programId handler linked) 0
      (MachineFrameGeometry.privateRegion LeanSVM.Compiler.LowerStackAlloc.framePointer))
    layout room below aligned

/-- Successful bounded calls with linked CPI support have a normal extracted
source halt and exactly represented output. -/
theorem bounded_successful (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (programId : Pubkey) (handler : VerifyCpiHandler)
    (linked : List (List UInt8)) (bounds : AgaveTxBounds c metas signers ix)
    (t : SvmState)
    (run : entrypoint ACC_MEM_LO (adjusted c metas signers ix programId handler linked) = .ok () t) :
    ∃ y, MonoHalts ArtifactFrontier.source ArtifactFrontier.rodata
      (observed c metas signers ix programId handler linked) y ∧
      EntrypointSemantics.OutputRep
        (observed c metas signers ix programId handler linked) y 0 t := by
  rcases bounded_outcomes c metas signers ix programId handler linked bounds with normal | ⟨error,u,failed,_⟩
  · simpa only [SolanaM.runEntry, run] using normal
  · rw [run] at failed
    cases failed

/-- Linked-CPI inputs also satisfy every nonrecursive runtime-admissibility
field at the authentic stack. Reached memory and host conditions remain. -/
theorem runtime_base (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (programId : Pubkey) (handler : VerifyCpiHandler)
    (linked : List (List UInt8)) :
    let x := observed c metas signers ix programId handler linked
    x.initStackSp.toNat % 8 = 0 ∧
    STACK_MEM_LO.toNat + fcTotal ArtifactMachine.entryCert ≤ x.initStackSp.toNat ∧
    x.initStackSp.toNat ≤ STACK_MEM_HI.toNat ∧
    4096 ≤ x.initStackSp.toNat ∧
    ACC_MEM_LO.toNat ≤ x.ptr.toNat ∧
    (∀ a, ACC_MEM_LO.toNat ≤ a.toNat → ¬ x.privateRegion a) ∧
    RodataMirror x.initMem x.rodataBase ArtifactMachine.program.rodata := by
  dsimp only
  obtain ⟨room, _, low, high, below, aligned⟩ :=
    MachineRuntimeFrame.authentic_stack_geometry
  refine ⟨aligned, ?_, ?_, room, ?_, ?_, MachineRuntimeFrame.reached_rodata_mirror _⟩
  · change STACK_MEM_LO.toNat + fcTotal ArtifactMachine.entryCert ≤
      LeanSVM.Compiler.LowerStackAlloc.framePointer.toNat
    rw [ArtifactMachine.entry_geometry.2.1]
    exact low
  · change LeanSVM.Compiler.LowerStackAlloc.framePointer.toNat ≤ STACK_MEM_HI.toNat
    exact Nat.le_trans (Nat.le_add_right _ 4096) high
  · change ACC_MEM_LO.toNat ≤ ACC_MEM_LO.toNat
    exact Nat.le_refl _
  · exact MachineRuntimeFrame.reached_account_visible _ rfl
      (by change 568 ≤ LeanSVM.Compiler.LowerStackAlloc.framePointer.toNat; omega) below

/-- Every reached optimized location under a linked-CPI serialized input has
the exact current frame and disjoint saved spill regions. -/
theorem reached_frame (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (programId : Pubkey) (handler : VerifyCpiHandler)
    (linked : List (List UInt8))
    {f : Func} {fc : FuncCert} {depth : Nat}
    {saved : List (UInt64 × Nat × Nat)} {loc : Location}
    {ir : LowerProofs.IRState} {env : SvmMeta}
    (reach : Reach ArtifactMachine.program ArtifactMachine.entryCert
      ArtifactMachine.helperCerts (observed c metas signers ix programId handler linked)
      f fc depth saved loc ir env) :
    ir.stackPtr = (observed c metas signers ix programId handler linked).initStackSp +
      4096 * UInt64.ofNat depth ∧
    depth < maxCallDepth ∧
    (observed c metas signers ix programId handler linked).initStackSp.toNat +
      4096 * depth < 2 ^ 64 ∧
    STACK_MEM_LO.toNat + fcTotal fc ≤ ir.stackPtr.toNat ∧
    ir.stackPtr.toNat ≤ STACK_MEM_HI.toNat ∧
    (∀ a, inFrameSpill ir.stackPtr (fcBase fc) (fcTotal fc) a →
      (observed c metas signers ix programId handler linked).privateRegion a) ∧
    (∀ fr ∈ saved, ∀ a,
      inFrameSpill ir.stackPtr (fcBase fc) (fcTotal fc) a →
      ¬ inFrameSpill fr.1 fr.2.1 fr.2.2 a) := by
  have g := MachineRuntimeFrame.authentic_stack_geometry
  exact MachineRuntimeFrame.reached_runtime_frame reach rfl g.1 g.2.1 g.2.2.1 g.2.2.2.1

/-- Every reached ordinary entry load/store under bounded linked-CPI input
avoids compiler spill bytes. This covers all 95 entry ordinary sites. -/
theorem entry_access (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (programId : Pubkey) (handler : VerifyCpiHandler)
    (linked : List (List UInt8))
    (bounds : AgaveTxBounds c metas signers ix) (bounded : ChainDataBounded c)
    {f : Func} {fc : FuncCert} {saved : List (UInt64 × Nat × Nat)}
    {ir : LowerProofs.IRState} {env : SvmMeta} {st : Stmt} {rest : List Stmt}
    (reach : Reach ArtifactMachine.program ArtifactMachine.entryCert
      ArtifactMachine.helperCerts (observed c metas signers ix programId handler linked)
      f fc 0 saved (.stmts (st :: rest)) ir env) :
    stmtMemDisjointFromSpills
      (observed c metas signers ix programId handler linked).privateRegion ir st := by
  let x := observed c metas signers ix programId handler linked
  have original := serializeTxWithLinkedCpi_valid_input_of_bounds c metas signers ix programId
    handler linked bounds
  have adjustedLayout := Create.serialized_stack_update
    (sp := LeanSVM.Compiler.LowerStackAlloc.framePointer) original
  have layout : ValidSerializedInput ({mem := x.initMem} : SvmState) x.ptr
      (txAccSpecs c metas signers) (UInt64.ofNat ix.size) := by
    exact validSerializedInput_of_mem_eq
      (s0 := adjusted c metas signers ix programId handler linked)
      (s1 := ({mem := x.initMem} : SvmState))
      (by rfl) adjustedLayout
  have count : metas.length ≤ MAX_TX_ACCOUNTS := by
    simpa only [show MAX_TX_ACCOUNTS = 255 by rfl] using bounds.1
  have headroom := MachineWideHeadroom.authentic c metas signers bounded count
  have room : 568 ≤ x.initStackSp.toNat := by
    change 568 ≤ LeanSVM.Compiler.LowerStackAlloc.framePointer.toNat
    have g := MachineRuntimeFrame.authentic_stack_geometry
    omega
  have below : x.initStackSp.toNat ≤ ACC_MEM_LO.toNat := by
    change LeanSVM.Compiler.LowerStackAlloc.framePointer.toNat ≤ ACC_MEM_LO.toNat
    exact MachineRuntimeFrame.authentic_stack_geometry.2.2.2.2.1
  have safe := MachineEntryAccess.reached_access layout headroom room below reach
  simpa [x, observed, Input.ofSvmState] using safe

/-- Both reached writeAccountInfo helper calls retain authentic account and
workspace pointers, covering their 13 ordinary memory sites. -/
theorem write_info_access (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (programId : Pubkey) (handler : VerifyCpiHandler)
    (linked : List (List UInt8))
    {f : Func} {fc : FuncCert} {saved : List (UInt64 × Nat × Nat)}
    {ir : LowerProofs.IRState} {env : SvmMeta} {st : Stmt} {rest : List Stmt}
    (reach : Reach ArtifactMachine.program ArtifactMachine.entryCert
      ArtifactMachine.helperCerts (observed c metas signers ix programId handler linked)
      f fc 1 saved (.stmts (st :: rest)) ir env)
    (name : f.name = MachineWriteInfoHelper.writeName) :
    stmtMemDisjointFromSpills
      (observed c metas signers ix programId handler linked).privateRegion ir st := by
  let x := observed c metas signers ix programId handler linked
  have room : 568 ≤ x.initStackSp.toNat := by
    change 568 ≤ LeanSVM.Compiler.LowerStackAlloc.framePointer.toNat
    have g := MachineRuntimeFrame.authentic_stack_geometry
    omega
  have below : x.initStackSp.toNat ≤ ACC_MEM_LO.toNat := by
    change LeanSVM.Compiler.LowerStackAlloc.framePointer.toNat ≤ ACC_MEM_LO.toNat
    exact MachineRuntimeFrame.authentic_stack_geometry.2.2.2.2.1
  have above : ACC_MEM_LO.toNat ≤ x.ptr.toNat := by
    change ACC_MEM_LO.toNat ≤ ACC_MEM_LO.toNat
    exact Nat.le_refl _
  have bound : x.ptr.toNat + 96 ≤ 2 ^ 64 := by
    change ACC_MEM_LO.toNat + 96 ≤ 2 ^ 64
    decide
  have safe := MachineWriteInfoHelper.reached_access reach name rfl room below above bound
  simpa [x, observed, Input.ofSvmState] using safe

end VaultV1.Proofs.SourceLinkedCpiInput
