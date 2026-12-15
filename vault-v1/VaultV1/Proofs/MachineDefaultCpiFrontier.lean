import VaultV1.Proofs.MachineNativeMeta
import VaultV1.Proofs.MachineCpiReach
import VaultV1.Proofs.MachineLinkedRuntimeFrontier

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.ProgramCallRefinement
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.CertifiedAdmissibility
open LeanSVM.Compiler.LowerObservation
open LeanSVM.Verify.LinkedCpiAuto
namespace VaultV1.Proofs.MachineDefaultCpiFrontier
open ArtifactMachine MachineFrameGeometry

/-- The exact remaining live CPI input relation after the outer invocation
spans and native host provenance are proved. -/
def Inner (x : Input) (ir : IRState) (md : SvmMeta) : Prop :=
  let s := SvmState.ofMemMeta ir.mem md
  let buffer := x.initStackSp - 448 + 280
  CompilerCpiPrivileges.Visible (privateRegion x.initStackSp) s
      (Create.invocation s buffer) ∧
    CompilerCpiWindows.Visible (privateRegion x.initStackSp)
      (Create.invocation s buffer) ∧
    CompilerNativeCpi.Inputs (privateRegion x.initStackSp)
      (privateRegion x.initStackSp) s (Create.invocation s buffer)

/-- For a default top-level SDK transaction, full optimized-program runtime
admissibility now follows solely from the nested live CPI input relation at
the two reached native calls. Rent, PDA, ordinary memory, outer CPI records,
and native host metadata are discharged. -/
theorem of_inner (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (programId : Pubkey)
    (bounds : AgaveTxBounds c metas signers ix) (bounded : ChainDataBounded c)
    (pending : ∀ f fc d saved dst args ss ir md,
      Reach program entryCert helperCerts
        (SourceLinkedCpiInput.observed c metas signers ix programId defaultCpiHandler [])
        f fc d saved (.stmts (.syscall dst "sol_invoke_signed_c" args :: ss)) ir md →
      Inner (SourceLinkedCpiInput.observed c metas signers ix programId defaultCpiHandler [])
        ir md) :
    RuntimeAdmissibility program entryCert helperCerts
      (SourceLinkedCpiInput.observed c metas signers ix programId defaultCpiHandler []) := by
  apply MachineLinkedRuntimeFrontier.of_remaining c metas signers ix programId
    defaultCpiHandler [] bounds bounded
  intro f fc d saved dst sym args ss ir md reach left mem rv mem' md' agree
  change sym = "sol_invoke_signed_c" at left
  subst sym
  let x := SourceLinkedCpiInput.observed c metas signers ix programId defaultCpiHandler []
  have room : 568 ≤ x.initStackSp.toNat := by
    change 568 ≤ LeanSVM.Compiler.LowerStackAlloc.framePointer.toNat
    have g := MachineRuntimeFrame.authentic_stack_geometry
    omega
  have nested := pending f fc d saved dst args ss ir md reach
  dsimp only [Inner] at nested
  obtain ⟨privileges,windows,inputs⟩ := nested
  have frame := MachineCpiReach.reached_cpi_frame_of_live reach room
    privileges windows inputs
    (MachineNativeMeta.default_cpi_host c metas signers ix programId reach)
    mem rv mem' md'
    (by simpa [x, SourceLinkedCpiInput.observed, Input.ofSvmState] using agree)
  simpa [x, SourceLinkedCpiInput.observed, Input.ofSvmState] using frame

end VaultV1.Proofs.MachineDefaultCpiFrontier
