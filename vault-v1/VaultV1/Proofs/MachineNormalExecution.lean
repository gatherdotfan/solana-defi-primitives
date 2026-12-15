import VaultV1.Proofs.ArtifactFrontier
import VaultV1.Proofs.MachineDefaultCpiFrontier

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ProgramCallRefinement
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.LowerScratchObs
open LeanSVM.Compiler.ProgramMachine LeanSVM.Compiler.ProgramEndToEnd LeanSVM.Compiler.CertifiedEmission
set_option maxHeartbeats 2000000
namespace VaultV1.Proofs.MachineNormalExecution
open ArtifactMachine

private noncomputable def lowerEvidence : LowerEvidence :=
  ⟨ArtifactFrontier.source, ArtifactFrontier.rodata, ArtifactFrontier.certificate, true⟩

/-- The remaining static checks are explicitly exposed; the operational
frontier and machine runtime admissibility are established by reached proofs. -/
theorem normal (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (programId : Pubkey)
    (bounds : AgaveTxBounds c metas signers ix) (bounded : ChainDataBounded c)
    (lowerCheck : LowerABIEndToEnd.validateLowerProgramABI
      ArtifactFrontier.source ArtifactFrontier.rodata ArtifactFrontier.target
      ArtifactFrontier.certificate .allocationCursor = true)
    (optimizerCert : OptimizeProofs.OptProgramCert)
    (optimizerCheck : OptimizeProofs.validateOptProgram ArtifactFrontier.target
      program optimizerCert = true)
    (machineCheck : LeanSVM.Compiler.ProgramEndToEnd.validateMachineProgram
      program entryCert helperCerts = true)
    (source : Output)
    (halt : MonoHalts ArtifactFrontier.source ArtifactFrontier.rodata
      (SourceLinkedCpiInput.observed c metas signers ix programId defaultCpiHandler []) source) :
    ∃ machine, MachineHalts (certifiedInsns program entryCert helperCerts) program.rodata
      (SourceLinkedCpiInput.observed c metas signers ix programId defaultCpiHandler []) machine ∧
      machine.retCode = source.retCode ∧ observeHost machine.finalHost = observeHost source.finalHost ∧
      (∀ a, ACC_MEM_LO.toNat ≤ a.toNat → machine.finalMem a = source.finalMem a) := by
  let x := SourceLinkedCpiInput.observed c metas signers ix programId defaultCpiHandler []
  have admissible := MachineDefaultCpiFrontier.authentic c metas signers ix programId bounds bounded
  have machineAdmissible : MachineAdmissible program entryCert helperCerts
      {x with privateRegion := (fun input : Input => input.privateRegion) x} :=
    machineAdmissible_of_runtime admissible
  obtain ⟨machine,run,effects⟩ := CertifiedEndToEnd.validated_stackAlloc_refines_machine
    (t := lowerEvidence) (raw := ArtifactFrontier.target) (oc := optimizerCert)
    ⟨lowerCheck, ArtifactFrontier.reachable_frontier x⟩ optimizerCheck machineCheck
    machineAdmissible halt
  refine ⟨machine,run,effects.1.symm,effects.2.1.symm,?_⟩
  intro a above
  exact (effects.2.2 a (by
    intro covered
    rcases covered with impossible | privateByte
    · exact impossible
    · exact admissible.account_visible a above privateByte)).symm
/-- A successful public handler call has a matching certified machine execution,
subject only to the three literal static checks. -/
theorem successful (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (programId : Pubkey)
    (bounds : AgaveTxBounds c metas signers ix) (bounded : ChainDataBounded c)
    (lowerCheck : LowerABIEndToEnd.validateLowerProgramABI
      ArtifactFrontier.source ArtifactFrontier.rodata ArtifactFrontier.target
      ArtifactFrontier.certificate .allocationCursor = true)
    (optimizerCert : OptimizeProofs.OptProgramCert)
    (optimizerCheck : OptimizeProofs.validateOptProgram ArtifactFrontier.target
      program optimizerCert = true)
    (machineCheck : LeanSVM.Compiler.ProgramEndToEnd.validateMachineProgram
      program entryCert helperCerts = true)
    (post : SvmState)
    (run : entrypoint ACC_MEM_LO (SourceLinkedCpiInput.adjusted c metas signers ix programId
      defaultCpiHandler []) = .ok () post) :
    ∃ machine, MachineHalts (certifiedInsns program entryCert helperCerts) program.rodata
      (SourceLinkedCpiInput.observed c metas signers ix programId defaultCpiHandler []) machine ∧
      machine.retCode = 0 ∧ observeHost machine.finalHost = observeHost post.toMeta ∧
      (∀ a, ACC_MEM_LO.toNat ≤ a.toNat → machine.finalMem a = post.mem a) := by
  obtain ⟨source,halt,representation⟩ := SourceLinkedCpiInput.bounded_successful c metas signers ix
    programId defaultCpiHandler [] bounds post run
  obtain ⟨machine,executed,code,host,memory⟩ :=
    normal c metas signers ix programId bounds bounded lowerCheck optimizerCert
      optimizerCheck machineCheck source halt
  have admissible := MachineDefaultCpiFrontier.authentic c metas signers ix programId bounds bounded
  refine ⟨machine,executed,code.trans representation.1,
    host.trans (congrArg observeHost representation.2.1),?_⟩
  intro a above
  exact (memory a above).trans (representation.2.2 a (admissible.account_visible a above))

end VaultV1.Proofs.MachineNormalExecution
