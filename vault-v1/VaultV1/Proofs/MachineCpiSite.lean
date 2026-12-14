import VaultV1.Proofs.MachineCpiSeeds
import VaultV1.Proofs.CompilerCpiSpillFrame
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ProgramCallRefinement
open LeanSVM.Compiler.LowerSyscallFraming
namespace VaultV1.Proofs.MachineCpiSite
open Create MachineFrameGeometry MachineCpiInputs

/-- The actual native-call arguments shared by Allocate and Assign. -/
def args (buffer : Ptr) : Args := (buffer, buffer + 56, 1, buffer + 152, 1)

theorem invocation_eq (s : SvmState) (buffer : Ptr) :
    LowerSyscallFraming.invocation s.mem s.toMeta (args buffer) = Create.invocation s buffer := rfl

/-- Complete local memory obligations at a real source-created CPI call. The
artifact proof still has to identify its reached registers and state with this
site; this record is not an IR reachability assumption. -/
structure Footprint (sp : Ptr) (s : SvmState) (buffer : Ptr) : Prop where
  instruction : CompilerCpiDecoding.InstructionVisible (privateRegion sp) buffer
  infos : CompilerCpiDecoding.InfosVisible (privateRegion sp) (buffer + 56) 1
  privileges : CompilerCpiPrivileges.Visible (privateRegion sp) s (Create.invocation s buffer)
  windows : CompilerCpiWindows.Visible (privateRegion sp) (Create.invocation s buffer)
  inputs : CompilerNativeCpi.Inputs (privateRegion sp) (privateRegion sp) s (Create.invocation s buffer)

private theorem geometry (sp buf vault recipient system pid : Ptr)
    (g : InitializerGeometry buf vault recipient system pid)
    (room : 568 ≤ sp.toNat) (stackLow : sp.toNat ≤ ACC_MEM_LO.toNat)
    (address : buf = sp - 448 + 184) : Geometry sp (buf + 96) vault system := by
  refine ⟨room, stackLow, ?_, g.vaultAbove, g.vaultBound, g.systemAbove, g.systemBound⟩
  rw [address, UInt64.add_assoc]
  rfl

/-- All local native CPI obligations are constructed for the actual Allocate
image, including its nested seed descriptor and referenced-byte footprints. -/
theorem allocation (sp buf vault recipient system pid : Ptr) (s : SvmState)
    (digest : List UInt8) (bump : UInt8) (length : digest.length = 32)
    (g : InitializerGeometry buf vault recipient system pid)
    (room : 568 ≤ sp.toNat) (stackLow : sp.toNat ≤ ACC_MEM_LO.toNat)
    (address : buf = sp - 448 + 184)
    (pin : SystemKey (signingState buf s recipient digest bump) system) :
    Footprint sp (allocationState (signingState buf s recipient digest bump) system vault
      (buf + 8) (buf + 96)) (buf + 96) := by
  let signed := signingState buf s recipient digest bump
  have geom := geometry sp buf vault recipient system pid g room stackLow address
  have decoder := MachineCpiReadFootprint.decoder sp (buf + 96) vault system geom
  have slices := MachineCpiSeeds.allocation sp buf vault recipient system pid s digest bump length
    g room stackLow address
  have groups := MachineCpiReadFootprint.allocation_groups sp (buf + 96) vault system (buf + 8) signed geom slices
  have readers := MachineCpiReadFootprint.marshaled sp (buf + 96) vault system
    (((signerState signed (buf + 96) (buf + 8)).writeU32 (buf + 96 + 112 + 0) 8).writeU64
      (buf + 96 + 112 + 4) stateSize) 12 geom groups
  exact ⟨decoder.1, decoder.2, readers.1, readers.2,
    allocation_inputs sp (buf + 96) vault system (buf + 8) signed geom pin⟩

/-- All local Assign obligations follow from its actual builder and preceding
native Allocate. The input length bound is on the state at this source site;
source-to-IR reachability must transport that real runtime fact to the machine. -/
theorem assignment (sp buf vault recipient system pid : Ptr) (s allocated : SvmState)
    (digest : List UInt8) (bump : UInt8) (length : digest.length = 32)
    (g : InitializerGeometry buf vault recipient system pid)
    (room : 568 ≤ sp.toNat) (stackLow : sp.toNat ≤ ACC_MEM_LO.toNat)
    (address : buf = sp - 448 + 184)
    (native : (signingState buf s recipient digest bump).cpiHandler = defaultCpiHandler)
    (run : allocateVault system vault (buf + 8) (buf + 96)
      (signingState buf s recipient digest bump) = .ok () allocated)
    (pin : SystemKey allocated system)
    (size : (allocated.readU64 (vault + ABI.accDataLenOffset)).toNat ≤ 144) :
    Footprint sp (assignmentState allocated system vault pid (buf + 8) (buf + 96)) (buf + 96) := by
  have geom := geometry sp buf vault recipient system pid g room stackLow address
  have decoder := MachineCpiReadFootprint.decoder sp (buf + 96) vault system geom
  have slices := MachineCpiSeeds.assignment sp buf vault recipient system pid s allocated digest bump length
    g room stackLow address native run
  have groups := MachineCpiReadFootprint.assignment_groups sp (buf + 96) vault system pid (buf + 8) allocated geom slices
  have readers := MachineCpiReadFootprint.marshaled sp (buf + 96) vault system
    (copied ((signerState allocated (buf + 96) (buf + 8)).writeU32 (buf + 96 + 112 + 0) 1)
      (buf + 96 + 112 + 4) pid) 36 geom groups
  exact ⟨decoder.1, decoder.2, readers.1, readers.2,
    assignment_inputs sp (buf + 96) vault system pid (buf + 8) allocated geom pin size⟩

/-- The complete SDK spill contract follows from the proved source-site
footprint and authentic top-level native host metadata. All modeled failures
and successes are covered by the same relational contract. -/
theorem spill_frame (sp buffer : Ptr) (s : SvmState) (other : Memory)
    (footprint : Footprint sp s buffer)
    (native : s.cpiHandler = defaultCpiHandler) (baseline : s.cpiBaselineMem = none)
    (linked : s.linkedCalleeProgs = []) (returns : s.cpiReturnDataHandler = fun _ _ => none)
    (agree : MemAgreeOutside (privateRegion sp) s.mem other)
    (rc : UInt64) (post : Memory) (host' : SvmMeta) :
    SpillFrame (privateRegion sp) (privateRegion sp)
      (fun m => solanaSyscallSem.call "sol_invoke_signed_c" (args buffer) m s.toMeta)
      s.mem other rc post host' := by
  apply CompilerCpiSpillFrame.spill_frame (privateRegion sp) (privateRegion sp)
    s.mem other s.toMeta (args buffer) native baseline linked returns agree
    footprint.instruction footprint.infos
  · simpa only [SvmState.ofMemMeta_toMeta, invocation_eq] using footprint.privileges
  · exact footprint.windows
  · simpa only [SvmState.ofMemMeta_toMeta, invocation_eq] using footprint.inputs

/-- Rejection agreement is explicit in addition to the SDK success implication. -/
theorem failure_agreement (sp buffer : Ptr) (s : SvmState) (other : Memory)
    (footprint : Footprint sp s buffer)
    (native : s.cpiHandler = defaultCpiHandler) (baseline : s.cpiBaselineMem = none)
    (linked : s.linkedCalleeProgs = []) (returns : s.cpiReturnDataHandler = fun _ _ => none)
    (agree : MemAgreeOutside (privateRegion sp) s.mem other) :
    solanaSyscallSem.call "sol_invoke_signed_c" (args buffer) s.mem s.toMeta = none ↔
      solanaSyscallSem.call "sol_invoke_signed_c" (args buffer) other s.toMeta = none := by
  apply CompilerCpiSpillFrame.failure_agreement (privateRegion sp) (privateRegion sp)
    s.mem other s.toMeta (args buffer) native baseline linked returns agree
    footprint.instruction footprint.infos
  · simpa only [SvmState.ofMemMeta_toMeta, invocation_eq] using footprint.privileges
  · exact footprint.windows
  · simpa only [SvmState.ofMemMeta_toMeta, invocation_eq] using footprint.inputs

end VaultV1.Proofs.MachineCpiSite
