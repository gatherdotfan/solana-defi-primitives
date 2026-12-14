import VaultV1.Proofs.MachineCpiHost
import VaultV1.Proofs.CreatePrefixSuccess
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ProgramCallRefinement
open LeanSVM.Compiler.LowerSyscallFraming
namespace VaultV1.Proofs.MachineCpiSource
open Create MachineCpiHost MachineFrameGeometry

/-- The modeled transaction's native-host provenance survives the initial stack
allocation and the actual creation prefix (whose checked theorem supplies SameRuntime). -/
theorem prefix_host (original ready : SvmState) (stack : Ptr)
    (host : NativeHost original) (same : SameRuntime {original with stackSp := stack} ready) :
    NativeHost ready := by
  rw [sameRuntime_state same]
  exact ⟨host.native, host.baseline, host.linked, host.returns⟩

/-- Both local footprint and authentic host metadata are derived for Allocate
from original initializer input conditions. No site-ready predicate is assumed. -/
theorem allocation_ready (sp buf vault recipient system pid : Ptr) (s : SvmState)
    (digest : List UInt8) (bump : UInt8) (length : digest.length = 32)
    (g : InitializerGeometry buf vault recipient system pid)
    (room : 568 ≤ sp.toNat) (stackLow : sp.toNat ≤ ACC_MEM_LO.toNat)
    (address : buf = sp - 448 + 184) (pin : SystemKey s system) (host : NativeHost s) :
    let u := allocationState (signingState buf s recipient digest bump) system vault (buf + 8) (buf + 96)
    MachineCpiSite.Footprint sp u (buf + 96) ∧ NativeHost u := by
  refine ⟨MachineCpiSite.allocation sp buf vault recipient system pid s digest bump length g room stackLow address
    (MachineCpiPremises.signing_system buf vault recipient system pid s digest bump length g pin), ?_⟩
  exact MachineCpiHost.allocation _ system vault (buf + 8) (buf + 96)
    (signing buf s recipient digest bump host)

/-- After actual native Allocate, every formerly explicit Assign-site System,
length and host premise is derived from that execution and original inputs. -/
theorem assignment_ready (sp buf vault recipient system pid : Ptr) (s allocated : SvmState)
    (digest : List UInt8) (bump : UInt8) (length : digest.length = 32)
    (g : InitializerGeometry buf vault recipient system pid)
    (room : 568 ≤ sp.toNat) (stackLow : sp.toNat ≤ ACC_MEM_LO.toNat)
    (address : buf = sp - 448 + 184) (host : NativeHost s)
    (run : allocateVault system vault (buf + 8) (buf + 96)
      (signingState buf s recipient digest bump) = .ok () allocated) :
    let u := assignmentState allocated system vault pid (buf + 8) (buf + 96)
    MachineCpiSite.Footprint sp u (buf + 96) ∧ NativeHost u := by
  have signedHost := signing buf s recipient digest bump host
  have pin := MachineCpiPremises.allocated_system buf vault recipient system pid _ allocated g signedHost.native run
  have size := MachineCpiPremises.allocated_length buf vault recipient system pid _ allocated g signedHost.native run
  refine ⟨MachineCpiSite.assignment sp buf vault recipient system pid s allocated digest bump length g room
    stackLow address signedHost.native run pin (by rw [size]; decide), ?_⟩
  exact MachineCpiHost.assignment allocated system vault pid (buf + 8) (buf + 96)
    (after_allocate _ allocated system vault (buf + 8) (buf + 96) signedHost run)

/-- Source-site readiness supplies the complete actual SDK spill contract;
reached IR state/register correspondence remains an independent artifact proof. -/
theorem spill_frame (sp buffer : Ptr) (s : SvmState) (other : UInt64 → UInt8)
    (ready : MachineCpiSite.Footprint sp s buffer ∧ NativeHost s)
    (agree : MemAgreeOutside (privateRegion sp) s.mem other)
    (rc : UInt64) (post : UInt64 → UInt8) (host' : SvmMeta) :
    SpillFrame (privateRegion sp) (privateRegion sp)
      (fun m => solanaSyscallSem.call "sol_invoke_signed_c" (MachineCpiSite.args buffer) m s.toMeta)
      s.mem other rc post host' :=
  MachineCpiSite.spill_frame sp buffer s other ready.1 ready.2.native ready.2.baseline ready.2.linked
    ready.2.returns agree rc post host'

/-- Failed native calls agree under the same complete source-site contract. -/
theorem failure_agreement (sp buffer : Ptr) (s : SvmState) (other : UInt64 → UInt8)
    (ready : MachineCpiSite.Footprint sp s buffer ∧ NativeHost s)
    (agree : MemAgreeOutside (privateRegion sp) s.mem other) :
    solanaSyscallSem.call "sol_invoke_signed_c" (MachineCpiSite.args buffer) s.mem s.toMeta = none ↔
      solanaSyscallSem.call "sol_invoke_signed_c" (MachineCpiSite.args buffer) other s.toMeta = none :=
  MachineCpiSite.failure_agreement sp buffer s other ready.1 ready.2.native ready.2.baseline ready.2.linked
    ready.2.returns agree

end VaultV1.Proofs.MachineCpiSource
