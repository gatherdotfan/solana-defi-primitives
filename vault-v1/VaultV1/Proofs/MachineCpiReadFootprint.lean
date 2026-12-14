import VaultV1.Proofs.MachineCpiInputs
import VaultV1.Proofs.CompilerCpiWindows
open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.LowerSyscallFraming
open VaultV1.Proofs.CompilerCpiDecoding VaultV1.Proofs.CompilerCpiPrivileges
namespace VaultV1.Proofs.MachineCpiReadFootprint
open Create MachineFrameGeometry MachineCpiVisibility MachineCpiInputs

/-- The actual outer instruction and singleton AccountInfo are fully visible. -/
theorem decoder (sp buffer vault system : Ptr) (g : Geometry sp buffer vault system) :
    InstructionVisible (privateRegion sp) buffer ∧
      InfosVisible (privateRegion sp) (buffer + 56) 1 := by
  refine ⟨?_, ?_, trivial⟩
  · exact instruction_of_offsets _ _ (by simpa only [UInt64.reduceOfNat, UInt64.add_zero] using g.scratch 0 40 (by decide))
  · exact info_of_offsets _ _ (g.scratch 56 56 (by decide))

/-- Every privilege/filter read other than the nested seed payload is derived
from the real metadata, account-info and instruction writers. -/
theorem marshaled (sp buffer vault system : Ptr) (s : SvmState) (len : UInt64)
    (g : Geometry sp buffer vault system)
    (groups : let u := instructionState (infoState (metaState s buffer vault) buffer vault) buffer system len
      GroupsVisible (privateRegion sp) u (buffer + 152) 1) :
    let u := instructionState (infoState (metaState s buffer vault) buffer vault) buffer system len
    CompilerCpiPrivileges.Visible (privateRegion sp) u (invocation u buffer) ∧
      CompilerCpiWindows.Visible (privateRegion sp) (invocation u buffer) := by
  let u := instructionState (infoState (metaState s buffer vault) buffer vault) buffer system len
  obtain ⟨metas, count, decoded, info, infos, key, lam, dat, own⟩ :=
    marshaled_accounts s system vault buffer len g.bufferBound
  have ip := (marshaled_info_length s system vault buffer len g.bufferBound info infos).1
  have program := program_pointer (infoState (metaState s buffer vault) buffer vault) buffer system len g.bufferBound
  have keyVisible : KeyVisible (privateRegion sp) (AccountView.keyPtr vault) :=
    key_of_offsets _ _ (g.account 8 32 (by decide))
  have only (i : CpiAccountInfo) (member : i ∈ (invocation u buffer).infos) : i = info := by
    rw [infos] at member
    exact List.mem_singleton.mp member
  constructor
  · constructor
    · rw [metas, count]
      refine ⟨word_of_offsets _ _ (g.scratch 40 8 (by decide)), ?_, ?_, trivial⟩
      · simpa only [UInt64.add_assoc, UInt64.reduceAdd, UInt64.reduceOfNat, UInt64.add_zero] using g.scratch 48 1 (by decide) 0 (by decide)
      · simpa only [UInt64.add_assoc, UInt64.reduceAdd, UInt64.reduceOfNat, UInt64.add_zero] using g.scratch 49 1 (by decide) 0 (by decide)
    · intro i member; rw [only i member, key]; exact keyVisible
    · intro i member; rw [only i member, key]
      exact bytes_of_offsets _ _ _ (g.account 8 32 (by decide))
    · intro i member; rw [only i member, lam]
      have address : vault + ABI.accLamportsOffset - 71 = vault + 1 := by
        simp only [ABI.accLamportsOffset, UInt64.sub_eq_add_neg, UInt64.add_assoc]; rfl
      rw [address]
      simpa only [UInt64.reduceOfNat, UInt64.add_zero] using g.account 1 1 (by decide) 0 (by decide)
    · intro i member; rw [only i member, lam]
      have address : vault + ABI.accLamportsOffset - 70 = vault + 2 := by
        simp only [ABI.accLamportsOffset, UInt64.sub_eq_add_neg, UInt64.add_assoc]; rfl
      rw [address]
      simpa only [UInt64.reduceOfNat, UInt64.add_zero] using g.account 2 1 (by decide) 0 (by decide)
    · intro m member; rw [decoded] at member
      obtain rfl := List.mem_singleton.mp member
      exact keyVisible
    · exact groups
  · constructor
    · rw [program]
      exact key_of_offsets _ _ (account_offsets sp _ 32 g.room g.stackLow g.systemAbove g.systemBound)
    · intro i member; rw [only i member, own]
      exact key_of_offsets _ _ (g.account 40 32 (by decide))
    · intro i member; rw [only i member, lam]
      exact word_of_offsets _ _ (g.account 72 8 (by decide))
    · intro i member; rw [only i member, ip]
      simpa only [UInt64.add_assoc, UInt64.reduceAdd, UInt64.reduceOfNat] using word_of_offsets _ _ (g.scratch 72 8 (by decide))
    · intro i member; rw [only i member, lam]
      simpa only [ABI.accLamportsOffset, UInt64.add_assoc, UInt64.reduceAdd, UInt64.reduceOfNat] using word_of_offsets _ _ (g.account 80 8 (by decide))

/-- The real Allocate signer-group stores wrap exactly three nested seeds. -/
theorem allocation_groups (sp buffer vault system seeds : Ptr) (s : SvmState)
    (g : Geometry sp buffer vault system)
    (slices : SlicesVisible (privateRegion sp) (allocationState s system vault seeds buffer) seeds 3) :
    GroupsVisible (privateRegion sp) (allocationState s system vault seeds buffer) (buffer + 152) 1 := by
  obtain ⟨pointer, count⟩ := allocation_signer_group s system vault seeds buffer g.bufferBound
  refine ⟨word_of_offsets _ _ (g.scratch 152 8 (by decide)), ?_, ?_, trivial⟩
  · simpa only [UInt64.add_assoc, UInt64.reduceAdd, UInt64.reduceOfNat] using word_of_offsets _ _ (g.scratch 160 8 (by decide))
  · simp only [UInt64.add_assoc, UInt64.reduceAdd, pointer, count, UInt64.reduceToNat]
    exact slices

/-- The real Assign signer-group stores have the same exact nested shape. -/
theorem assignment_groups (sp buffer vault system programId seeds : Ptr) (s : SvmState)
    (g : Geometry sp buffer vault system)
    (slices : SlicesVisible (privateRegion sp) (assignmentState s system vault programId seeds buffer) seeds 3) :
    GroupsVisible (privateRegion sp) (assignmentState s system vault programId seeds buffer) (buffer + 152) 1 := by
  obtain ⟨pointer, count⟩ := assignment_signer_group s system vault programId seeds buffer g.bufferBound
  refine ⟨word_of_offsets _ _ (g.scratch 152 8 (by decide)), ?_, ?_, trivial⟩
  · simpa only [UInt64.add_assoc, UInt64.reduceAdd, UInt64.reduceOfNat] using word_of_offsets _ _ (g.scratch 160 8 (by decide))
  · simp only [UInt64.add_assoc, UInt64.reduceAdd, pointer, count, UInt64.reduceToNat]
    exact slices

end VaultV1.Proofs.MachineCpiReadFootprint
