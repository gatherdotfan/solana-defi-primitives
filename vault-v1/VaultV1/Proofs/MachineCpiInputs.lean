import VaultV1.Proofs.MachineCpiVisibility
import VaultV1.Proofs.CompilerNativeCpi
import VaultV1.Proofs.CreateAssignBase
open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.LowerSyscallFraming
open VaultV1.Proofs.CompilerCpiDecoding VaultV1.Proofs.CompilerCpiPrivileges
namespace VaultV1.Proofs.MachineCpiInputs
open Create MachineFrameGeometry MachineCpiVisibility

/-- Source marshalling pointers at the actual entry workspace; these are input
serialization bounds, not decoded-call, authorization, or outcome assumptions. -/
structure Geometry (sp buffer vault system : Ptr) : Prop where
  room : 568 ≤ sp.toNat
  stackLow : sp.toNat ≤ ACC_MEM_LO.toNat
  bufferAddress : buffer = sp - 448 + 280
  vaultAbove : ACC_MEM_LO.toNat ≤ vault.toNat
  vaultBound : vault.toNat + 232 < 2 ^ 64
  systemAbove : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr system).toNat
  systemBound : (AccountView.keyPtr system).toNat + 32 ≤ 2 ^ 64

theorem Geometry.bufferBound {sp buffer vault system : Ptr} (g : Geometry sp buffer vault system) :
    buffer.toNat + 168 < 2 ^ 64 := by
  have h := workspace_buffer sp g.room 280 168 (by decide)
  simp only [UInt64.reduceOfNat] at h
  rw [← g.bufferAddress] at h
  have limit := sp.toNat_lt
  omega

theorem Geometry.bufferBelow {sp buffer vault system : Ptr} (g : Geometry sp buffer vault system) :
    buffer.toNat + 168 ≤ ACC_MEM_LO.toNat := by
  have h := workspace_buffer sp g.room 280 168 (by decide)
  simp only [UInt64.reduceOfNat] at h
  rw [← g.bufferAddress] at h
  exact Nat.le_trans h.1 g.stackLow

theorem Geometry.systemSeparate {sp buffer vault system : Ptr} (g : Geometry sp buffer vault system) :
    spansDisjoint buffer 168 (AccountView.keyPtr system) 32 := by
  exact Or.inl (Nat.le_trans g.bufferBelow g.systemAbove)

theorem Geometry.scratch {sp buffer vault system : Ptr} (g : Geometry sp buffer vault system)
    (offset n : Nat) (fits : offset + n ≤ 168) :
    ∀ off : Nat, off < n → ¬ privateRegion sp (buffer + UInt64.ofNat offset + UInt64.ofNat off) := by
  have h := workspace_offsets sp g.room (280 + offset) n (by omega)
  rw [g.bufferAddress]
  simpa only [UInt64.add_assoc, UInt64.ofNat_add, UInt64.reduceOfNat] using h

theorem Geometry.vaultOffset {sp buffer vault system : Ptr} (g : Geometry sp buffer vault system)
    (off : Nat) (fits : off ≤ 232) :
    (vault + UInt64.ofNat off).toNat = vault.toNat + off :=
  u64_add_ofNat_toNat_noWrap (by have bound := g.vaultBound; omega)

theorem Geometry.account {sp buffer vault system : Ptr} (g : Geometry sp buffer vault system)
    (offset n : Nat) (fits : offset + n ≤ 232) :
    ∀ off : Nat, off < n → ¬ privateRegion sp (vault + UInt64.ofNat offset + UInt64.ofNat off) := by
  apply account_offsets sp _ n g.room g.stackLow
  · rw [g.vaultOffset offset (by omega)]; have above := g.vaultAbove; omega
  · rw [g.vaultOffset offset (by omega)]; have bound := g.vaultBound; omega

theorem Geometry.accountSeparate {sp buffer vault system : Ptr} (g : Geometry sp buffer vault system)
    (offset n : Nat) (fits : offset + n ≤ 232) :
    BufferSeparated (vault + UInt64.ofNat offset) n (privateRegion sp) := by
  intro x inside
  apply account_visible sp x g.room g.stackLow
  have low := inside.1
  rw [g.vaultOffset offset (by omega)] at low
  exact Nat.le_trans g.vaultAbove (by omega)

/-- The actual instruction writer fixes its program-key pointer. -/
theorem program_pointer (s : SvmState) (buffer system : Ptr) (len : UInt64)
    (bound : buffer.toNat + 168 < 2 ^ 64) :
    (invocation (instructionState s buffer system len) buffer).progKeyPtr = AccountView.keyPtr system := by
  exact (writeInstruction_ok_spec buffer (AccountView.keyPtr system) (buffer + 40) 1
    (buffer + 112) len s (instructionState s buffer system len) (by omega) rfl).2.2.2.2.1

/-- The real Allocate builder satisfies the native relational input boundary.
No decoded instruction, successful call, or proposed memory is assumed. -/
theorem allocation_inputs (sp buffer vault system seeds : Ptr) (s : SvmState)
    (g : Geometry sp buffer vault system) (pin : SystemKey s system) :
    CompilerNativeCpi.Inputs (privateRegion sp) (privateRegion sp)
      (allocationState s system vault seeds buffer)
      (invocation (allocationState s system vault seeds buffer) buffer) := by
  let u := allocationState s system vault seeds buffer
  obtain ⟨len, ptr, opcode, space, info, infos, ip, lam, dat⟩ :=
    allocation_wire s system vault seeds buffer g.bufferBound
  let data := ((signerState s buffer seeds).writeU32 (buffer + 112 + 0) 8).writeU64 (buffer + 112 + 4) stateSize
  obtain ⟨_, _, _, other, otherInfos, _, _, _, own⟩ :=
    marshaled_accounts data system vault buffer 12 g.bufferBound
  have equal : other = info := List.singleton_inj.mp (otherInfos.symm.trans infos)
  subst other
  have program : (invocation u buffer).progKeyPtr = AccountView.keyPtr system :=
    program_pointer _ buffer system 12 g.bufferBound
  refine .allocate info [] infos (allocation_is_system s system vault seeds buffer
    g.bufferBound g.systemBound g.systemSeparate pin) (by rw [len]; exact UInt64.le_refl _) opcode ?_ ?_ ?_ ?_ ?_
  · rw [program]
    exact key_of_offsets _ _ (account_offsets sp _ 32 g.room g.stackLow g.systemAbove g.systemBound)
  · rw [own]
    exact key_of_offsets _ _ (g.account 40 32 (by decide))
  · rw [ptr]
    exact word_of_offsets _ _ (g.scratch 112 8 (by decide))
  · rw [ptr]
    simpa only [UInt64.add_assoc, UInt64.reduceAdd, UInt64.reduceOfNat] using word_of_offsets _ _ (g.scratch 116 8 (by decide))
  · rw [space]
    constructor
    · rw [ip]
      have off : (buffer + 56 + 16).toNat = buffer.toNat + 72 := by
        simp only [UInt64.add_assoc, UInt64.reduceAdd]
        exact u64_add_toNat_noWrap (by change buffer.toNat + 72 < 2 ^ 64; have := g.bufferBound; omega)
      rw [off]; have := g.bufferBound; omega
    · rw [lam]
      change (vault + 72 + 8).toNat + 8 ≤ 2 ^ 64
      simp only [UInt64.add_assoc, UInt64.reduceAdd]
      rw [show (vault + 80).toNat = vault.toNat + 80 from g.vaultOffset 80 (by decide)]; have := g.vaultBound; omega
    · rw [dat]
      change (vault + 88).toNat + 144 ≤ 2 ^ 64
      rw [show (vault + 88).toNat = vault.toNat + 88 from g.vaultOffset 88 (by decide)]; have := g.vaultBound; omega
    · rw [ip]
      have geom := (workspace_buffer sp g.room 352 8 (by decide)).2
      simpa only [g.bufferAddress, UInt64.add_assoc, UInt64.reduceAdd, UInt64.reduceOfNat] using geom
    · rw [lam]
      simpa only [ABI.accLamportsOffset, UInt64.add_assoc, UInt64.reduceAdd, UInt64.reduceOfNat] using g.accountSeparate 80 8 (by decide)
    · rw [dat]
      exact g.accountSeparate 88 144 (by decide)

/-- Assign uses the actual copied owner payload and serialized original account
length. Its footprint follows the input length bound; native success is not a
premise, so rejection and same-owner no-op branches remain covered. -/
theorem assignment_inputs (sp buffer vault system programId seeds : Ptr) (s : SvmState)
    (g : Geometry sp buffer vault system) (pin : SystemKey s system)
    (size : (s.readU64 (vault + ABI.accDataLenOffset)).toNat ≤ 144) :
    CompilerNativeCpi.Inputs (privateRegion sp) (privateRegion sp)
      (assignmentState s system vault programId seeds buffer)
      (invocation (assignmentState s system vault programId seeds buffer) buffer) := by
  let u := assignmentState s system vault programId seeds buffer
  let data := copied ((signerState s buffer seeds).writeU32 (buffer + 112 + 0) 1)
    (buffer + 112 + 4) programId
  obtain ⟨len, ptr, opcode, info, infos, own⟩ :=
    assignment_wire s system vault programId seeds buffer g.bufferBound
  obtain ⟨_, _, _, other, otherInfos, _, _, dat, _⟩ :=
    marshaled_accounts data system vault buffer 36 g.bufferBound
  have equal : other = info := List.singleton_inj.mp (otherInfos.symm.trans infos)
  subst other
  have lengthInfo := marshaled_info_length data system vault buffer 36 g.bufferBound info infos
  have lengthSame : info.dataLen = s.readU64 (vault + ABI.accDataLenOffset) := by
    apply lengthInfo.2.trans
    apply account_word_frame
    · change ACC_MEM_LO.toNat ≤ (vault + 80).toNat
      rw [show (vault + 80).toNat = vault.toNat + 80 from g.vaultOffset 80 (by decide)]; have := g.vaultAbove; omega
    · change (vault + 80).toNat + 8 ≤ 2 ^ 64
      rw [show (vault + 80).toNat = vault.toNat + 80 from g.vaultOffset 80 (by decide)]; have := g.vaultBound; omega
    · intro x above
      exact assignment_preinfo_frame s vault programId seeds buffer x g.bufferBound (by
        change ¬ (buffer.toNat ≤ x.toNat ∧ x.toNat < buffer.toNat + 168)
        have below := g.bufferBelow
        omega)
  have program : (invocation u buffer).progKeyPtr = AccountView.keyPtr system :=
    program_pointer _ buffer system 36 g.bufferBound
  refine .assign info [] infos (assignment_is_system s system vault programId seeds buffer
    g.bufferBound g.systemBound g.systemSeparate pin) (by rw [len]; exact UInt64.le_refl _) opcode ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [program]
    exact key_of_offsets _ _ (account_offsets sp _ 32 g.room g.stackLow g.systemAbove g.systemBound)
  · rw [own]
    exact key_of_offsets _ _ (g.account 40 32 (by decide))
  · rw [ptr]
    exact word_of_offsets _ _ (g.scratch 112 8 (by decide))
  · rw [ptr]
    simpa only [UInt64.add_assoc, UInt64.reduceAdd, UInt64.reduceOfNat] using key_of_offsets _ _ (g.scratch 116 32 (by decide))
  · rw [dat, lengthSame]
    exact bytes_of_offsets _ _ _ (g.account 88 _ (by omega))
  · rw [ptr]
    simpa only [UInt64.add_assoc, UInt64.reduceAdd, UInt64.reduceOfNat] using g.scratch 116 32 (by decide)
  · rw [own]
    change (vault + 40).toNat + 32 ≤ 2 ^ 64
    rw [show (vault + 40).toNat = vault.toNat + 40 from g.vaultOffset 40 (by decide)]; have := g.vaultBound; omega
  · rw [own]
    exact g.accountSeparate 40 32 (by decide)

end VaultV1.Proofs.MachineCpiInputs
