import VaultV1.Create
import LeanSVM.Verify.InputCpiSpecs

open LeanSVM LeanSVM.CPI LeanSVM.Token2022 LeanSVM.Verify

namespace VaultV1.Proofs.Create

private theorem unit_eq (u : Unit) : u = () := Subsingleton.elim _ _

/-- Complete System public-key pinning, independent of user-supplied program bytes. -/
def SystemKey (s : SvmState) (system : AccountView) : Prop :=
  s.readU64 (AccountView.keyPtr system + 0) = 0 ∧
  s.readU64 (AccountView.keyPtr system + 8) = 0 ∧
  s.readU64 (AccountView.keyPtr system + 16) = 0 ∧
  s.readU64 (AccountView.keyPtr system + 24) = 0

theorem system_ok_iff (system : AccountView) (s t : SvmState) :
    checkSystemProg system s = .ok () t ↔ SystemKey s system ∧ t = s := by
  constructor
  · intro run
    obtain ⟨rfl, a, b, c, d⟩ := checkSystemProg_sound system s t run
    exact ⟨⟨a, b, c, d⟩, rfl⟩
  · rintro ⟨⟨a, b, c, d⟩, rfl⟩
    simp only [UInt64.add_zero] at a
    simp [checkSystemProg, loadU64, rawLoadU64, Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, a, b, c, d]

/-- Exact sequential copy semantics, valid even before disjointness is supplied.
The ordinary-key interpretation additionally uses runtime account geometry. -/
@[irreducible] def copied (s : SvmState) (dst src : Ptr) : SvmState :=
  let s := s.writeU64 dst (s.readU64 src)
  let s := s.writeU64 (dst + 8) (s.readU64 (src + 8))
  let s := s.writeU64 (dst + 16) (s.readU64 (src + 16))
  s.writeU64 (dst + 24) (s.readU64 (src + 24))

theorem copy_run (s : SvmState) (dst src : Ptr) :
    pubkeyCopy dst src s = .ok () (copied s dst src) := by
  unfold copied
  rfl

def signerState (s : SvmState) (buffer seeds : Ptr) : SvmState :=
  (s.writeU64 (buffer + 152 + 0) seeds).writeU64 (buffer + 152 + 8) 3

def metaState (s : SvmState) (buffer vault : Ptr) : SvmState :=
  ((s.writeU64 (buffer + 40 + 0) (AccountView.keyPtr vault)).writeU8
    (buffer + 40 + 8) 1).writeU8 (buffer + 40 + 9) 1

def infoState (s : SvmState) (buffer vault : Ptr) : SvmState :=
  let dlen := s.readU64 (vault + ABI.accDataLenOffset)
  let sig := s.readU8 (vault + ABI.accIsSignerOffset)
  let wrt := s.readU8 (vault + ABI.accIsWritableOffset)
  let exe := s.readU8 (vault + ABI.accIsExecutableOffset)
  let p := buffer + 56
  let s := s.writeU64 (p + 0) (AccountView.keyPtr vault)
  let s := s.writeU64 (p + 8) (vault + ABI.accLamportsOffset)
  let s := s.writeU64 (p + 16) dlen
  let s := s.writeU64 (p + 24) (AccountView.dataPtr vault)
  let s := s.writeU64 (p + 32) (AccountView.ownerPtr vault)
  let s := s.writeU64 (p + 40) 0
  let s := s.writeU8 (p + 48) sig
  let s := s.writeU8 (p + 49) wrt
  s.writeU8 (p + 50) exe

def instructionState (s : SvmState) (buffer system : Ptr) (len : UInt64) : SvmState :=
  let s := s.writeU64 (buffer + 0) (AccountView.keyPtr system)
  let s := s.writeU64 (buffer + 8) (buffer + 40)
  let s := s.writeU64 (buffer + 16) 1
  let s := s.writeU64 (buffer + 24) (buffer + 112)
  s.writeU64 (buffer + 32) len

def allocationState (s : SvmState) (system vault seeds buffer : Ptr) : SvmState :=
  let s := signerState s buffer seeds
  let s := (s.writeU32 (buffer + 112 + 0) 8).writeU64 (buffer + 112 + 4) stateSize
  instructionState (infoState (metaState s buffer vault) buffer vault) buffer system 12

def assignmentState (s : SvmState) (system vault programId seeds buffer : Ptr) : SvmState :=
  let s := signerState s buffer seeds
  let s := s.writeU32 (buffer + 112 + 0) 1
  let s := copied s (buffer + 112 + 4) programId
  instructionState (infoState (metaState s buffer vault) buffer vault) buffer system 36

private theorem signer_run (s : SvmState) (buffer seeds : Ptr) :
    writeSignerGroup (buffer + 152) seeds 3 s = .ok () (signerState s buffer seeds) := by
  simp [writeSignerGroup, signerState, SolanaM.require, MAX_PDA_SEEDS,
    Bind.bind, SolanaM.bind, SolanaM.pure, storeU64, rawStoreU64]

private theorem meta_run (s : SvmState) (buffer vault : Ptr) :
    writeMeta (buffer + 40) vault 1 1 s = .ok () (metaState s buffer vault) := rfl

private theorem info_run (s : SvmState) (buffer vault : Ptr) :
    writeAccountInfo (buffer + 56) vault s = .ok () (infoState s buffer vault) := rfl

private theorem instruction_run (s : SvmState) (buffer system : Ptr) (len : UInt64) :
    writeInstruction buffer (AccountView.keyPtr system) (buffer + 40) 1 (buffer + 112) len s =
      .ok () (instructionState s buffer system len) := rfl

/-- The actual allocation adapter checks the pinned System key and makes exactly
one signed call with the fixed Allocate instruction, amount 144, and one account.
The remaining equation is precisely the external modeled syscall boundary. -/
theorem allocate_ok_iff (s t : SvmState) (system vault seeds buffer : Ptr) :
    allocateVault system vault seeds buffer s = .ok () t ↔
    SystemKey s system ∧
    sysInvokeSignedC buffer (buffer + 56) 1 (buffer + 152) 1
      (allocationState s system vault seeds buffer) = .ok 0 t := by
  simp [allocateVault, requireSystemProgram_eq, bind_ok_iff, unit_eq, system_ok_iff, signer_run,
    meta_run, info_run, instruction_run, storeU32_ok_iff, storeU64_ok_iff,
    require_ok_iff, allocationState, and_assoc]

/-- Assignment has the same one-account, System-only, one-signer-group boundary;
the instruction is fixed Assign and the owner is the executing program pointer. -/
theorem assign_ok_iff (s t : SvmState) (system vault programId seeds buffer : Ptr) :
    assignVault system vault programId seeds buffer s = .ok () t ↔
    SystemKey s system ∧
    sysInvokeSignedC buffer (buffer + 56) 1 (buffer + 152) 1
      (assignmentState s system vault programId seeds buffer) = .ok 0 t := by
  simp [assignVault, requireSystemProgram_eq, bind_ok_iff, unit_eq, system_ok_iff, signer_run, copy_run,
    meta_run, info_run, instruction_run, storeU32_ok_iff, require_ok_iff, assignmentState, and_assoc]


private theorem scratch64 (s : SvmState) (buffer off value x : Ptr)
    (bound : buffer.toNat + 168 < 2 ^ 64) (fits : off.toNat + 8 ≤ 168)
    (outside : ¬ inSpan buffer 168 x) :
    (s.writeU64 (buffer + off) value).mem x = s.mem x := by
  have offsetNat : (buffer + off).toNat = buffer.toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  apply mem_writeU64_outside_span _ _ _ _ (by rw [offsetNat]; omega)
  intro inside
  apply outside
  change (buffer + off).toNat ≤ x.toNat ∧ x.toNat < (buffer + off).toNat + 8 at inside
  change buffer.toNat ≤ x.toNat ∧ x.toNat < buffer.toNat + 168
  rw [offsetNat] at inside
  omega

private theorem scratch32 (s : SvmState) (buffer off x : Ptr) (value : UInt32)
    (bound : buffer.toNat + 168 < 2 ^ 64) (fits : off.toNat + 4 ≤ 168)
    (outside : ¬ inSpan buffer 168 x) :
    (s.writeU32 (buffer + off) value).mem x = s.mem x := by
  have offsetNat : (buffer + off).toNat = buffer.toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  apply mem_writeU32_outside _ _ _ _ (by rw [offsetNat]; omega)
  intro inside
  apply outside
  change (buffer + off).toNat ≤ x.toNat ∧ x.toNat < (buffer + off).toNat + 4 at inside
  change buffer.toNat ≤ x.toNat ∧ x.toNat < buffer.toNat + 168
  rw [offsetNat] at inside
  omega

private theorem scratch8 (s : SvmState) (buffer off x : Ptr) (value : UInt8)
    (bound : buffer.toNat + 168 < 2 ^ 64) (fits : off.toNat + 1 ≤ 168)
    (outside : ¬ inSpan buffer 168 x) :
    (s.writeU8 (buffer + off) value).mem x = s.mem x := by
  have offsetNat : (buffer + off).toNat = buffer.toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  apply mem_writeU8_ne
  intro equal
  subst x
  apply outside
  change buffer.toNat ≤ (buffer + off).toNat ∧ (buffer + off).toNat < buffer.toNat + 168
  rw [offsetNat]
  omega

/-- The state immediately before the actual Allocate account-info writer. -/
def allocationPreInfoState (s : SvmState) (vault seeds buffer : Ptr) : SvmState :=
  metaState (((signerState s buffer seeds).writeU32 (buffer + 112 + 0) 8).writeU64
    (buffer + 112 + 4) stateSize) buffer vault

theorem allocation_preinfo_frame (s : SvmState) (vault seeds buffer x : Ptr)
    (bound : buffer.toNat + 168 < 2 ^ 64) (outside : ¬ inSpan buffer 168 x) :
    (allocationPreInfoState s vault seeds buffer).mem x = s.mem x := by
  unfold allocationPreInfoState metaState signerState
  simp only [UInt64.add_assoc, UInt64.reduceAdd]
  repeat first
    | rw [scratch64 _ buffer _ _ x bound (by decide) outside]
    | rw [scratch32 _ buffer _ x _ bound (by decide) outside]
    | rw [scratch8 _ buffer _ x _ bound (by decide) outside]

/-- The Allocate adapter's marshalling writes only its fixed 168-byte scratch. -/
theorem allocation_scratch_frame (s : SvmState) (system vault seeds buffer x : Ptr)
    (bound : buffer.toNat + 168 < 2 ^ 64) (outside : ¬ inSpan buffer 168 x) :
    (allocationState s system vault seeds buffer).mem x = s.mem x := by
  unfold allocationState instructionState infoState metaState signerState
  simp only [UInt64.add_assoc, UInt64.reduceAdd]
  repeat first
    | rw [scratch64 _ buffer _ _ x bound (by decide) outside]
    | rw [scratch32 _ buffer _ x _ bound (by decide) outside]
    | rw [scratch8 _ buffer _ x _ bound (by decide) outside]

/-- Assign has the same exact scratch frame, including the program-ID copy. -/
theorem assignment_scratch_frame (s : SvmState) (system vault programId seeds buffer x : Ptr)
    (bound : buffer.toNat + 168 < 2 ^ 64) (outside : ¬ inSpan buffer 168 x) :
    (assignmentState s system vault programId seeds buffer).mem x = s.mem x := by
  unfold assignmentState instructionState infoState metaState signerState copied
  simp only [UInt64.add_assoc, UInt64.reduceAdd]
  repeat first
    | rw [scratch64 _ buffer _ _ x bound (by decide) outside]
    | rw [scratch32 _ buffer _ x _ bound (by decide) outside]
    | rw [scratch8 _ buffer _ x _ bound (by decide) outside]

private theorem system_key_frame (s u : SvmState) (system buffer : Ptr)
    (keyBound : (AccountView.keyPtr system).toNat + 32 ≤ 2 ^ 64)
    (separate : spansDisjoint buffer 168 (AccountView.keyPtr system) 32)
    (frame : ∀ x, ¬ inSpan buffer 168 x → u.mem x = s.mem x)
    (pin : SystemKey s system) : SystemKey u system := by
  have same : readPubkey u (AccountView.keyPtr system) = readPubkey s (AccountView.keyPtr system) := by
    apply readPubkey_eq_of_memEqRange keyBound
    intro x inside
    exact frame x (not_inSpan_of_spansDisjoint separate inside)
  have w0 := congrArg Pubkey.w0 same
  have w1 := congrArg Pubkey.w1 same
  have w2 := congrArg Pubkey.w2 same
  have w3 := congrArg Pubkey.w3 same
  simp only [readPubkey] at w0 w1 w2 w3
  simp only [SystemKey, UInt64.add_zero] at pin ⊢
  simpa only [w0, w1, w2, w3] using pin

private theorem instruction_program_pointer (s : SvmState) (buffer system : Ptr) (len : UInt64)
    (bound : buffer.toNat + 168 < 2 ^ 64) :
    (instructionState s buffer system len).readU64 buffer = AccountView.keyPtr system := by
  have facts := writeInstruction_ok_spec buffer (AccountView.keyPtr system) (buffer + 40) 1
    (buffer + 112) len s (instructionState s buffer system len) (by omega)
    (instruction_run s buffer system len)
  exact facts.2.2.2.2.1

/-- The actual Allocate scratch image invokes the pinned System program. The
separation premise prevents scratch bytes from aliasing the authenticated key. -/
theorem allocation_is_system (s : SvmState) (system vault seeds buffer : Ptr)
    (bound : buffer.toNat + 168 < 2 ^ 64)
    (keyBound : (AccountView.keyPtr system).toNat + 32 ≤ 2 ^ 64)
    (separate : spansDisjoint buffer 168 (AccountView.keyPtr system) 32)
    (pin : SystemKey s system) :
    let marshaled := allocationState s system vault seeds buffer
    isSystemProgInv marshaled.mem (decodeCpiInvocation marshaled.mem buffer (buffer + 56) 1
      (buffer + 152) 1 marshaled.callerProgramId marshaled.txDataAllocated marshaled.callerSlotPrivileges) := by
  have key := system_key_frame s (allocationState s system vault seeds buffer) system buffer
    keyBound separate (fun x outside => allocation_scratch_frame s system vault seeds buffer x bound outside) pin
  have pointer : (allocationState s system vault seeds buffer).readU64 buffer = AccountView.keyPtr system :=
    instruction_program_pointer _ buffer system 12 bound
  rcases key with ⟨w0, w1, w2, w3⟩
  dsimp only
  unfold isSystemProgInv decodeCpiInvocation
  change (((allocationState s system vault seeds buffer).readU64
      ((allocationState s system vault seeds buffer).readU64 buffer) |||
    (allocationState s system vault seeds buffer).readU64
      ((allocationState s system vault seeds buffer).readU64 buffer + 8) |||
    (allocationState s system vault seeds buffer).readU64
      ((allocationState s system vault seeds buffer).readU64 buffer + 16) |||
    (allocationState s system vault seeds buffer).readU64
      ((allocationState s system vault seeds buffer).readU64 buffer + 24)) == 0) = true
  simp only [UInt64.add_zero] at w0
  simp [pointer, w0, w1, w2, w3]
/-- The actual Assign scratch image invokes the pinned System program. The
separation premise prevents scratch bytes from aliasing the authenticated key. -/
theorem assignment_is_system (s : SvmState) (system vault programId seeds buffer : Ptr)
    (bound : buffer.toNat + 168 < 2 ^ 64)
    (keyBound : (AccountView.keyPtr system).toNat + 32 ≤ 2 ^ 64)
    (separate : spansDisjoint buffer 168 (AccountView.keyPtr system) 32)
    (pin : SystemKey s system) :
    let marshaled := assignmentState s system vault programId seeds buffer
    isSystemProgInv marshaled.mem (decodeCpiInvocation marshaled.mem buffer (buffer + 56) 1
      (buffer + 152) 1 marshaled.callerProgramId marshaled.txDataAllocated marshaled.callerSlotPrivileges) := by
  have key := system_key_frame s (assignmentState s system vault programId seeds buffer) system buffer
    keyBound separate (fun x outside => assignment_scratch_frame s system vault programId seeds buffer x bound outside) pin
  have pointer : (assignmentState s system vault programId seeds buffer).readU64 buffer = AccountView.keyPtr system :=
    instruction_program_pointer _ buffer system 36 bound
  rcases key with ⟨w0, w1, w2, w3⟩
  dsimp only
  unfold isSystemProgInv decodeCpiInvocation
  change (((assignmentState s system vault programId seeds buffer).readU64
      ((assignmentState s system vault programId seeds buffer).readU64 buffer) |||
    (assignmentState s system vault programId seeds buffer).readU64
      ((assignmentState s system vault programId seeds buffer).readU64 buffer + 8) |||
    (assignmentState s system vault programId seeds buffer).readU64
      ((assignmentState s system vault programId seeds buffer).readU64 buffer + 16) |||
    (assignmentState s system vault programId seeds buffer).readU64
      ((assignmentState s system vault programId seeds buffer).readU64 buffer + 24)) == 0) = true
  simp only [UInt64.add_zero] at w0
  simp [pointer, w0, w1, w2, w3]


end VaultV1.Proofs.Create
