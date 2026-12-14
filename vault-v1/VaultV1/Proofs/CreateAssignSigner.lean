import VaultV1.Proofs.CreateAssignAdmission
import VaultV1.Proofs.CreateInvoke

open LeanSVM LeanSVM.CPI LeanSVM.Verify
namespace VaultV1.Proofs.Create

private theorem offsetNat (buf off : Ptr) (bound : buf.toNat + 264 < 2 ^ 64)
    (fits : off.toNat ≤ 264) : (buf + off).toNat = buf.toNat + off.toNat :=
  u64_add_toNat_noWrap (by omega)

private theorem high64 (s : SvmState) (buffer off value x : Ptr)
    (bound : buffer.toNat + 168 < 2 ^ 64) (fits : off.toNat + 8 ≤ 148)
    (high : buffer.toNat + 148 ≤ x.toNat) :
    (s.writeU64 (buffer + off) value).mem x = s.mem x := by
  have offset : (buffer + off).toNat = buffer.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  apply mem_writeU64_outside_span _ _ _ _ (by rw [offset]; omega)
  change ¬ ((buffer + off).toNat ≤ x.toNat ∧ x.toNat < (buffer + off).toNat + 8)
  rw [offset]
  omega

private theorem high32 (s : SvmState) (buffer off x : Ptr) (value : UInt32)
    (bound : buffer.toNat + 168 < 2 ^ 64) (fits : off.toNat + 4 ≤ 148)
    (high : buffer.toNat + 148 ≤ x.toNat) :
    (s.writeU32 (buffer + off) value).mem x = s.mem x := by
  have offset : (buffer + off).toNat = buffer.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  apply mem_writeU32_outside _ _ _ _ (by rw [offset]; omega)
  change ¬ ((buffer + off).toNat ≤ x.toNat ∧ x.toNat < (buffer + off).toNat + 4)
  rw [offset]
  omega

private theorem high8 (s : SvmState) (buffer off x : Ptr) (value : UInt8)
    (bound : buffer.toNat + 168 < 2 ^ 64) (fits : off.toNat + 1 ≤ 148)
    (high : buffer.toNat + 148 ≤ x.toNat) :
    (s.writeU8 (buffer + off) value).mem x = s.mem x := by
  have offset : (buffer + off).toNat = buffer.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  apply mem_writeU8_ne
  intro eq
  subst x
  omega

/-- Actual Assign stores leave the signer-group record intact. -/
theorem assignment_signer_frame (s : SvmState) (system vault programId seeds buffer x : Ptr)
    (bound : buffer.toNat + 168 < 2 ^ 64) (high : buffer.toNat + 148 ≤ x.toNat) :
    (assignmentState s system vault programId seeds buffer).mem x = (signerState s buffer seeds).mem x := by
  unfold assignmentState instructionState infoState metaState copied
  simp only [UInt64.add_assoc, UInt64.reduceAdd]
  repeat first
    | rw [high64 _ buffer _ _ x bound (by decide) high]
    | rw [high32 _ buffer _ x _ bound (by decide) high]
    | rw [high8 _ buffer _ x _ bound (by decide) high]

theorem assignment_signer_group (s : SvmState) (system vault programId seeds buffer : Ptr)
    (bound : buffer.toNat + 168 < 2 ^ 64) :
    let u := assignmentState s system vault programId seeds buffer
    u.readU64 (buffer + 152) = seeds ∧ u.readU64 (buffer + 160) = 3 := by
  have same (off : Ptr) (lo : 148 ≤ off.toNat) (hi : off.toNat + 8 ≤ 168) :
      (assignmentState s system vault programId seeds buffer).readU64 (buffer + off) =
        (signerState s buffer seeds).readU64 (buffer + off) := by
    have natOff : (buffer + off).toNat = buffer.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    apply readU64_eq_of_memEqRange (by rw [natOff]; omega)
    intro x inside
    change (buffer + off).toNat ≤ x.toNat ∧ x.toNat < (buffer + off).toNat + 8 at inside
    rw [natOff] at inside
    exact assignment_signer_frame s system vault programId seeds buffer x bound (by omega)
  dsimp only
  rw [same 152 (by decide) (by decide), same 160 (by decide) (by decide)]
  unfold signerState
  simp only [UInt64.add_assoc, UInt64.reduceAdd]
  refine ⟨?_, SvmState.readU64_writeU64_same ..⟩
  rw [readU64_writeU64_field_disj _ buffer 152 160 3 (by decide)
    (by simp only [UInt64.reduceToNat]; omega) (by simp only [UInt64.reduceToNat]; omega)]
  exact SvmState.readU64_writeU64_same ..

/-- Original seed bytes and source keys survive an actual native Allocate and
the following Assign marshalling. The hypotheses constrain only pointer spans. -/
theorem assignment_after_allocate_frame {s t : SvmState} {buf system vault programId : Ptr}
    (native : s.cpiHandler = defaultCpiHandler) (geometry : InitGeometry buf vault system)
    (run : allocateVault system vault (buf + 8) (buf + 96) s = .ok () t)
    (x : Ptr) (outsideScratch : ¬ inSpan (buf + 96) 168 x)
    (outsideLength : ¬ inSpan (vault + ABI.accLamportsOffset + 8) 8 x)
    (outsideData : ¬ inSpan (AccountView.dataPtr vault) 144 x) :
    (assignmentState t system vault programId (buf + 8) (buf + 96)).mem x = s.mem x := by
  have bound := geometry.scratch
  have n96 := offsetNat buf 96 geometry.scratch (by decide)
  simp only [UInt64.reduceToNat] at n96
  have subBound : (buf + 96).toNat + 168 < 2 ^ 64 := by rw [n96]; omega
  have separate : spansDisjoint (buf + 96) 168 (AccountView.keyPtr system) 32 := by
    change (buf + 96).toNat + 168 ≤ (AccountView.keyPtr system).toNat ∨
      (AccountView.keyPtr system).toNat + 32 ≤ (buf + 96).toNat
    rw [n96]
    have h := geometry.systemSeparate
    change buf.toNat + 264 ≤ (AccountView.keyPtr system).toNat ∨
      (AccountView.keyPtr system).toNat + 32 ≤ buf.toNat at h
    omega
  rw [assignment_scratch_frame _ system vault programId (buf + 8) (buf + 96) x subBound outsideScratch]
  exact allocate_native_frame native subBound geometry.systemBound separate geometry.lengthBound
    (Nat.le_of_lt geometry.dataBound) run x outsideScratch outsideLength outsideData

private theorem word_read (s : SvmState) (p : Ptr) : memReadU64 s.mem p = s.readU64 p := rfl
private theorem bytes_read (s : SvmState) (p : Ptr) (n : Nat) :
    memReadBytes s.mem p n = s.readBytes p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [memReadBytes, SvmState.readBytes, SvmState.readU8, ih]

private theorem signer_images_agree (u v : SvmState) (buf recipient : Ptr)
    (bound : buf.toNat + 264 < 2 ^ 64)
    (descriptors : v.readU64 (buf + 8) = buf ∧ v.readU64 (buf + 16) = 8 ∧
      v.readU64 (buf + 24) = AccountView.keyPtr recipient ∧ v.readU64 (buf + 32) = 32 ∧
      v.readU64 (buf + 40) = buf + 88 ∧ v.readU64 (buf + 48) = 1)
    (low : ∀ x, inSpan buf 96 x → u.mem x = v.mem x)
    (recipientBytes : u.readBytes (AccountView.keyPtr recipient) 32 =
      v.readBytes (AccountView.keyPtr recipient) 32) :
    decodeSignerSeedGroup u.mem (buf + 8) 3 = decodeSignerSeedGroup v.mem (buf + 8) 3 := by
  have words (off : Ptr) (fits : off.toNat + 8 ≤ 96) :
      u.readU64 (buf + off) = v.readU64 (buf + off) := by
    have natOff := offsetNat buf off bound (by omega)
    apply readU64_eq_of_memEqRange (by rw [natOff]; omega)
    intro x inside
    apply low
    change (buf + off).toNat ≤ x.toNat ∧ x.toNat < (buf + off).toNat + 8 at inside
    rw [natOff] at inside
    change buf.toNat ≤ x.toNat ∧ x.toNat < buf.toNat + 96
    omega
  have bytes (off : Ptr) (n : Nat) (fits : off.toNat + n ≤ 96) :
      u.readBytes (buf + off) n = v.readBytes (buf + off) n := by
    have natOff := offsetNat buf off bound (by omega)
    apply SvmState.readBytes_eq_of_mem_eq _ _ _ _ (by rw [natOff]; omega)
    intro x lo hi
    apply low
    change buf.toNat ≤ x.toNat ∧ x.toNat < buf.toNat + 96
    rw [natOff] at lo hi
    omega
  have label : u.readBytes buf 8 = v.readBytes buf 8 := by
    simpa only [UInt64.add_zero] using bytes 0 8 (by decide)
  obtain ⟨p0, l0, p1, l1, p2, l2⟩ := descriptors
  simp only [decodeSignerSeedGroup, word_read, UInt64.add_assoc, UInt64.reduceAdd,
    words 8 (by decide), words 16 (by decide), words 24 (by decide), words 32 (by decide),
    words 40 (by decide), words 48 (by decide), p0, l0, p1, l1, p2, l2,
    bytes_read, UInt64.reduceToNat, label, recipientBytes, bytes 88 1 (by decide)]

private theorem signed_images_agree (u v : SvmState) (key group seeds : Ptr)
    (program : u.callerProgramId = v.callerProgramId)
    (uGroup : u.readU64 group = seeds ∧ u.readU64 (group + 8) = 3)
    (vGroup : v.readU64 group = seeds ∧ v.readU64 (group + 8) = 3)
    (decoded : decodeSignerSeedGroup u.mem seeds 3 = decodeSignerSeedGroup v.mem seeds 3)
    (keyBytes : u.readBytes key 32 = v.readBytes key 32) :
    cpiSignedBySeeds u.mem u.callerProgramId key group 1 =
      cpiSignedBySeeds v.mem v.callerProgramId key group 1 := by
  simp only [cpiSignedBySeeds, cpiSignedBySeedsLoop, word_read, uGroup.1, uGroup.2,
    vGroup.1, vGroup.2, program, UInt64.reduceToNat, decoded, bytes_read, keyBytes]

private theorem signing_handler (buf : Ptr) (s : SvmState) (recipient : AccountView)
    (digest : List UInt8) (bump : UInt8) :
    (signingState buf s recipient digest bump).cpiHandler = s.cpiHandler := by
  unfold signingState signedSeedState
  change (((seedState buf s recipient).writeU8 (buf + 88) bump).writeBytes (buf + 56) digest).cpiHandler = _
  rw [bytes_handler]
  rfl

/-- Assign's PDA authorization is derived from the canonical original inputs
through an actual successful native Allocate, not assumed for its post-state.
The extra separation hypotheses cover the seed prefix and immutable keys. -/
theorem assignment_after_allocate_canonical_signer
    (buf : Ptr) (s t : SvmState) (recipient system vault : AccountView) (programId : Ptr)
    (bump : UInt8) (geometry : InitGeometry buf vault system)
    (recipientGeometry : SourceGeometry buf vault (AccountView.keyPtr recipient))
    (vaultGeometry : SourceGeometry buf vault (AccountView.keyPtr vault))
    (seedLength : spansDisjoint (vault + ABI.accLamportsOffset + 8) 8 buf 96)
    (seedData : spansDisjoint (AccountView.dataPtr vault) 144 buf 96)
    (nonzero : buf ≠ 0) (recipientNonzero : AccountView.keyPtr recipient ≠ 0)
    (programLength : s.callerProgramId.length = 32)
    (canonical : tryFindPda (namespaceBytes ++ s.readBytes (AccountView.keyPtr recipient) 32)
      s.callerProgramId = some (s.readBytes (AccountView.keyPtr vault) 32, bump))
    (native : s.cpiHandler = defaultCpiHandler)
    (run : allocateVault system vault (buf + 8) (buf + 96)
      (signingState buf s recipient (s.readBytes (AccountView.keyPtr vault) 32) bump) = .ok () t) :
    let u := assignmentState t system vault programId (buf + 8) (buf + 96)
    cpiSignedBySeeds u.mem u.callerProgramId (AccountView.keyPtr vault) (buf + 96 + 152) 1 = true := by
  let digest := s.readBytes (AccountView.keyPtr vault) 32
  let v := signingState buf s recipient digest bump
  let a := allocationState v system vault (buf + 8) (buf + 96)
  let u := assignmentState t system vault programId (buf + 8) (buf + 96)
  have bound := geometry.scratch
  have n96 := offsetNat buf 96 bound (by decide)
  simp only [UInt64.reduceToNat] at n96
  have subBound : (buf + 96).toNat + 168 < 2 ^ 64 := by rw [n96]; omega
  have vNative : v.cpiHandler = defaultCpiHandler :=
    (signing_handler buf s recipient digest bump).trans native
  have smallOutside (x : Ptr) (outside : ¬ inSpan buf 264 x) : ¬ inSpan (buf + 96) 168 x := by
    change ¬ (buf.toNat ≤ x.toNat ∧ x.toNat < buf.toNat + 264) at outside
    change ¬ ((buf + 96).toNat ≤ x.toNat ∧ x.toNat < (buf + 96).toNat + 168)
    rw [n96]
    omega
  have lowOutside (x : Ptr) (inside : inSpan buf 96 x) : ¬ inSpan (buf + 96) 168 x := by
    change buf.toNat ≤ x.toNat ∧ x.toNat < buf.toNat + 96 at inside
    change ¬ ((buf + 96).toNat ≤ x.toNat ∧ x.toNat < (buf + 96).toNat + 168)
    rw [n96]
    omega
  have lowU (x : Ptr) (inside : inSpan buf 96 x) : u.mem x = v.mem x :=
    assignment_after_allocate_frame vNative geometry run x (lowOutside x inside)
      (not_inSpan_of_spansDisjoint seedLength inside) (not_inSpan_of_spansDisjoint seedData inside)
  have lowA (x : Ptr) (inside : inSpan buf 96 x) : a.mem x = v.mem x :=
    allocation_scratch_frame v system vault (buf + 8) (buf + 96) x subBound (lowOutside x inside)
  have keyU (p : Ptr) (g : SourceGeometry buf vault p) : u.readBytes p 32 = v.readBytes p 32 := by
    apply SvmState.readBytes_eq_of_mem_eq _ _ _ _ g.bound
    intro x lo hi
    have inside : inSpan p 32 x := ⟨lo, hi⟩
    exact assignment_after_allocate_frame vNative geometry run x
      (smallOutside x (not_inSpan_of_spansDisjoint g.scratch inside))
      (not_inSpan_of_spansDisjoint g.length inside) (not_inSpan_of_spansDisjoint g.data inside)
  have keyA (p : Ptr) (g : SourceGeometry buf vault p) : a.readBytes p 32 = v.readBytes p 32 := by
    apply SvmState.readBytes_eq_of_mem_eq _ _ _ _ g.bound
    intro x lo hi
    exact allocation_scratch_frame v system vault (buf + 8) (buf + 96) x subBound
      (smallOutside x (not_inSpan_of_spansDisjoint g.scratch ⟨lo, hi⟩))
  obtain ⟨_, _, _, length, _, _⟩ := tryFindPda_some_spec _ _ canonical
  have descriptors := signing_descriptors buf s recipient digest bump length bound
  have decodedU := signer_images_agree u v buf recipient bound descriptors lowU
    (keyU _ recipientGeometry)
  have decodedA := signer_images_agree a v buf recipient bound descriptors lowA
    (keyA _ recipientGeometry)
  obtain ⟨_, call⟩ := (allocate_ok_iff ..).mp run
  obtain ⟨_, _, _, _, _, _, _, callerEq, _⟩ :=
    sysInvokeSignedC_preserves_caller_meta (buf + 96) (buf + 96 + 56) 1 (buf + 96 + 152) 1 a t 0 call
  have callerU : u.callerProgramId = t.callerProgramId := by unfold u assignmentState copied; rfl
  have groupU := assignment_signer_group t system vault programId (buf + 8) (buf + 96) subBound
  have groupA := allocation_signer_group v system vault (buf + 8) (buf + 96) subBound
  have eqSigned := signed_images_agree u a (AccountView.keyPtr vault) (buf + 96 + 152) (buf + 8)
    (callerU.trans callerEq)
    (by simpa only [UInt64.add_assoc, UInt64.reduceAdd] using groupU)
    (by simpa only [UInt64.add_assoc, UInt64.reduceAdd] using groupA)
    (decodedU.trans decodedA.symm) ((keyU _ vaultGeometry).trans (keyA _ vaultGeometry).symm)
  apply eqSigned.trans
  exact allocation_canonical_signer buf s recipient system vault bump bound
    recipientGeometry.bound recipientGeometry.scratch vaultGeometry.bound vaultGeometry.scratch
    nonzero recipientNonzero programLength canonical

private theorem allocation_slots (s : SvmState) (system vault seeds buffer : Ptr) :
    (allocationState s system vault seeds buffer).callerSlotPrivileges = s.callerSlotPrivileges := rfl

/-- Complete actual Assign admission after actual Allocate, using original caller
slot provenance and canonical input PDA data. -/
theorem assignment_after_allocate_canonical_admission
    (buf : Ptr) (s t : SvmState) (recipient system vault : AccountView) (programId : Ptr)
    (bump : UInt8) (geometry : InitGeometry buf vault system)
    (recipientGeometry : SourceGeometry buf vault (AccountView.keyPtr recipient))
    (vaultGeometry : SourceGeometry buf vault (AccountView.keyPtr vault))
    (seedLength : spansDisjoint (vault + ABI.accLamportsOffset + 8) 8 buf 96)
    (seedData : spansDisjoint (AccountView.dataPtr vault) 144 buf 96)
    (nonzero : buf ≠ 0) (recipientNonzero : AccountView.keyPtr recipient ≠ 0)
    (programLength : s.callerProgramId.length = 32)
    (canonical : tryFindPda (namespaceBytes ++ s.readBytes (AccountView.keyPtr recipient) 32)
      s.callerProgramId = some (s.readBytes (AccountView.keyPtr vault) 32, bump))
    (native : s.cpiHandler = defaultCpiHandler)
    (run : allocateVault system vault (buf + 8) (buf + 96)
      (signingState buf s recipient (s.readBytes (AccountView.keyPtr vault) 32) bump) = .ok () t)
    (originalSigner : Bool) (accountMemory : ACC_MEM_LO ≤ vault + ABI.accLamportsOffset)
    (slot : s.callerSlotPrivileges (vault + ABI.accLamportsOffset) = some (originalSigner, true)) :
    let u := assignmentState t system vault programId (buf + 8) (buf + 96)
    let inv := invocation u (buf + 96)
    cpiAccountInfosValid inv = true ∧ cpiPrivilegesValid u.mem inv = true ∧
    ∃ info, inv.infos = [info] ∧
      cpiCalleeIsSigner u.mem inv 0 info = true ∧ cpiCalleeIsWritable u.mem inv 0 info = true := by
  let v := signingState buf s recipient (s.readBytes (AccountView.keyPtr vault) 32) bump
  let a := allocationState v system vault (buf + 8) (buf + 96)
  obtain ⟨_, call⟩ := (allocate_ok_iff ..).mp run
  have tSlots : t.callerSlotPrivileges = a.callerSlotPrivileges := (syscall_runtime_metadata call).1
  have aSlots : a.callerSlotPrivileges = v.callerSlotPrivileges :=
    allocation_slots v system vault (buf + 8) (buf + 96)
  have originalSlots : t.callerSlotPrivileges = s.callerSlotPrivileges :=
    tSlots.trans (aSlots.trans (signing_slots buf s recipient _ bump))
  have tSlot : t.callerSlotPrivileges (vault + ABI.accLamportsOffset) = some (originalSigner, true) := by
    rw [originalSlots]
    exact slot
  have bound := geometry.scratch
  have n96 := offsetNat buf 96 bound (by decide)
  simp only [UInt64.reduceToNat] at n96
  have authorized := assignment_after_allocate_canonical_signer buf s t recipient system vault programId bump
    geometry recipientGeometry vaultGeometry seedLength seedData nonzero recipientNonzero
    programLength canonical native run
  exact assignment_admission t system vault programId (buf + 8) (buf + 96) originalSigner
    (by rw [n96]; omega) accountMemory tSlot authorized

end VaultV1.Proofs.Create
