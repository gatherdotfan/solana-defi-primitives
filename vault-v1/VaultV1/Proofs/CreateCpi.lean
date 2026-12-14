import VaultV1.Proofs.CreateMarshalling

open LeanSVM LeanSVM.CPI LeanSVM.Verify
namespace VaultV1.Proofs.Create

/-- The actual one-account signed call made by both creation adapters. -/
def invocation (s : SvmState) (buffer : Ptr) : CpiInvocation :=
  decodeCpiInvocation s.mem buffer (buffer + 56) 1 (buffer + 152) 1
    s.callerProgramId s.txDataAllocated s.callerSlotPrivileges

private theorem meta_image (s : SvmState) (buffer vault : Ptr) :
    writeMeta (buffer + 40) vault 1 1 s = .ok () (metaState s buffer vault) := rfl
private theorem info_image (s : SvmState) (buffer vault : Ptr) :
    writeAccountInfo (buffer + 56) vault s = .ok () (infoState s buffer vault) := rfl
private theorem instruction_image (s : SvmState) (buffer system : Ptr) (len : UInt64) :
    writeInstruction buffer (AccountView.keyPtr system) (buffer + 40) 1 (buffer + 112) len s =
      .ok () (instructionState s buffer system len) := rfl

/-- Native Assign receives precisely its fixed opcode, data length and target owner pointer. -/
theorem assignment_wire (s : SvmState) (system vault programId seeds buffer : Ptr)
    (bound : buffer.toNat + 168 < 2 ^ 64) :
    let u := assignmentState s system vault programId seeds buffer
    let inv := invocation u buffer
    inv.dataLen = 36 ∧ inv.dataPtr = buffer + 112 ∧
    memReadU32 u.mem inv.dataPtr = 1 ∧
    ∃ info, inv.infos = [info] ∧ info.ownerPtr = AccountView.ownerPtr vault := by
  let s0 := signerState s buffer seeds
  let s1 := s0.writeU32 (buffer + 112 + 0) 1
  let s2 := copied s1 (buffer + 112 + 4) programId
  let s3 := metaState s2 buffer vault
  let s4 := infoState s3 buffer vault
  let u := instructionState s4 buffer system 36
  have offset (k : UInt64) (small : k.toNat ≤ 168) :
      (buffer + k).toNat = buffer.toNat + k.toNat := u64_add_toNat_noWrap (by omega)
  have n56 := offset 56 (by decide)
  have n88 := offset 88 (by decide)
  have n112 := offset 112 (by decide)
  have n116 := offset 116 (by decide)
  have n40 := offset 40 (by decide)
  simp only [UInt64.reduceToNat] at n56 n88 n112 n116 n40
  have ixFacts := writeInstruction_ok_spec buffer (AccountView.keyPtr system) (buffer + 40) 1
    (buffer + 112) 36 s4 u (by omega) (instruction_image s4 buffer system 36)
  have infoFacts := writeAccountInfo_ok_spec (buffer + 56) vault s3 s4
    (by rw [n56]; omega) (info_image s3 buffer vault)
  have ixFrame := (WritesWithin.cpiWriteInstruction buffer (AccountView.keyPtr system)
    (buffer + 40) 1 (buffer + 112) 36 (by omega)) s4 () u (instruction_image s4 buffer system 36)
  have infoFrame := (WritesWithin.cpiWriteAccountInfo (buffer + 56) vault
    (by rw [n56]; omega)) s3 () s4 (info_image s3 buffer vault)
  have metaFrame := (WritesWithin.cpiWriteMeta (buffer + 40) vault 1 1
    (by rw [n40]; omega)) s2 () s3 (meta_image s2 buffer vault)
  have copyFrame := (WritesWithin.pubkeyCopy (buffer + 112 + 4) programId
    (by simpa only [UInt64.add_assoc, UInt64.reduceAdd, n116] using (show buffer.toNat + 116 + 32 ≤ 2 ^ 64 by omega)))
    s1 () s2 (copy_run s1 (buffer + 112 + 4) programId)
  have op : u.readU32 (buffer + 112) = 1 := by
    have same : u.readU32 (buffer + 112) = s1.readU32 (buffer + 112) := by
      apply readU32_eq_of_memEqRange (by rw [n112]; omega)
      intro x inside
      change (buffer + 112).toNat ≤ x.toNat ∧ x.toNat < (buffer + 112).toNat + 4 at inside
      rw [n112] at inside
      rw [ixFrame x (by change ¬ (buffer.toNat ≤ x.toNat ∧ x.toNat < buffer.toNat + 40); omega)]
      rw [infoFrame x (by change ¬ ((buffer + 56).toNat ≤ x.toNat ∧ x.toNat < (buffer + 56).toNat + 51); rw [n56]; omega)]
      rw [metaFrame x (by change ¬ ((buffer + 40).toNat ≤ x.toNat ∧ x.toNat < (buffer + 40).toNat + 10); rw [n40]; omega)]
      exact copyFrame x (by
        change ¬ ((buffer + 112 + 4).toNat ≤ x.toNat ∧ x.toNat < (buffer + 112 + 4).toNat + 32)
        simp only [UInt64.add_assoc, UInt64.reduceAdd, n116]
        omega)
    rw [same]
    change (s0.writeU32 (buffer + 112 + 0) 1).readU32 (buffer + 112) = 1
    simp only [UInt64.add_zero, readU32_writeU32_same]
  have own : u.readU64 (buffer + 56 + 32) = AccountView.ownerPtr vault := by
    have same : u.readU64 (buffer + 88) = s4.readU64 (buffer + 88) := by
      apply readU64_eq_of_memEqRange (by rw [n88]; omega)
      intro x inside
      change (buffer + 88).toNat ≤ x.toNat ∧ x.toNat < (buffer + 88).toNat + 8 at inside
      rw [n88] at inside
      exact ixFrame x (by change ¬ (buffer.toNat ≤ x.toNat ∧ x.toNat < buffer.toNat + 40); omega)
    have stored := infoFacts.2.2.2.2.2.2.2.2.1
    simpa only [UInt64.add_assoc, UInt64.reduceAdd, same] using stored
  change (invocation u buffer).dataLen = 36 ∧ (invocation u buffer).dataPtr = buffer + 112 ∧
    memReadU32 u.mem (invocation u buffer).dataPtr = 1 ∧ _
  have len : (invocation u buffer).dataLen = 36 := ixFacts.2.2.2.2.2.2.2.2.1
  have ptr : (invocation u buffer).dataPtr = buffer + 112 := ixFacts.2.2.2.2.2.2.2.1
  refine ⟨len, ptr, ?_, ?_⟩
  · rw [ptr]
    exact op
  · refine ⟨{
      infoPtr := buffer + 56
      keyPtr := memReadU64 u.mem (buffer + 56)
      lamportsPtr := memReadU64 u.mem (buffer + 56 + 8)
      dataLen := memReadU64 u.mem (buffer + 56 + 16)
      dataPtr := memReadU64 u.mem (buffer + 56 + 24)
      ownerPtr := memReadU64 u.mem (buffer + 56 + 32)
      isSigner := u.mem (buffer + 56 + 48) != 0
      isWritable := u.mem (buffer + 56 + 49) != 0 }, rfl, own⟩


/-- Under lean-svm's native System semantics, the actual Assign adapter preserves
every byte outside its scratch and the vault owner. The callee-specific frame
is required: the generic realloc writeback envelope is deliberately broader
than Assign's actual owner-only writes. No account-preservation result is a premise. -/
theorem assign_native_frame {s t : SvmState} {system vault programId seeds buffer : Ptr}
    (native : s.cpiHandler = defaultCpiHandler)
    (bound : buffer.toNat + 168 < 2 ^ 64)
    (systemBound : (AccountView.keyPtr system).toNat + 32 ≤ 2 ^ 64)
    (systemSeparate : spansDisjoint buffer 168 (AccountView.keyPtr system) 32)
    (ownerBound : (AccountView.ownerPtr vault).toNat + 32 ≤ 2 ^ 64)
    (run : assignVault system vault programId seeds buffer s = .ok () t)
    (x : Ptr) (outsideScratch : ¬ inSpan buffer 168 x)
    (outsideOwner : ¬ inSpan (AccountView.ownerPtr vault) 32 x) :
    t.mem x = s.mem x := by
  obtain ⟨pin, call⟩ := (assign_ok_iff ..).mp run
  let u := assignmentState s system vault programId seeds buffer
  have handlerEq : u.cpiHandler = defaultCpiHandler := by
    unfold u assignmentState instructionState infoState metaState signerState copied
    exact native
  obtain ⟨len, _, op, info, infos, owner⟩ := assignment_wire s system vault programId seeds buffer bound
  have sys := assignment_is_system s system vault programId seeds buffer bound systemBound systemSeparate pin
  obtain ⟨_, _, _, proposed, handler, _, _, _, _, memory, _⟩ :=
    sysInvokeSignedC_ok0_elim buffer (buffer + 56) 1 (buffer + 152) 1 u t call
  rw [handlerEq] at handler
  have rule := defaultCpiHandler_systemAssign_exact_ok u.mem proposed (invocation u buffer) info []
    sys (by rw [len]; decide) op infos handler
  have untouched : proposed x = u.mem x := by
    rcases rule with unchanged | changed
    · rw [unchanged.2]
    · have frame := changed.2.2.2.2 (by rw [owner]; exact ownerBound)
      apply frame x
      rw [owner]
      exact outsideOwner
  calc
    t.mem x = u.mem x := by rw [memory x, untouched]; simp
    _ = s.mem x := assignment_scratch_frame s system vault programId seeds buffer x bound outsideScratch


private theorem marshaled_info (s : SvmState) (system vault buffer : Ptr) (len : UInt64)
    (bound : buffer.toNat + 168 < 2 ^ 64) :
    let u := instructionState (infoState s buffer vault) buffer system len
    ∃ info, (invocation u buffer).infos = [info] ∧
      info.infoPtr = buffer + 56 ∧ info.ownerPtr = AccountView.ownerPtr vault ∧
      info.lamportsPtr = vault + ABI.accLamportsOffset ∧ info.dataPtr = AccountView.dataPtr vault := by
  let v := infoState s buffer vault
  let u := instructionState v buffer system len
  have offset (k : UInt64) (small : k.toNat ≤ 168) :
      (buffer + k).toNat = buffer.toNat + k.toNat := u64_add_toNat_noWrap (by omega)
  have n56 := offset 56 (by decide)
  simp only [UInt64.reduceToNat] at n56
  have infoFacts := writeAccountInfo_ok_spec (buffer + 56) vault s v (by rw [n56]; omega) (info_image s buffer vault)
  have frame := (WritesWithin.cpiWriteInstruction buffer (AccountView.keyPtr system)
    (buffer + 40) 1 (buffer + 112) len (by omega)) v () u (instruction_image v buffer system len)
  have keep (off : UInt64) (lo : 40 ≤ off.toNat) (hi : off.toNat + 8 ≤ 168) :
      u.readU64 (buffer + off) = v.readU64 (buffer + off) := by
    have natOff := offset off (by omega)
    apply readU64_eq_of_memEqRange (by rw [natOff]; omega)
    intro x inside
    apply frame x
    change (buffer + off).toNat ≤ x.toNat ∧ x.toNat < (buffer + off).toNat + 8 at inside
    rw [natOff] at inside
    change ¬ (buffer.toNat ≤ x.toNat ∧ x.toNat < buffer.toNat + 40)
    omega
  have own := infoFacts.2.2.2.2.2.2.2.2.1
  have lam := infoFacts.2.2.2.2.2.1
  have dat := infoFacts.2.2.2.2.2.2.2.1
  refine ⟨{
    infoPtr := buffer + 56
    keyPtr := memReadU64 u.mem (buffer + 56)
    lamportsPtr := memReadU64 u.mem (buffer + 56 + 8)
    dataLen := memReadU64 u.mem (buffer + 56 + 16)
    dataPtr := memReadU64 u.mem (buffer + 56 + 24)
    ownerPtr := memReadU64 u.mem (buffer + 56 + 32)
    isSigner := u.mem (buffer + 56 + 48) != 0
    isWritable := u.mem (buffer + 56 + 49) != 0 }, rfl, rfl, ?_, ?_, ?_⟩
  · change u.readU64 (buffer + 56 + 32) = _
    simpa only [UInt64.add_assoc, UInt64.reduceAdd, keep 88 (by decide) (by decide)] using own
  · change u.readU64 (buffer + 56 + 8) = _
    simpa only [UInt64.add_assoc, UInt64.reduceAdd, keep 64 (by decide) (by decide)] using lam
  · change u.readU64 (buffer + 56 + 24) = _
    simpa only [UInt64.add_assoc, UInt64.reduceAdd, keep 80 (by decide) (by decide)] using dat

/-- Allocate receives the native fixed 144-byte allocation request and exactly
one info record whose allocation targets are the actual vault's serialized fields. -/
theorem allocation_wire (s : SvmState) (system vault seeds buffer : Ptr)
    (bound : buffer.toNat + 168 < 2 ^ 64) :
    let u := allocationState s system vault seeds buffer
    let inv := invocation u buffer
    inv.dataLen = 12 ∧ inv.dataPtr = buffer + 112 ∧
    memReadU32 u.mem inv.dataPtr = 8 ∧ memReadU64 u.mem (inv.dataPtr + 4) = stateSize ∧
    ∃ info, inv.infos = [info] ∧ info.infoPtr = buffer + 56 ∧
      info.lamportsPtr = vault + ABI.accLamportsOffset ∧ info.dataPtr = AccountView.dataPtr vault := by
  let s0 := signerState s buffer seeds
  let s1 := s0.writeU32 (buffer + 112 + 0) 8
  let s2 := s1.writeU64 (buffer + 112 + 4) stateSize
  let s3 := metaState s2 buffer vault
  let s4 := infoState s3 buffer vault
  let u := instructionState s4 buffer system 12
  have offset (k : UInt64) (small : k.toNat ≤ 168) :
      (buffer + k).toNat = buffer.toNat + k.toNat := u64_add_toNat_noWrap (by omega)
  have n56 := offset 56 (by decide)
  have n112 := offset 112 (by decide)
  have n116 := offset 116 (by decide)
  have n40 := offset 40 (by decide)
  simp only [UInt64.reduceToNat] at n56 n112 n116 n40
  have ixFacts := writeInstruction_ok_spec buffer (AccountView.keyPtr system) (buffer + 40) 1
    (buffer + 112) 12 s4 u (by omega) (instruction_image s4 buffer system 12)
  have ixFrame := (WritesWithin.cpiWriteInstruction buffer (AccountView.keyPtr system)
    (buffer + 40) 1 (buffer + 112) 12 (by omega)) s4 () u (instruction_image s4 buffer system 12)
  have infoFrame := (WritesWithin.cpiWriteAccountInfo (buffer + 56) vault
    (by rw [n56]; omega)) s3 () s4 (info_image s3 buffer vault)
  have metaFrame := (WritesWithin.cpiWriteMeta (buffer + 40) vault 1 1
    (by rw [n40]; omega)) s2 () s3 (meta_image s2 buffer vault)
  have dataFrame (x : Ptr) (inside : buffer.toNat + 112 ≤ x.toNat ∧ x.toNat < buffer.toNat + 124) :
      u.mem x = s2.mem x := by
    rw [ixFrame x (by change ¬ (buffer.toNat ≤ x.toNat ∧ x.toNat < buffer.toNat + 40); omega)]
    rw [infoFrame x (by change ¬ ((buffer + 56).toNat ≤ x.toNat ∧ x.toNat < (buffer + 56).toNat + 51); rw [n56]; omega)]
    exact metaFrame x (by change ¬ ((buffer + 40).toNat ≤ x.toNat ∧ x.toNat < (buffer + 40).toNat + 10); rw [n40]; omega)
  have op : u.readU32 (buffer + 112) = 8 := by
    have same : u.readU32 (buffer + 112) = s1.readU32 (buffer + 112) := by
      apply readU32_eq_of_memEqRange (by rw [n112]; omega)
      intro x inside
      change (buffer + 112).toNat ≤ x.toNat ∧ x.toNat < (buffer + 112).toNat + 4 at inside
      rw [n112] at inside
      rw [dataFrame x (by omega)]
      apply mem_writeU64_outside_span _ (buffer + 112 + 4) x stateSize
      · simp only [UInt64.add_assoc, UInt64.reduceAdd, n116]; omega
      · change ¬ ((buffer + 112 + 4).toNat ≤ x.toNat ∧ x.toNat < (buffer + 112 + 4).toNat + 8)
        simp only [UInt64.add_assoc, UInt64.reduceAdd, n116]; omega
    rw [same]
    change (s0.writeU32 (buffer + 112 + 0) 8).readU32 (buffer + 112) = 8
    simp only [UInt64.add_zero, readU32_writeU32_same]
  have space : u.readU64 (buffer + 112 + 4) = stateSize := by
    have same : u.readU64 (buffer + 116) = s2.readU64 (buffer + 116) := by
      apply readU64_eq_of_memEqRange (by rw [n116]; omega)
      intro x inside
      change (buffer + 116).toNat ≤ x.toNat ∧ x.toNat < (buffer + 116).toNat + 8 at inside
      rw [n116] at inside
      exact dataFrame x (by omega)
    simp only [UInt64.add_assoc, UInt64.reduceAdd, same]
    dsimp only [s2]
    simp only [UInt64.add_assoc, UInt64.reduceAdd, SvmState.readU64_writeU64_same]
  have len : (invocation u buffer).dataLen = 12 := ixFacts.2.2.2.2.2.2.2.2.1
  have ptr : (invocation u buffer).dataPtr = buffer + 112 := ixFacts.2.2.2.2.2.2.2.1
  obtain ⟨info, infos, ip, _, lp, dp⟩ := marshaled_info s3 system vault buffer 12 bound
  refine ⟨len, ptr, ?_, ?_, info, infos, ip, lp, dp⟩
  · change u.readU32 (invocation u buffer).dataPtr = 8
    rw [ptr]; exact op
  · change u.readU64 ((invocation u buffer).dataPtr + 4) = stateSize
    rw [ptr]; exact space


/-- The actual native Allocate adapter can modify only scratch, the vault length
word and its 144 initialized data bytes. In particular it cannot change balance,
recipient keys, registered-key accounts, or arbitrary other account bytes. -/
theorem allocate_native_frame {s t : SvmState} {system vault seeds buffer : Ptr}
    (native : s.cpiHandler = defaultCpiHandler)
    (bound : buffer.toNat + 168 < 2 ^ 64)
    (systemBound : (AccountView.keyPtr system).toNat + 32 ≤ 2 ^ 64)
    (systemSeparate : spansDisjoint buffer 168 (AccountView.keyPtr system) 32)
    (lengthBound : (vault + ABI.accLamportsOffset + 8).toNat + 8 ≤ 2 ^ 64)
    (dataBound : (AccountView.dataPtr vault).toNat + 144 ≤ 2 ^ 64)
    (run : allocateVault system vault seeds buffer s = .ok () t)
    (x : Ptr) (outsideScratch : ¬ inSpan buffer 168 x)
    (outsideLength : ¬ inSpan (vault + ABI.accLamportsOffset + 8) 8 x)
    (outsideData : ¬ inSpan (AccountView.dataPtr vault) 144 x) :
    t.mem x = s.mem x := by
  obtain ⟨pin, call⟩ := (allocate_ok_iff ..).mp run
  let u := allocationState s system vault seeds buffer
  have handlerEq : u.cpiHandler = defaultCpiHandler := by
    unfold u allocationState instructionState infoState metaState signerState
    exact native
  obtain ⟨len, _, op, space, info, infos, ip, lp, dp⟩ := allocation_wire s system vault seeds buffer bound
  change memReadU64 u.mem ((invocation u buffer).dataPtr + 4) = stateSize at space
  have sys := allocation_is_system s system vault seeds buffer bound systemBound systemSeparate pin
  obtain ⟨_, _, _, proposed, handler, _, _, _, _, memory, _⟩ :=
    sysInvokeSignedC_ok0_elim buffer (buffer + 56) 1 (buffer + 152) 1 u t call
  rw [handlerEq] at handler
  have n72 : (buffer + 72).toNat = buffer.toNat + 72 :=
    u64_add_toNat_noWrap (by change buffer.toNat + 72 < 2 ^ 64; omega)
  have rule := defaultCpiHandler_systemAllocate_frame_ok u.mem proposed (invocation u buffer) info []
    sys (by rw [len]; decide) op infos
    (by rw [ip]; simp only [UInt64.add_assoc, UInt64.reduceAdd, n72]; omega)
    (by rw [lp]; exact lengthBound)
    (by rw [dp, space]; exact dataBound) handler
  obtain ⟨_, _, _, _, _, _, _, frame⟩ := rule
  have untouched : proposed x = u.mem x := by
    apply frame x
    rintro (inInfo | inLength | inData)
    · apply outsideScratch
      rw [ip] at inInfo
      change (buffer + 56 + 16).toNat ≤ x.toNat ∧ x.toNat < (buffer + 56 + 16).toNat + 8 at inInfo
      simp only [UInt64.add_assoc, UInt64.reduceAdd, n72] at inInfo
      change buffer.toNat ≤ x.toNat ∧ x.toNat < buffer.toNat + 168
      omega
    · apply outsideLength
      simpa only [lp] using inLength
    · apply outsideData
      simpa [dp, space, inSpanNat, inSpan, stateSize] using inData
  calc
    t.mem x = u.mem x := by rw [memory x, untouched]; simp
    _ = s.mem x := allocation_scratch_frame s system vault seeds buffer x bound outsideScratch

end VaultV1.Proofs.Create
