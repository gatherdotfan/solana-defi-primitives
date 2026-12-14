import VaultV1.Proofs.CreateSigner
import VaultV1.Proofs.CreateCpi

open LeanSVM LeanSVM.CPI LeanSVM.Verify
namespace VaultV1.Proofs.Create

/-- Exact account records produced by the real CPI builders. The returned info's
key and pinned pointer geometry are derived from stores, not admission premises. -/
theorem marshaled_accounts (s : SvmState) (system vault buffer : Ptr) (len : UInt64)
    (bound : buffer.toNat + 168 < 2 ^ 64) :
    let u := instructionState (infoState (metaState s buffer vault) buffer vault) buffer system len
    let inv := invocation u buffer
    inv.metasPtr = buffer + 40 ∧ inv.metasLen = 1 ∧
    decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat =
      [{ pubkeyPtr := AccountView.keyPtr vault, isWritable := true, isSigner := true }] ∧
    ∃ info, inv.infos = [info] ∧ info.keyPtr = AccountView.keyPtr vault ∧
      info.lamportsPtr = vault + ABI.accLamportsOffset ∧
      info.dataPtr = AccountView.dataPtr vault ∧ info.ownerPtr = AccountView.ownerPtr vault := by
  let m := metaState s buffer vault
  let i := infoState m buffer vault
  let u := instructionState i buffer system len
  have offset (k : UInt64) (small : k.toNat ≤ 168) :
      (buffer + k).toNat = buffer.toNat + k.toNat := u64_add_toNat_noWrap (by omega)
  have n40 := offset 40 (by decide)
  have n56 := offset 56 (by decide)
  simp only [UInt64.reduceToNat] at n40 n56
  have mf := writeMeta_ok_spec (buffer + 40) vault 1 1 s m (by rw [n40]; omega) rfl
  have inf := writeAccountInfo_ok_spec (buffer + 56) vault m i (by rw [n56]; omega) rfl
  have ix := writeInstruction_ok_spec buffer (AccountView.keyPtr system) (buffer + 40) 1
    (buffer + 112) len i u (by omega) rfl
  have ixKeep (x : Ptr) (lo : buffer.toNat + 40 ≤ x.toNat) : u.mem x = i.mem x := by
    exact ix.2.2.2.2.2.2.2.2.2 x (by change ¬ (buffer.toNat ≤ x.toNat ∧ x.toNat < buffer.toNat + 40); omega)
  have metaKeep (x : Ptr) (lo : buffer.toNat + 40 ≤ x.toNat)
      (hi : x.toNat < buffer.toNat + 50) : u.mem x = m.mem x := by
    rw [ixKeep x lo]
    exact inf.2.2.2.2.2.2.2.2.2.2.2 x (by
      change ¬ ((buffer + 56).toNat ≤ x.toNat ∧ x.toNat < (buffer + 56).toNat + 51)
      rw [n56]; omega)
  have metaWord : u.readU64 (buffer + 40) = AccountView.keyPtr vault := by
    have same : u.readU64 (buffer + 40) = m.readU64 (buffer + 40) := by
      apply readU64_eq_of_memEqRange (by rw [n40]; omega)
      intro x hx
      change (buffer + 40).toNat ≤ x.toNat ∧ x.toNat < (buffer + 40).toNat + 8 at hx
      rw [n40] at hx
      exact metaKeep x (by omega) (by omega)
    exact same.trans mf.2.2.2.2.1
  have metaByte (off : UInt64) (lo : 40 ≤ off.toNat) (hi : off.toNat < 50) :
      u.mem (buffer + off) = m.mem (buffer + off) := by
    have natOff := offset off (by omega)
    exact metaKeep _ (by rw [natOff]; omega) (by rw [natOff]; omega)
  have wrt : u.mem (buffer + 40 + 8) = 1 := by
    simpa only [UInt64.add_assoc, UInt64.reduceAdd, metaByte 48 (by decide) (by decide)] using mf.2.2.2.2.2.1
  have sig : u.mem (buffer + 40 + 9) = 1 := by
    simpa only [UInt64.add_assoc, UInt64.reduceAdd, metaByte 49 (by decide) (by decide)] using mf.2.2.2.2.2.2.1
  have infoWord (off : UInt64) (lo : 40 ≤ off.toNat) (hi : off.toNat + 8 ≤ 168) :
      u.readU64 (buffer + off) = i.readU64 (buffer + off) := by
    have natOff := offset off (by omega)
    apply readU64_eq_of_memEqRange (by rw [natOff]; omega)
    intro x hx
    change (buffer + off).toNat ≤ x.toNat ∧ x.toNat < (buffer + off).toNat + 8 at hx
    rw [natOff] at hx
    exact ixKeep x (by omega)
  have key : u.readU64 (buffer + 56) = AccountView.keyPtr vault :=
    (infoWord 56 (by decide) (by decide)).trans inf.2.2.2.2.1
  have lam : u.readU64 (buffer + 56 + 8) = vault + ABI.accLamportsOffset := by
    simpa only [UInt64.add_assoc, UInt64.reduceAdd, infoWord 64 (by decide) (by decide)] using inf.2.2.2.2.2.1
  have dat : u.readU64 (buffer + 56 + 24) = AccountView.dataPtr vault := by
    simpa only [UInt64.add_assoc, UInt64.reduceAdd, infoWord 80 (by decide) (by decide)] using inf.2.2.2.2.2.2.2.1
  have own : u.readU64 (buffer + 56 + 32) = AccountView.ownerPtr vault := by
    simpa only [UInt64.add_assoc, UInt64.reduceAdd, infoWord 88 (by decide) (by decide)] using inf.2.2.2.2.2.2.2.2.1
  have ptr : (invocation u buffer).metasPtr = buffer + 40 := ix.2.2.2.2.2.1
  have count : (invocation u buffer).metasLen = 1 := ix.2.2.2.2.2.2.1
  refine ⟨ptr, count, ?_, ?_⟩
  · rw [ptr, count]
    change ([{ pubkeyPtr := u.readU64 (buffer + 40), isWritable := (u.mem (buffer + 40 + 8) != 0), isSigner := (u.mem (buffer + 40 + 9) != 0) }] : List CpiAccountMeta) = _
    rw [metaWord, wrt, sig]
    rfl
  · refine ⟨{
      infoPtr := buffer + 56
      keyPtr := memReadU64 u.mem (buffer + 56)
      lamportsPtr := memReadU64 u.mem (buffer + 56 + 8)
      dataLen := memReadU64 u.mem (buffer + 56 + 16)
      dataPtr := memReadU64 u.mem (buffer + 56 + 24)
      ownerPtr := memReadU64 u.mem (buffer + 56 + 32)
      isSigner := u.mem (buffer + 56 + 48) != 0
      isWritable := u.mem (buffer + 56 + 49) != 0 }, rfl, key, lam, dat, own⟩

/-- The actual singleton info contains the builder's original data length and
its concrete ABI record address. No decoded length is assumed. -/
theorem marshaled_info_length (s : SvmState) (system vault buffer : Ptr) (len : UInt64)
    (bound : buffer.toNat + 168 < 2 ^ 64) (info : CpiAccountInfo)
    (infos : (invocation (instructionState (infoState (metaState s buffer vault) buffer vault)
      buffer system len) buffer).infos = [info]) :
    info.infoPtr = buffer + 56 ∧
      info.dataLen = (metaState s buffer vault).readU64 (vault + ABI.accDataLenOffset) := by
  let m := metaState s buffer vault
  let i := infoState m buffer vault
  let u := instructionState i buffer system len
  have offset (k : UInt64) (small : k.toNat ≤ 168) :
      (buffer + k).toNat = buffer.toNat + k.toNat := u64_add_toNat_noWrap (by omega)
  have n56 := offset 56 (by decide)
  have n72 := offset 72 (by decide)
  simp only [UInt64.reduceToNat] at n56 n72
  have inf := writeAccountInfo_ok_spec (buffer + 56) vault m i (by rw [n56]; omega) rfl
  have ix := writeInstruction_ok_spec buffer (AccountView.keyPtr system) (buffer + 40) 1
    (buffer + 112) len i u (by omega) rfl
  have same : u.readU64 (buffer + 72) = i.readU64 (buffer + 72) := by
    apply readU64_eq_of_memEqRange (by rw [n72]; omega)
    intro x hx
    change (buffer + 72).toNat ≤ x.toNat ∧ x.toNat < (buffer + 72).toNat + 8 at hx
    rw [n72] at hx
    exact ix.2.2.2.2.2.2.2.2.2 x (by
      change ¬ (buffer.toNat ≤ x.toNat ∧ x.toNat < buffer.toNat + 40)
      omega)
  have stored : u.readU64 (buffer + 56 + 16) = m.readU64 (vault + ABI.accDataLenOffset) := by
    simpa only [UInt64.add_assoc, UInt64.reduceAdd, same] using inf.2.2.2.2.2.2.1
  have decoded : (decodeCpiInfos u.mem (buffer + 56) 1).head? = some info := by
    change (invocation u buffer).infos.head? = some info
    rw [infos]
    rfl
  simp only [decodeCpiInfos, List.head?_cons, Option.some.injEq] at decoded
  rw [← decoded]
  exact ⟨rfl, stored⟩

/-- The SDK's fixed serialized-header offsets satisfy its pointer-pinning rule.
Only the runtime account-memory lower bound is an external geometry premise. -/
theorem vault_info_pinned (info : CpiAccountInfo) (vault : Ptr)
    (key : info.keyPtr = AccountView.keyPtr vault)
    (lam : info.lamportsPtr = vault + ABI.accLamportsOffset)
    (dat : info.dataPtr = AccountView.dataPtr vault)
    (own : info.ownerPtr = AccountView.ownerPtr vault)
    (accountMemory : ACC_MEM_LO ≤ vault + ABI.accLamportsOffset) :
    cpiAccountInfoPinned info = true := by
  simp only [cpiAccountInfoPinned, key, lam, dat, own]
  have k : AccountView.keyPtr vault = vault + ABI.accLamportsOffset - 64 := by
    change vault + 8 = vault + (8 + 64) - 64
    rw [← UInt64.add_assoc, UInt64.add_sub_cancel]
  have o : AccountView.ownerPtr vault = vault + ABI.accLamportsOffset - 32 := by
    change vault + 40 = vault + (40 + 32) - 32
    rw [← UInt64.add_assoc, UInt64.add_sub_cancel]
  have d : AccountView.dataPtr vault = vault + ABI.accLamportsOffset + 16 := by
    change vault + 88 = vault + 72 + 16
    simp only [UInt64.add_assoc, UInt64.reduceAdd]
  simp only [k, o, d, accountMemory, decide_true, beq_self_eq_true, Bool.and_self]

theorem single_account_admission (mem : Ptr → UInt8) (inv : CpiInvocation)
    (info : CpiAccountInfo) (key : Ptr) (originalSigner : Bool)
    (infos : inv.infos = [info]) (keyEq : info.keyPtr = key)
    (pinned : cpiAccountInfoPinned info = true)
    (slot : inv.callerSlotPrivileges info.lamportsPtr = some (originalSigner, true))
    (metasLen : inv.metasLen = 1) (metasNonzero : inv.metasPtr ≠ 0)
    (metas : decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat =
      [{ pubkeyPtr := key, isWritable := true, isSigner := true }])
    (seedsLen : inv.seedsLen = 1) (seedsNonzero : inv.seedsPtr ≠ 0)
    (signed : cpiSignedBySeeds mem inv.callerProgramId key inv.seedsPtr inv.seedsLen = true) :
    cpiAccountInfosValid inv = true ∧ cpiPrivilegesValid mem inv = true ∧
    cpiCalleeIsSigner mem inv 0 info = true ∧ cpiCalleeIsWritable mem inv 0 info = true := by
  have equal : memEq32 mem info.keyPtr key = true := by simp [keyEq, memEq32]
  have privileges : cpiCallerPrivileges inv.callerSlotPrivileges mem info = (originalSigner, true) := by
    simp only [cpiCallerPrivileges, slot]
  have signedInfo : cpiSignedBySeeds mem inv.callerProgramId info.keyPtr inv.seedsPtr inv.seedsLen = true := by
    rw [keyEq]; exact signed
  have metaCount : (inv.metasLen == 0) = false := by rw [metasLen]; rfl
  have metaPointer : (inv.metasPtr == 0) = false := beq_eq_false_iff_ne.mpr metasNonzero
  have seedPointer : (inv.seedsPtr == 0) = false := beq_eq_false_iff_ne.mpr seedsNonzero
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [cpiAccountInfosValid, infos, pinned, slot]
  · unfold cpiPrivilegesValid
    simp only [seedsLen, MAX_CPI_SIGNERS, metasLen, seedPointer, metaPointer,
      show decide ((1 : UInt64) > 16) = false from rfl,
      show decide ((1 : UInt64) > 255) = false from rfl,
      show ((1 : UInt64) != 0) = true from rfl, show ((1 : UInt64) == 0) = false from rfl,
      Bool.true_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    have ms : decodeCpiMetas mem inv.metasPtr 1 =
        [{ pubkeyPtr := key, isWritable := true, isSigner := true }] := by
      simpa only [metasLen, UInt64.reduceToNat] using metas
    rw [seedsLen] at signedInfo
    simp [ms, infos, equal, privileges, signedInfo]
  · unfold cpiCalleeIsSigner
    simp only [metaCount, metaPointer, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      metas, List.getElem?_cons_zero, privileges, signedInfo, Bool.or_true, equal, Bool.and_self]
  · unfold cpiCalleeIsWritable
    simp only [privileges, Bool.not_true, metaCount, metaPointer, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, metas, List.getElem?_cons_zero, equal, Bool.and_self]

private theorem invocation_signed (s : SvmState) (buffer key : Ptr)
    (h : cpiSignedBySeeds s.mem s.callerProgramId key (buffer + 152) 1 = true) :
    cpiSignedBySeeds s.mem (invocation s buffer).callerProgramId key
      (invocation s buffer).seedsPtr (invocation s buffer).seedsLen = true := h

/-- Actual Allocate marshalling passes the runtime's account-info, privilege and
callee-access checks when its PDA signer is authorized and its original caller
slot grants write access. The caller slot is runtime provenance, not mutable
SolAccountInfo flags. -/
theorem allocation_admission (s : SvmState) (system vault seeds buffer : Ptr)
    (originalSigner : Bool) (bound : buffer.toNat + 168 < 2 ^ 64)
    (accountMemory : ACC_MEM_LO ≤ vault + ABI.accLamportsOffset)
    (slot : s.callerSlotPrivileges (vault + ABI.accLamportsOffset) = some (originalSigner, true))
    (signed : let u := allocationState s system vault seeds buffer
      cpiSignedBySeeds u.mem u.callerProgramId (AccountView.keyPtr vault) (buffer + 152) 1 = true) :
    let u := allocationState s system vault seeds buffer
    let inv := invocation u buffer
    cpiAccountInfosValid inv = true ∧ cpiPrivilegesValid u.mem inv = true ∧
    ∃ info, inv.infos = [info] ∧
      cpiCalleeIsSigner u.mem inv 0 info = true ∧ cpiCalleeIsWritable u.mem inv 0 info = true := by
  let u := allocationState s system vault seeds buffer
  let inv := invocation u buffer
  obtain ⟨ptr, count, metas, info, infos, key, lam, dat, own⟩ :=
    marshaled_accounts (((signerState s buffer seeds).writeU32 (buffer + 112 + 0) 8).writeU64
      (buffer + 112 + 4) stateSize) system vault buffer 12 bound
  change inv.metasPtr = buffer + 40 at ptr
  have nonzero (off : UInt64) (positive : 0 < off.toNat) (fits : off.toNat ≤ 168) : buffer + off ≠ 0 := by
    have natOff : (buffer + off).toNat = buffer.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    intro eq
    have eqNat := congrArg UInt64.toNat eq
    rw [natOff] at eqNat
    change buffer.toNat + off.toNat = 0 at eqNat
    omega
  have slots : inv.callerSlotPrivileges = s.callerSlotPrivileges := rfl
  have slotInfo : inv.callerSlotPrivileges info.lamportsPtr = some (originalSigner, true) := by
    rw [slots, lam]; exact slot
  have pinned := vault_info_pinned info vault key lam dat own accountMemory
  have seedCount : inv.seedsLen = 1 := rfl
  have seedNonzero : inv.seedsPtr ≠ 0 := nonzero 152 (by decide) (by decide)
  have authenticated : cpiSignedBySeeds u.mem inv.callerProgramId (AccountView.keyPtr vault) inv.seedsPtr inv.seedsLen = true :=
    invocation_signed u buffer (AccountView.keyPtr vault) signed
  have admitted := single_account_admission u.mem inv info (AccountView.keyPtr vault) originalSigner
    infos key pinned slotInfo count (by rw [ptr]; exact nonzero 40 (by decide) (by decide))
    metas seedCount seedNonzero authenticated
  exact ⟨admitted.1, admitted.2.1, info, infos, admitted.2.2⟩

private theorem bytes_slots (s : SvmState) (p : Ptr) (bytes : List UInt8) :
    (s.writeBytes p bytes).callerSlotPrivileges = s.callerSlotPrivileges := by
  induction bytes generalizing s p with
  | nil => rfl
  | cons b rest ih => exact ih (s.writeU8 p b) (p + 1)

/-- Initializer seed preparation cannot change the runtime's authoritative
caller privilege table. -/
theorem signing_slots (buf : Ptr) (s : SvmState) (recipient : AccountView)
    (digest : List UInt8) (bump : UInt8) :
    (signingState buf s recipient digest bump).callerSlotPrivileges = s.callerSlotPrivileges := by
  unfold signingState signedSeedState
  change (((seedState buf s recipient).writeU8 (buf + 88) bump).writeBytes
    (buf + 56) digest).callerSlotPrivileges = _
  rw [bytes_slots]
  rfl

/-- Canonical initial input addresses and authentic writable caller-slot metadata
suffice for all four actual Allocate CPI admission checks. No decoded records,
PDA authorization flags, successful CPI runs or admission booleans are premises.
The external assumptions are the canonical PDA fact, program-ID length and
nonoverlapping runtime memory geometry/slot provenance. -/
theorem allocation_canonical_admission (buf : Ptr) (s : SvmState)
    (recipient system vault : AccountView) (bump : UInt8) (originalSigner : Bool)
    (bound : buf.toNat + 264 < 2 ^ 64)
    (recipientBound : (AccountView.keyPtr recipient).toNat + 32 ≤ 2 ^ 64)
    (recipientSeparate : spansDisjoint buf 264 (AccountView.keyPtr recipient) 32)
    (vaultBound : (AccountView.keyPtr vault).toNat + 32 ≤ 2 ^ 64)
    (vaultSeparate : spansDisjoint buf 264 (AccountView.keyPtr vault) 32)
    (nonzero : buf ≠ 0) (recipientNonzero : AccountView.keyPtr recipient ≠ 0)
    (programLength : s.callerProgramId.length = 32)
    (canonical : tryFindPda (namespaceBytes ++ s.readBytes (AccountView.keyPtr recipient) 32)
      s.callerProgramId = some (s.readBytes (AccountView.keyPtr vault) 32, bump))
    (accountMemory : ACC_MEM_LO ≤ vault + ABI.accLamportsOffset)
    (slot : s.callerSlotPrivileges (vault + ABI.accLamportsOffset) = some (originalSigner, true)) :
    let u := allocationState (signingState buf s recipient (s.readBytes (AccountView.keyPtr vault) 32) bump)
      system vault (buf + 8) (buf + 96)
    let inv := invocation u (buf + 96)
    cpiAccountInfosValid inv = true ∧ cpiPrivilegesValid u.mem inv = true ∧
    ∃ info, inv.infos = [info] ∧
      cpiCalleeIsSigner u.mem inv 0 info = true ∧ cpiCalleeIsWritable u.mem inv 0 info = true := by
  let v := signingState buf s recipient (s.readBytes (AccountView.keyPtr vault) 32) bump
  have n96 : (buf + 96).toNat = buf.toNat + 96 := by
    rw [u64_add_toNat_noWrap (by change buf.toNat + 96 < 2 ^ 64; omega)]
    rfl
  have authorized := allocation_canonical_signer buf s recipient system vault bump bound
    recipientBound recipientSeparate vaultBound vaultSeparate nonzero recipientNonzero programLength canonical
  have slots : v.callerSlotPrivileges (vault + ABI.accLamportsOffset) = some (originalSigner, true) := by
    rw [signing_slots]
    exact slot
  exact allocation_admission v system vault (buf + 8) (buf + 96) originalSigner
    (by rw [n96]; omega) accountMemory slots authorized

end VaultV1.Proofs.Create
