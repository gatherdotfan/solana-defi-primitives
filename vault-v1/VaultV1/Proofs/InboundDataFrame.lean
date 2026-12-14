import VaultV1.Proofs.InboundWriteback

open LeanSVM LeanSVM.Verify

namespace VaultV1.Proofs.InboundDataFrame

/-- Byte equality follows from an actual fixed-length memory read, without any
assumption about the memory outside the read. -/
theorem bytes_equal (m n : Ptr → UInt8) (p q : Ptr) (len : Nat)
    (same : memReadBytes m p len = memReadBytes n q len)
    (off : Nat) (inside : off < len) :
    m (p + UInt64.ofNat off) = n (q + UInt64.ofNat off) := by
  induction len generalizing p q off with
  | zero => omega
  | succ len ih =>
    have pair := List.cons.inj same
    cases off with
    | zero => simpa only [UInt64.reduceOfNat, UInt64.add_zero] using pair.1
    | succ off =>
      have tail := ih (p + 1) (q + 1) pair.2 off (by omega)
      have plus (x : Ptr) : x + 1 + UInt64.ofNat off = x + UInt64.ofNat (off + 1) := by
        rw [UInt64.add_assoc]
        congr 1
        apply UInt64.toNat_inj.mp
        simp [UInt64.toNat_add, UInt64.toNat_ofNat']
        omega
      simpa only [plus] using tail

private theorem slot_geometry {s : SvmState} {input : Ptr}
    {specs : List SerializedAccSpec} {ixLen : UInt64}
    (layout : ValidSerializedInput s input specs ixLen)
    {i : Nat} (index : i < specs.length) (nondup : (specs[i]'index).isDup = false) :
    let p := accPtr input specs i
    ACC_MEM_LO.toNat ≤ p.toNat ∧
      p.toNat + 88 + (specs[i]'index).dataLen.toNat < 2 ^ 64 ∧
      88 + (specs[i]'index).dataLen.toNat ≤ (specs[i]'index).stride.toNat := by
  have slot := layout.slotsValid i index
  simp only [ValidAccSlot, nondup, Bool.false_eq_true, ite_false] at slot
  have stride := accStride_bounds (specs[i]'index).dataLen slot.2.2.2.2.2.2.2.2
  have strideEq : (specs[i]'index).stride =
      ((specs[i]'index).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    simp [SerializedAccSpec.stride, nondup]
  rw [← strideEq] at stride
  have ptr := layout.accPtr_toNat (Nat.le_of_lt index)
  have total := accOffsetNat_add_stride_le_total index
  have noWrap := layout.noWrap
  have lower := layout.aboveAccLo
  dsimp only
  omega

private theorem immutable_outside {s : SvmState} {input : Ptr}
    {specs : List SerializedAccSpec} {ixLen : UInt64}
    (layout : ValidSerializedInput s input specs ixLen)
    {i j : Nat} (hi : i < specs.length) (hj : j < specs.length)
    (ni : (specs[i]'hi).isDup = false) (nj : (specs[j]'hj).isDup = false)
    (x : Ptr)
    (field : ((accPtr input specs i).toNat + 40 ≤ x.toNat ∧
        x.toNat < (accPtr input specs i).toNat + 72) ∨
      ((accPtr input specs i).toNat + 80 ≤ x.toNat ∧
        x.toNat < (accPtr input specs i).toNat + 88 + (specs[i]'hi).dataLen.toNat)) :
    ¬ inSpan (Transfer.lamportPtr (accPtr input specs j)) 8 x := by
  have gi := slot_geometry layout hi ni
  have gj := Withdrawal.lamport_geometry layout hj nj
  simp only [inSpan, gj.1, UInt64.reduceToNat]
  by_cases same : i = j
  · subst j; omega
  · have separate := layout.slots_disjoint hi hj same
    unfold spansDisjoint at separate
    omega

/-- The same immutable callee readback for any of the three accounts, including
a recipient that is itself another Vault. -/
theorem callee_fields_at {program : Pubkey} {caller cs post : SvmState}
    {mem : Ptr → UInt8} {inv : CpiInvocation} {authority vault recipient : CpiAccountInfo}
    (marshaled : marshalCpiCalleeState program mem inv = some cs)
    (resolved : resolveCpiInfos mem inv = some [authority, vault, recipient])
    (unique : ([authority, vault, recipient].map (cpiInfoKey mem)).Nodup)
    (run : withdraw ACC_MEM_LO (mkCalleeState caller cs) = .ok () post) (i : Fin 3) :
    let account := [authority, vault, recipient][i.val]'i.isLt
    let slot := accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) i.val
    memReadBytes post.mem (AccountView.ownerPtr slot) 32 = memReadBytes mem account.ownerPtr 32 ∧
      memReadBytes post.mem (slot + ABI.accDataLenOffset) 8 = u64ToLeBytes account.dataLen ∧
      (∀ off : Nat, off < account.dataLen.toNat →
        post.mem (AccountView.dataPtr slot + UInt64.ofNat off) =
          mem (account.dataPtr + UInt64.ofNat off)) := by
  let account := [authority, vault, recipient][i.val]'i.isLt
  have original := marshalCpiCalleeState_valid_input marshaled
  have layout : ValidSerializedInput (mkCalleeState caller cs) ACC_MEM_LO
      (cpiCalleeAccSpecs mem inv) inv.dataLen :=
    ⟨original.aboveAccLo, original.noWrap, original.lenLt64,
      original.numAccsEq, original.slotsValid, original.ixLenEq⟩
  have stack := (marshalCpiCalleeState_fields marshaled).2.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, frame⟩ := Withdrawal.successful layout
    (by change 448 < cs.stackSp.toNat; rw [stack]; decide)
    (by change cs.stackSp.toNat < ACC_MEM_LO.toNat; rw [stack]; decide)
    (by change cs.stackSp.toNat % 8 = 0; rw [stack]; decide) run
  have specs := InboundWriteback.specs_three resolved unique
  have vi : 1 < (cpiCalleeAccSpecs mem inv).length := by simp only [specs, List.length_cons, List.length_nil]; decide
  have ri : 2 < (cpiCalleeAccSpecs mem inv).length := by simp only [specs, List.length_cons, List.length_nil]; decide
  have vn : ((cpiCalleeAccSpecs mem inv)[1]'vi).isDup = false := by simp only [specs, List.getElem_cons_succ, List.getElem_cons_zero]; rfl
  have rn : ((cpiCalleeAccSpecs mem inv)[2]'ri).isDup = false := by simp only [specs, List.getElem_cons_succ, List.getElem_cons_zero]; rfl
  have ti : i.val < (cpiCalleeAccSpecs mem inv).length := by simpa only [specs, List.length_cons, List.length_nil] using i.isLt
  have actualSpec : (cpiCalleeAccSpecs mem inv)[i.val]'ti = cpiCalleeAccSpec mem inv account := by
    have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases cases with eq | eq | eq <;>
      simp only [specs, account, eq, List.getElem_cons_succ, List.getElem_cons_zero]
  have tn : ((cpiCalleeAccSpecs mem inv)[i.val]'ti).isDup = false := by rw [actualSpec]; rfl
  have vlen : ((cpiCalleeAccSpecs mem inv)[i.val]'ti).dataLen = account.dataLen := by rw [actualSpec]; rfl
  let slot := accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) i.val
  have geometry := slot_geometry layout ti tn
  rw [vlen] at geometry
  change ACC_MEM_LO.toNat ≤ slot.toNat ∧
    slot.toNat + 88 + account.dataLen.toNat < 2 ^ 64 ∧ _ at geometry
  have fields := InboundWriteback.slot_fields marshaled resolved unique i
  simp only [ValidAccSlot, cpiCalleeAccSpec, Bool.false_eq_true, ite_false] at fields
  have preserve (x : Ptr)
      (field : (slot.toNat + 40 ≤ x.toNat ∧ x.toNat < slot.toNat + 72) ∨
        (slot.toNat + 80 ≤ x.toNat ∧ x.toNat < slot.toNat + 88 + account.dataLen.toNat)) :
      post.mem x = cs.mem x := by
    have field' : ((accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) i.val).toNat + 40 ≤ x.toNat ∧
        x.toNat < (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) i.val).toNat + 72) ∨
      ((accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) i.val).toNat + 80 ≤ x.toNat ∧
        x.toNat < (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) i.val).toNat + 88 +
          ((cpiCalleeAccSpecs mem inv)[i.val]'ti).dataLen.toNat) := by simpa only [vlen] using field
    exact frame x (by omega) (immutable_outside layout ti vi tn vn x field')
      (immutable_outside layout ti ri tn rn x field')
  have ownerNat : (AccountView.ownerPtr slot).toNat = slot.toNat + 40 :=
    ownerPtr_toNat_of_lt (by omega)
  have lengthNat : (slot + ABI.accDataLenOffset).toNat = slot.toNat + 80 := by
    rw [u64_add_toNat_noWrap (by change slot.toNat + 80 < 2 ^ 64; omega)]
    rfl
  have dataNat : (AccountView.dataPtr slot).toNat = slot.toNat + 88 :=
    dataPtr_toNat_of_lt (by omega)
  have owner : readPubkey post (AccountView.ownerPtr slot) = readPubkey cs (AccountView.ownerPtr slot) := by
    apply readPubkey_eq_of_memEqRange
    · rw [ownerNat]; omega
    · intro x inside
      apply preserve
      left
      unfold inSpan at inside
      change (AccountView.ownerPtr slot).toNat ≤ x.toNat ∧
        x.toNat < (AccountView.ownerPtr slot).toNat + 32 at inside
      rw [ownerNat] at inside
      omega
  have length : post.readU64 (slot + ABI.accDataLenOffset) = cs.readU64 (slot + ABI.accDataLenOffset) := by
    apply readU64_eq_of_memEqRange
    · rw [lengthNat]; omega
    · intro x inside
      apply preserve
      right
      unfold inSpan at inside
      change (slot + ABI.accDataLenOffset).toNat ≤ x.toNat ∧
        x.toNat < (slot + ABI.accDataLenOffset).toNat + 8 at inside
      rw [lengthNat] at inside
      omega
  refine ⟨?_, ?_, ?_⟩
  · rw [memReadBytes_32_eq_pubkeyToBytes, owner,
      memReadBytes_32_eq_pubkeyToBytes_mem, fields.2.2.2.2.2.1]
  · rw [memReadBytes_8_eq_u64ToLeBytes]
    change u64ToLeBytes (post.readU64 _) = _
    rw [length, fields.2.2.2.2.2.2.2.1]
  · intro off inside
    change off < account.dataLen.toNat at inside
    have addr : (AccountView.dataPtr slot + UInt64.ofNat off).toNat = slot.toNat + 88 + off := by
      rw [u64_add_ofNat_toNat_noWrap (by rw [dataNat]; omega), dataNat]
    rw [preserve _ (Or.inr (by rw [addr]; omega))]
    exact marshalCpiCalleeState_data_byte marshaled resolved (k := i.val) (by simpa only [List.length_cons, List.length_nil] using i.isLt) tn inside

/-- The actual withdrawal preserves every callee Vault owner, length and data
byte. The serialization and transfer proofs supply all callee memory geometry. -/
theorem callee_fields {program : Pubkey} {caller cs post : SvmState}
    {mem : Ptr → UInt8} {inv : CpiInvocation} {authority vault recipient : CpiAccountInfo}
    (marshaled : marshalCpiCalleeState program mem inv = some cs)
    (resolved : resolveCpiInfos mem inv = some [authority, vault, recipient])
    (unique : ([authority, vault, recipient].map (cpiInfoKey mem)).Nodup)
    (run : withdraw ACC_MEM_LO (mkCalleeState caller cs) = .ok () post) :
    let slot := accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1
    memReadBytes post.mem (AccountView.ownerPtr slot) 32 = memReadBytes mem vault.ownerPtr 32 ∧
      memReadBytes post.mem (slot + ABI.accDataLenOffset) 8 = u64ToLeBytes vault.dataLen ∧
      (∀ off : Nat, off < vault.dataLen.toNat →
        post.mem (AccountView.dataPtr slot + UInt64.ofNat off) =
          mem (vault.dataPtr + UInt64.ofNat off)) := by
  exact callee_fields_at marshaled resolved unique run ⟨1, by decide⟩

end VaultV1.Proofs.InboundDataFrame
