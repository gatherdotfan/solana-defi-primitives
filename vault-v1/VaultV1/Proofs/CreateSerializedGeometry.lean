import VaultV1.Proofs.CreateAllocateBase
import LeanSVM.Verify.TypedAccounts

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.Create

/-- Initializer's region in the actual 448-byte public-entry workspace. -/
def serializedInitializerBuffer : Ptr := STACK_MEM_HI - workspaceSize + initWorkspaceOff

private theorem list_find?_unique_ext {α : Type} (l : List α) (f : α → Bool) (a : α)
    (ha : a ∈ l) (hfa : f a = true) (huniq : ∀ x ∈ l, f x = true → x = a) :
    l.find? f = some a := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.find?]
    cases hx : f x with
    | true =>
      have heq := huniq x List.mem_cons_self hx
      rw [heq]
    | false =>
      have ha' : a ∈ xs := by
        rcases List.mem_cons.mp ha with rfl | hmem
        · rw [hfa] at hx
          cases hx
        · exact hmem
      exact ih ha' fun y hy hfy => huniq y (List.mem_cons_of_mem x hy) hfy

section Serialized
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {program : Pubkey}
  (b : TxSlotBundle c metas signers ix program 8)
  (nondup : ∀ i, b.nonDup i = true)

include nondup

/-- Every nonduplicate serialized slot includes its 10 KiB realloc allowance. -/
theorem serialized_slot_bounds (i : Fin 8) :
    ACC_MEM_LO.toNat ≤ (b.slotPtr i.val).toNat ∧
      (b.slotPtr i.val).toNat + 320 < 2 ^ 64 := by
  have info := b.slot_info (nondup i)
  have high := info.2.1
  change (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size + 10240 < 2 ^ 64 at high
  exact ⟨info.1, by omega⟩

/-- Ordered serialization puts every later distinct slot beyond the first
vault's complete 144-byte post-allocation image. -/
theorem serialized_later_slot (i : Fin 8) (later : 0 < i.val) :
    (b.slotPtr 0).toNat + 232 ≤ (b.slotPtr i.val).toNat := by
  have disjoint := serializeTx_nonDup_disj_slots c metas signers ix program b.hB
    (i := 0) (j := i.val) (by have := b.hLen; omega) (by have := b.hLen; omega)
    (by omega) (b.hNonDup ⟨0, by decide⟩ (nondup ⟨0, by decide⟩)) (b.hNonDup i (nondup i))
  have positions : (b.slotPtr 0).toNat ≤ (b.slotPtr i.val).toNat := by
    change (accPtr ACC_MEM_LO b.specs 0).toNat ≤ (accPtr ACC_MEM_LO b.specs i.val).toNat
    rw [b.validInput.accPtr_toNat (by unfold TxSlotBundle.specs; rw [txAccSpecs_length]; omega),
      b.validInput.accPtr_toNat (by unfold TxSlotBundle.specs; rw [txAccSpecs_length]; have := b.hLen; omega)]
    have order := accOffsetNat_mono (accs := b.specs) (i := 0) (j := i.val) (by omega)
      (by unfold TxSlotBundle.specs; rw [txAccSpecs_length]; have := b.hLen; omega)
    omega
  change (b.slotPtr 0).toNat + 88 + (b.acct ⟨0, by decide⟩).data.size + 10240 ≤ (b.slotPtr i.val).toNat ∨
    (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size + 10240 ≤ (b.slotPtr 0).toNat at disjoint
  omega

/-- Initializer geometry follows from the actual serializer and fixed creation
slot order (vault 0, recipient 1, System 6), rather than successful CPI output. -/
theorem serialized_initializer_geometry :
    InitializerGeometry serializedInitializerBuffer (b.slotPtr 0) (b.slotPtr 1)
      (b.slotPtr 6) b.progIdPtr := by
  have v := serialized_slot_bounds b nondup ⟨0, by decide⟩
  have r := serialized_slot_bounds b nondup ⟨1, by decide⟩
  have y := serialized_slot_bounds b nondup ⟨6, by decide⟩
  have rAfter := serialized_later_slot b nondup ⟨1, by decide⟩ (by decide)
  have yAfter := serialized_later_slot b nondup ⟨6, by decide⟩ (by decide)
  dsimp only at v r y rAfter yAfter
  have prog := b.disj_progId (nondup ⟨0, by decide⟩)
  change (b.slotPtr 0).toNat + 88 + (b.acct ⟨0, by decide⟩).data.size + 10240 ≤ b.progIdPtr.toNat ∧
    b.progIdPtr.toNat + 32 < 2 ^ 64 at prog
  have r8 : (AccountView.keyPtr (b.slotPtr 1)).toNat = (b.slotPtr 1).toNat + 8 :=
    u64_add_toNat_noWrap (by change (b.slotPtr 1).toNat + 8 < 2 ^ 64; omega)
  have y8 : (AccountView.keyPtr (b.slotPtr 6)).toNat = (b.slotPtr 6).toNat + 8 :=
    u64_add_toNat_noWrap (by change (b.slotPtr 6).toNat + 8 < 2 ^ 64; omega)
  refine {
    nonzero := by decide
    aligned := by decide
    scratchBelow := by decide
    vaultAbove := v.1
    vaultBound := by omega
    recipientAbove := ?_
    recipientBound := ?_
    recipientAfterVault := ?_
    systemAbove := ?_
    systemBound := ?_
    systemAfterVault := ?_
    programAbove := by omega
    programBound := by omega
    programAfterVault := by omega }
  all_goals first | rw [r8]; omega | rw [y8]; omega

/-- The runtime baseline bounds are consequences of serialized account lengths. -/
theorem serialized_baseline_slot (i : Fin 8) :
    BaselineSlotGeometry b.sPre.mem (b.slotPtr i.val) := by
  have info := b.slot_info (nondup i)
  have length := info.2.2.2.2.2.2.1
  have bound := info.2.1
  change (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size + 10240 < 2 ^ 64 at bound
  refine ⟨info.1, ?_⟩
  change (b.slotPtr i.val).toNat + 88 + (b.sPre.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat < 2 ^ 64
  rw [length, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  omega

/-- A runtime baseline table consisting of these authentic serialized slots
inherits their geometry. The table may retain any caller writability bits. -/
theorem serialized_baseline_geometry (slots : List (Ptr × Bool))
    (authentic : ∀ slot, slot ∈ slots → ∃ i : Fin 8, slot.1 = b.slotPtr i.val) :
    ∀ slot, slot ∈ slots → BaselineSlotGeometry b.sPre.mem slot.1 := by
  intro slot member
  obtain ⟨i, eq⟩ := authentic slot member
  rw [eq]
  exact serialized_baseline_slot b nondup i

/-- No baseline slot aliases the new vault data: a slot is the first vault or
starts after all of its 144 data bytes. -/
theorem serialized_baseline_order (slots : List (Ptr × Bool))
    (authentic : ∀ slot, slot ∈ slots → ∃ i : Fin 8, slot.1 = b.slotPtr i.val) :
    ∀ slot, slot ∈ slots → slot.1 = b.slotPtr 0 ∨ (b.slotPtr 0).toNat + 232 ≤ slot.1.toNat := by
  intro slot member
  obtain ⟨i, eq⟩ := authentic slot member
  by_cases zero : i.val = 0
  · left; rw [eq, zero]
  · right; rw [eq]; exact serialized_later_slot b nondup i (by omega)

/-- The authoritative caller privilege entry comes from transaction metadata,
including signature membership; mutable account-info flags are irrelevant. -/
theorem serialized_caller_slot (i : Fin 8) :
    b.sPre.callerSlotPrivileges (b.slotPtr i.val + ABI.accLamportsOffset) =
      some (decide (b.key i ∈ signers), metaIsWritable metas (b.key i)) :=
by
  have hnd := nondup i
  have hi : i.val < metas.length := Nat.lt_of_lt_of_le i.isLt b.hLen
  have hi' : i.val < (txAccSpecs c metas signers).length := by
    rw [txAccSpecs_length]
    exact hi
  have hv := serializeTx_valid_input_of_bounds c metas signers ix program b.hB
  have hStridePos : ∀ (m : Nat) (hm : m < (txAccSpecs c metas signers).length),
      0 < ((txAccSpecs c metas signers)[m]'hm).stride.toNat := by
    intro m hm
    cases hd : ((txAccSpecs c metas signers)[m]'hm).isDup
    · have hS := hv.slotsValid m hm
      unfold ValidAccSlot at hS
      simp only [hd, Bool.false_eq_true, ↓reduceIte] at hS
      have hBnd := accStride_bounds ((txAccSpecs c metas signers)[m]'hm).dataLen hS.2.2.2.2.2.2.2.2
      have hStr : ((txAccSpecs c metas signers)[m]'hm).stride =
          (((txAccSpecs c metas signers)[m]'hm).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
        simp [SerializedAccSpec.stride, hd]
      rw [hStr]
      omega
    · have hStr : ((txAccSpecs c metas signers)[m]'hm).stride = 8 := by
        simp [SerializedAccSpec.stride, hd]
      rw [hStr]
      decide
  have hFind : (List.range (txAccSpecs c metas signers).length).find?
      (fun j => (b.slotPtr i.val + ABI.accLamportsOffset) ==
        accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accLamportsOffset) = some i.val := by
    refine list_find?_unique_ext _ _ i.val (List.mem_range.mpr hi') (beq_self_eq_true _) ?_
    intro x hx hfx
    have hx' : x < (txAccSpecs c metas signers).length := List.mem_range.mp hx
    have hEq := beq_iff_eq.mp hfx
    by_cases hne : x = i.val
    · exact hne
    · exfalso
      have hSub := congrArg (fun a => a - ABI.accLamportsOffset) hEq
      rw [UInt64.add_sub_cancel, UInt64.add_sub_cancel] at hSub
      have hDisj := hv.slots_disjoint hi' hx' (fun h => hne h.symm)
      change spansDisjoint (b.slotPtr i.val) ((txAccSpecs c metas signers)[i.val]'hi').stride
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) x)
        ((txAccSpecs c metas signers)[x]'hx').stride at hDisj
      rw [← hSub] at hDisj
      unfold spansDisjoint at hDisj
      have hPosI := hStridePos i.val hi'
      have hPosX := hStridePos x hx'
      omega
  have hNdSpec := b.hNonDup i hnd
  have hFlds := txAccSpecs_nonDup_fields c metas signers hi hNdSpec
  have hSpec : (txAccSpecs c metas signers)[i.val]? = some ((txAccSpecs c metas signers)[i.val]'hi') :=
    List.getElem?_eq_getElem hi'
  have hSigB : (((txAccSpecs c metas signers)[i.val]'hi').isSigner != 0) =
      decide (b.key i ∈ signers) := by
    dsimp only [TxSlotBundle.key, TxSlotBundle.accMeta]
    rw [hFlds.2.2.2.1]
    cases hc0 : signers.contains (metas[i.val]'hi).key
    · have hm : (metas[i.val]'hi).key ∉ signers := fun h => by
        have ht := List.contains_iff_mem.mpr h
        rw [hc0] at ht
        cases ht
      simp [hm]
    · have hm : (metas[i.val]'hi).key ∈ signers := List.contains_iff_mem.mp hc0
      simp [hm]
  have hWrtB : (((txAccSpecs c metas signers)[i.val]'hi').isWritable != 0) =
      metaIsWritable metas (b.key i) := by
    dsimp only [TxSlotBundle.key, TxSlotBundle.accMeta]
    rw [hFlds.2.2.2.2.1]
    cases metaIsWritable metas (metas[i.val]'hi).key
    · decide
    · decide
  have hI := b.slot_info hnd
  have hLo := hI.1
  have hNW := hI.2.1
  have hLam : (b.slotPtr i.val + ABI.accLamportsOffset).toNat = (b.slotPtr i.val).toNat + 72 := by
    rw [u64_add_toNat_noWrap (by
      change _ + 72 < 2 ^ 64
      omega)]
    rfl
  have hNZ : (b.slotPtr i.val + ABI.accLamportsOffset == 0) = false := by
    apply beq_false_of_ne
    intro eq
    have z := congrArg UInt64.toNat eq
    rw [hLam] at z
    change _ + 72 = 0 at z
    omega
  dsimp only [TxSlotBundle.sPre, serializeTx, TxSlotBundle.slotPtr, TxSlotBundle.specs,
    pinCpiCallerSlots] at hFind hNZ ⊢
  simp only [hNZ, Bool.false_eq_true, ↓reduceIte]
  rw [hFind]
  simp only [Option.bind_some, hSpec, hNdSpec, Bool.false_eq_true, ↓reduceIte, hSigB, hWrtB]


/-- The caller's writable vault permission is derived from authentic
transaction metadata at the first serialized slot. -/
theorem serialized_writable_vault
    (writable : metaIsWritable metas (b.key ⟨0, by decide⟩) = true) :
    b.sPre.callerSlotPrivileges (b.slotPtr 0 + ABI.accLamportsOffset) =
      some (decide (b.key ⟨0, by decide⟩ ∈ signers), true) := by
  have actual := serialized_caller_slot b nondup ⟨0, by decide⟩
  simpa only [writable] using actual

omit nondup

/-- Runtime program identity agrees with the serialized original program key. -/
theorem serialized_program_identity :
    b.sPre.readBytes b.progIdPtr 32 = b.sPre.callerProgramId := by
  have key := b.lift_progId
  have bytes := congrArg pubkeyToBytes key
  rw [← memReadBytes_32_eq_pubkeyToBytes] at bytes
  exact bytes

/-- The SDK serializer resets all transaction bookkeeping. In particular its
baseline is absent; the separate baseline geometry theorem also supports a
runtime-installed authentic table without assuming its validation succeeds. -/
theorem serialized_runtime :
    b.sPre.cpiHandler = defaultCpiHandler ∧ b.sPre.txDataAllocated = 0 ∧
    b.sPre.stackSp = STACK_MEM_HI ∧ b.sPre.callerProgramId = pubkeyToBytes program ∧
    b.sPre.cpiBaselineMem = none ∧ b.sPre.cpiBaselineSlots = [] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- An installed snapshot of the actual initial serialization is consistent on
all addresses. This does not assert that serializeTx installs such a baseline;
its default absence is stated separately above. -/
theorem serialized_installed_baseline_consistent (initial : SvmState)
    (memory : initial.mem = b.sPre.mem)
    (snapshot : initial.cpiBaselineMem = some b.sPre.mem) :
    ∀ baseline, initial.cpiBaselineMem = some baseline →
      ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → initial.mem x = baseline x := by
  intro baseline installed x _
  have equal := Option.some.inj (snapshot.symm.trans installed)
  rw [memory, ← equal]

end Serialized
end VaultV1.Proofs.Create
