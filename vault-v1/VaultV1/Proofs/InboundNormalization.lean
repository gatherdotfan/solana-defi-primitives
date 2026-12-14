import VaultV1.Proofs.InboundRuntime

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.InboundNormalization

/-- Actual withdrawal rejects duplicate aliases; distinctness is derived. -/
theorem withdrawal_distinct {program : Pubkey} {mem : Ptr → UInt8} {inv : CpiInvocation}
    {caller cs post : SvmState} {authority vault recipient : CpiAccountInfo}
    (marshaled : marshalCpiCalleeState program mem inv = some cs)
    (resolved : resolveCpiInfos mem inv = some [authority, vault, recipient])
    (run : withdraw ACC_MEM_LO (mkCalleeState caller cs) = .ok () post) :
    ([authority, vault, recipient].map (cpiInfoKey mem)).Nodup := by
  have original := marshalCpiCalleeState_valid_input marshaled
  have layout : ValidSerializedInput (mkCalleeState caller cs) ACC_MEM_LO
      (cpiCalleeAccSpecs mem inv) inv.dataLen :=
    ⟨original.aboveAccLo, original.noWrap, original.lenLt64,
      original.numAccsEq, original.slotsValid, original.ixLenEq⟩
  have stack := (marshalCpiCalleeState_fields marshaled).2.2.1
  obtain ⟨count, _, _, conditions, _⟩ := Withdrawal.successful layout
    (by change 448 < cs.stackSp.toNat; rw [stack]; decide)
    (by change cs.stackSp.toNat < ACC_MEM_LO.toNat; rw [stack]; decide)
    (by change cs.stackSp.toNat % 8 = 0; rw [stack]; decide) run
  obtain ⟨_, vMarker, rMarker, _⟩ := conditions
  have nd (i : Nat) (index : i < (cpiCalleeAccSpecs mem inv).length)
      (marker : cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) i) = ABI.nonDupMarker) :
      ((cpiCalleeAccSpecs mem inv)[i]'index).isDup = false := by
    have slot := original.slotsValid i index
    cases flag : ((cpiCalleeAccSpecs mem inv)[i]'index).isDup
    · rfl
    · simp only [ValidAccSlot, flag, ite_true] at slot
      exact False.elim (slot.2 (slot.1.symm.trans marker))
  have v := nd 1 (by rw [count]; decide) vMarker
  have r := nd 2 (by rw [count]; decide) rMarker
  have va : cpiInfoKey mem vault ≠ cpiInfoKey mem authority := by
    intro equal
    simp [cpiCalleeAccSpecs, resolved, cpiCalleeAccSpecsOf, cpiCalleeAccSpecsAux,
      findKeyIdx, equal] at v
  have ra : cpiInfoKey mem recipient ≠ cpiInfoKey mem authority := by
    intro equal
    simp [cpiCalleeAccSpecs, resolved, cpiCalleeAccSpecsOf, cpiCalleeAccSpecsAux,
      findKeyIdx, equal] at r
  have rv : cpiInfoKey mem recipient ≠ cpiInfoKey mem vault := by
    intro equal
    simp [cpiCalleeAccSpecs, resolved, cpiCalleeAccSpecsOf, cpiCalleeAccSpecsAux,
      findKeyIdx, equal, Ne.symm va] at r
  simp [List.nodup_cons, Ne.symm va, Ne.symm ra, Ne.symm rv]

/-- Every successful callee withdrawal resolves exactly three distinct accounts. -/
theorem withdrawal_shape {program : Pubkey} {mem : Ptr → UInt8} {inv : CpiInvocation}
    {caller cs post : SvmState}
    (marshaled : marshalCpiCalleeState program mem inv = some cs)
    (run : withdraw ACC_MEM_LO (mkCalleeState caller cs) = .ok () post) :
    ∃ authority vault recipient, resolveCpiInfos mem inv = some [authority, vault, recipient] ∧
      ([authority, vault, recipient].map (cpiInfoKey mem)).Nodup := by
  have original := marshalCpiCalleeState_valid_input marshaled
  have layout : ValidSerializedInput (mkCalleeState caller cs) ACC_MEM_LO
      (cpiCalleeAccSpecs mem inv) inv.dataLen :=
    ⟨original.aboveAccLo, original.noWrap, original.lenLt64,
      original.numAccsEq, original.slotsValid, original.ixLenEq⟩
  have stack := (marshalCpiCalleeState_fields marshaled).2.2.1
  obtain ⟨count, _⟩ := Withdrawal.successful layout
    (by change 448 < cs.stackSp.toNat; rw [stack]; decide)
    (by change cs.stackSp.toNat < ACC_MEM_LO.toNat; rw [stack]; decide)
    (by change cs.stackSp.toNat % 8 = 0; rw [stack]; decide) run
  cases resolved : resolveCpiInfos mem inv with
  | none => simp [cpiCalleeAccSpecs, resolved] at count
  | some accounts =>
    rw [cpiCalleeAccSpecs_length resolved] at count
    cases accounts with
    | nil => cases count
    | cons authority rest =>
      cases rest with
      | nil => cases count
      | cons vault rest =>
        cases rest with
        | nil => cases count
        | cons recipient tail =>
          have empty : tail = [] := by
            cases tail with
            | nil => rfl
            | cons x xs => simp only [List.length_cons] at count; omega
          subst tail
          exact ⟨authority, vault, recipient, rfl, withdrawal_distinct marshaled resolved run⟩

end VaultV1.Proofs.InboundNormalization
