import VaultV1.Proofs.CreateInitialization

open LeanSVM LeanSVM.Verify
namespace VaultV1.Proofs.Create

private def copiedFields (s : SvmState) (vault recipient keyA keyB keyC : AccountView) : SvmState :=
  let data := AccountView.dataPtr vault
  copied (copied (copied (copied (zero18State s data) (data + keyAOff) (AccountView.keyPtr keyA))
    (data + keyBOff) (AccountView.keyPtr keyB)) (data + keyCOff) (AccountView.keyPtr keyC))
    (data + ownerOff) (AccountView.keyPtr recipient)

private theorem copy_outside (s : SvmState) (data off source x : Ptr)
    (bound : data.toNat + 144 < 2 ^ 64) (fits : off.toNat + 32 ≤ 144)
    (outside : ¬ inSpan data 144 x) :
    (copied s (data + off) source).mem x = s.mem x := by
  have addr : (data + off).toNat = data.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  apply (WritesWithin.pubkeyCopy (data + off) source (by rw [addr]; omega)) s () _ (copy_run s _ _) x
  intro inside
  apply outside
  change (data + off).toNat ≤ x.toNat ∧ x.toNat < (data + off).toNat + 32 at inside
  change data.toNat ≤ x.toNat ∧ x.toNat < data.toNat + 144
  rw [addr] at inside
  omega

private theorem copy_high (s : SvmState) (data off source x : Ptr)
    (bound : data.toNat + 144 < 2 ^ 64) (fits : off.toNat + 32 ≤ 136)
    (high : data.toNat + 136 ≤ x.toNat) :
    (copied s (data + off) source).mem x = s.mem x := by
  have addr : (data + off).toNat = data.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  apply (WritesWithin.pubkeyCopy (data + off) source (by rw [addr]; omega)) s () _ (copy_run s _ _) x
  change ¬ ((data + off).toNat ≤ x.toNat ∧ x.toNat < (data + off).toNat + 32)
  rw [addr]
  omega

private theorem copies_frame (s : SvmState) (vault recipient keyA keyB keyC : AccountView) (x : Ptr)
    (bound : (AccountView.dataPtr vault).toNat + 144 < 2 ^ 64)
    (outside : ¬ inSpan (AccountView.dataPtr vault) 144 x) :
    (copiedFields s vault recipient keyA keyB keyC).mem x = s.mem x := by
  unfold copiedFields
  rw [copy_outside _ _ _ _ x bound (by decide) outside,
    copy_outside _ _ _ _ x bound (by decide) outside,
    copy_outside _ _ _ _ x bound (by decide) outside,
    copy_outside _ _ _ _ x bound (by decide) outside]
  apply (zero18_bytes s (AccountView.dataPtr vault) bound).2 x
  change ¬ ((AccountView.dataPtr vault).toNat ≤ x.toNat ∧
    x.toNat < (AccountView.dataPtr vault).toNat + 144) at outside
  omega

private theorem copies_tail_zero (s : SvmState) (vault recipient keyA keyB keyC : AccountView) (x : Ptr)
    (bound : (AccountView.dataPtr vault).toNat + 144 < 2 ^ 64)
    (high : (AccountView.dataPtr vault).toNat + 136 ≤ x.toNat)
    (upper : x.toNat < (AccountView.dataPtr vault).toNat + 144) :
    (copiedFields s vault recipient keyA keyB keyC).mem x = 0 := by
  unfold copiedFields
  rw [copy_high _ _ _ _ x bound (by decide) high,
    copy_high _ _ _ _ x bound (by decide) high,
    copy_high _ _ _ _ x bound (by decide) high,
    copy_high _ _ _ _ x bound (by decide) high]
  exact (zero18_bytes s (AccountView.dataPtr vault) bound).1 x (by omega) upper

/-- Final initialization writes affect only the exact 144-byte account data. -/
theorem initialized_frame (s : SvmState) (vault recipient keyA keyB keyC : AccountView)
    (bump x : Ptr) (bound : (AccountView.dataPtr vault).toNat + 144 < 2 ^ 64)
    (outside : ¬ inSpan (AccountView.dataPtr vault) 144 x) :
    (initializedState s vault recipient keyA keyB keyC bump).mem x = s.mem x := by
  let data := AccountView.dataPtr vault
  have dataBound : data.toNat + 144 < 2 ^ 64 := bound
  have bumpNat : (data + 136).toNat = data.toNat + 136 :=
    u64_add_toNat_noWrap (by change data.toNat + 136 < 2 ^ 64; omega)
  change (((copiedFields s vault recipient keyA keyB keyC).writeU8 (data + 136)
    ((copiedFields s vault recipient keyA keyB keyC).readU8 (bump + 0))).writeU64 (data + 0) magic).mem x = s.mem x
  simp only [UInt64.add_zero]
  rw [mem_writeU64_outside_span _ data x magic (by omega) (by
    intro inside; apply outside
    change data.toNat ≤ x.toNat ∧ x.toNat < data.toNat + 8 at inside
    change data.toNat ≤ x.toNat ∧ x.toNat < data.toNat + 144
    omega)]
  rw [mem_writeU8_ne _ (data + 136) x _ (by
    intro equal; subst x; apply outside
    change data.toNat ≤ (data + 136).toNat ∧ (data + 136).toNat < data.toNat + 144
    rw [bumpNat]; omega)]
  exact copies_frame s vault recipient keyA keyB keyC x bound outside

/-- The stored bump is exactly the supplied scratch byte; data clearing and key
copies cannot replace it when scratch is disjoint from account data. -/
theorem initialized_bump (s : SvmState) (vault recipient keyA keyB keyC : AccountView)
    (bump : Ptr) (bound : (AccountView.dataPtr vault).toNat + 144 < 2 ^ 64)
    (outside : ¬ inSpan (AccountView.dataPtr vault) 144 bump) :
    (initializedState s vault recipient keyA keyB keyC bump).readU8
      (AccountView.dataPtr vault + bumpOff) = s.readU8 bump := by
  let data := AccountView.dataPtr vault
  have dataBound : data.toNat + 144 < 2 ^ 64 := bound
  change (((copiedFields s vault recipient keyA keyB keyC).writeU8 (data + 136)
    ((copiedFields s vault recipient keyA keyB keyC).readU8 (bump + 0))).writeU64 (data + 0) magic).readU8 (data + 136) = s.readU8 bump
  rw [readU8_writeU64_field_disj _ data 136 0 _ (by decide)
    (by simp only [UInt64.reduceToNat]; omega) (by simp only [UInt64.reduceToNat]; omega), readU8_writeU8_same]
  simpa only [UInt64.add_zero, SvmState.readU8] using copies_frame s vault recipient keyA keyB keyC bump bound outside

/-- All seven padding bytes remain zero after the final bump and magic stores. -/
theorem initialized_padding (s : SvmState) (vault recipient keyA keyB keyC : AccountView)
    (bump x : Ptr) (bound : (AccountView.dataPtr vault).toNat + 144 < 2 ^ 64)
    (lower : (AccountView.dataPtr vault).toNat + 137 ≤ x.toNat)
    (upper : x.toNat < (AccountView.dataPtr vault).toNat + 144) :
    (initializedState s vault recipient keyA keyB keyC bump).mem x = 0 := by
  let data := AccountView.dataPtr vault
  have dataBound : data.toNat + 144 < 2 ^ 64 := bound
  have bumpNat : (data + 136).toNat = data.toNat + 136 :=
    u64_add_toNat_noWrap (by change data.toNat + 136 < 2 ^ 64; omega)
  change data.toNat + 137 ≤ x.toNat at lower
  change x.toNat < data.toNat + 144 at upper
  change (((copiedFields s vault recipient keyA keyB keyC).writeU8 (data + 136)
    ((copiedFields s vault recipient keyA keyB keyC).readU8 (bump + 0))).writeU64 (data + 0) magic).mem x = 0
  simp only [UInt64.add_zero]
  rw [mem_writeU64_outside_span _ data x magic (by omega)
    (by change ¬ (data.toNat ≤ x.toNat ∧ x.toNat < data.toNat + 8); omega),
    mem_writeU8_ne _ (data + 136) x _ (by intro equal; subst x; rw [bumpNat] at lower; omega)]
  exact copies_tail_zero s vault recipient keyA keyB keyC x bound (by change data.toNat + 136 ≤ x.toNat; omega) upper

end VaultV1.Proofs.Create
