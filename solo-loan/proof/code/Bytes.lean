import Solana
/-!
# The bytes: exact results of the loops in `logic.rs`

Every write to the 129 bytes is a `splice`; every read is a `bytes`. `bytes_out` and `bytes_in` say what a read finds after a write.
-/
open Aeneas Aeneas.Std Result loan_core

namespace Code

/-! ## Lists -/

theorem set_get (l : List U8) (j t : Nat) (x : U8) (hj : j < l.length) :
    (l.set j x)[t]! = if t = j then x else l[t]! := by
  rw [List.getElem!_eq_getElem?_getD]
  by_cases h : t = j
  · subst h; rw [List.getElem?_set_self hj, ite_eq_left rfl]; rfl
  · rw [List.getElem?_set_ne (Ne.symm h), ite_eq_right h, List.getElem!_eq_getElem?_getD]

/-- Two lists of one length that agree everywhere are equal. -/
theorem ext_get {a b : List U8} (hl : a.length = b.length) (h : ∀ t < a.length, a[t]! = b[t]!) : a = b := by
  apply List.ext_getElem hl
  intro t h1 h2
  have := h t h1
  rwa [getElem!_pos a t h1, getElem!_pos b t h2] at this

/-- `s` with `b` written over it from place `j` on. -/
def splice (s : List U8) (j : Nat) (b : List U8) : List U8 := s.take j ++ b ++ s.drop (j + b.length)

theorem splice_len {s b : List U8} {j : Nat} (h : j + b.length ≤ s.length) : (splice s j b).length = s.length := by
  simp [splice]; omega

theorem splice_get {s b : List U8} {j : Nat} (h : j + b.length ≤ s.length) (t : Nat) :
    (splice s j b)[t]! = if j ≤ t ∧ t < j + b.length then b[t - j]! else s[t]! := by
  simp only [splice, List.getElem!_eq_getElem?_getD, List.getElem?_append, List.length_append, List.length_take,
    List.getElem?_take, List.getElem?_drop]
  split_ifs <;> first | rfl | (exfalso; omega) | (congr 2; omega)

theorem bytes_len {s : List U8} {i n : Nat} (h : i + n ≤ s.length) : (bytes s i n).length = n := by
  simp [bytes]; omega

theorem bytes_get {s : List U8} {i n t : Nat} (h : t < n) : (bytes s i n)[t]! = s[i + t]! := by
  simp [bytes, List.getElem!_eq_getElem?_getD, h]

/-- A read next to a write finds the old bytes. -/
theorem bytes_out {s b : List U8} {i j n : Nat} (h : j + b.length ≤ s.length) (hi : i + n ≤ s.length)
    (ho : i + n ≤ j ∨ j + b.length ≤ i) : bytes (splice s j b) i n = bytes s i n := by
  apply ext_get
  · rw [bytes_len (by rw [splice_len h]; exact hi), bytes_len hi]
  · intro t ht; rw [bytes_len (by rw [splice_len h]; exact hi)] at ht
    rw [bytes_get ht, bytes_get ht, splice_get h, ite_eq_right (by omega)]

/-- A read inside a write finds the new bytes. -/
theorem bytes_in {s b : List U8} {i j n : Nat} (h : j + b.length ≤ s.length) (h1 : j ≤ i) (h2 : i + n ≤ j + b.length) :
    bytes (splice s j b) i n = bytes b (i - j) n := by
  apply ext_get
  · rw [bytes_len (by rw [splice_len h]; omega), bytes_len (by omega)]
  · intro t ht; rw [bytes_len (by rw [splice_len h]; omega)] at ht
    rw [bytes_get ht, bytes_get ht, splice_get h, ite_eq_left (by omega)]; congr 1; omega

theorem bytes_bytes {s : List U8} {i j n m : Nat} (h : j + m ≤ n) : bytes (bytes s i n) j m = bytes s (i + j) m := by
  simp only [bytes, List.drop_take, List.take_take, List.drop_drop]; congr 1; omega

theorem bytes_all {s : List U8} : bytes s 0 s.length = s := by simp [bytes]

/-! ## Numbers -/

theorem le_append (a : List U8) (x : U8) : le (a ++ [x]) = le a + 256 ^ a.length * x.val := by
  induction a with
  | nil => simp [le]
  | cons b bs ih => simp only [List.cons_append, le, ih, List.length_cons, pow_succ]; ring

theorem le_lt (a : List U8) : le a < 256 ^ a.length := by
  induction a with
  | nil => simp [le]
  | cons b bs ih => simp only [le, List.length_cons, pow_succ]
                    have : b.val < 256 := by scalar_tac
                    omega

theorem le_inj : ∀ {a b : List U8}, a.length = b.length → le a = le b → a = b
  | [], [], _, _ => rfl
  | x :: a, y :: b, hl, h => by
    simp only [le] at h
    have hx : x.val < 256 := by scalar_tac
    have hy : y.val < 256 := by scalar_tac
    have h1 : x = y := UScalar.eq_of_val_eq (by omega)
    subst h1
    rw [le_inj (a := a) (b := b) (by simpa using hl) (by omega)]

/-- The number `x` as `n` bytes. -/
def toBytes : Nat → Nat → List U8
  | 0, _ => []
  | n + 1, x => UScalar.ofNatCore (x % 256) (by simp; omega) :: toBytes n (x / 256)

@[simp] theorem toBytes_len (n x : Nat) : (toBytes n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [toBytes, ih]

theorem le_toBytes : ∀ (n x : Nat), x < 256 ^ n → le (toBytes n x) = x
  | 0, x, h => by simp at h; subst h; rfl
  | n + 1, x, h => by
    simp only [toBytes, le]
    rw [le_toBytes n (x / 256) (by rw [pow_succ] at h; omega)]
    simp; omega

theorem toBytes_le (a : List U8) : toBytes a.length (le a) = a :=
  le_inj (by simp) (le_toBytes _ _ (le_lt a))

theorem toBytes_get : ∀ (n x t : Nat), t < n → ((toBytes n x)[t]!).val = x / 256 ^ t % 256
  | n + 1, x, 0, _ => by simp [toBytes]
  | n + 1, x, t + 1, h => by
    have := toBytes_get n (x / 256) t (by omega)
    simp only [toBytes, List.getElem!_cons_succ]
    rw [this, Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm]

theorem number_lt {s : List U8} {i n : Nat} : number s i n < 256 ^ n := by
  refine lt_of_lt_of_le (le_lt _) (Nat.pow_le_pow_right (by omega) (by simp [bytes]))

theorem number_one {s : List U8} {i : Nat} (h : i < s.length) : number s i 1 = (s[i]!).val := by
  have : bytes s i 1 = [s[i]!] := by
    apply ext_get
    · rw [bytes_len (by omega)]; rfl
    · intro t ht; rw [bytes_len (by omega)] at ht
      rw [bytes_get ht]; have : t = 0 := by omega
      subst this; simp
  rw [number, this]; simp [le]

/-- A single byte that is written. -/
theorem set_splice {s : List U8} {i : Nat} (x : U8) (h : i < s.length) : s.set i x = splice s i [x] := by
  apply ext_get
  · rw [splice_len (by simpa using h)]; simp
  · intro t _; rw [set_get _ _ _ _ h, splice_get (by simpa using h)]
    by_cases e : t = i
    · subst e; simp
    · rw [ite_eq_right e, ite_eq_right (by simp; omega)]

/-! ## The loops of `logic.rs` -/

theorem ok_bind {α β : Type} (x : α) (f : α → Result β) : (do let y ← ok x; f y) = f x := by simp

theorem st_len (st : Array U8 129#usize) : st.val.length = 129 := by simp

theorem or_shl (acc x k : Nat) (h : acc < 2 ^ k) : acc ||| (x <<< k) = acc + 2 ^ k * x := by
  rw [Nat.or_comm, Nat.shiftLeft_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt h, Nat.add_comm]

/-- `num` reads the `n`-byte number at `i`. -/
theorem num_spec (v : Slice U8) (i n : Usize) (h : i.val + n.val ≤ v.val.length) (hn : n.val ≤ 8) :
    logic.num v i n ⦃ r => r.val = number v.val i.val n.val ⦄ := by
  have h : i.val + n.val ≤ v.length := h
  unfold logic.num logic.num_loop
  apply loop.spec_decr_nat (fun (x : U64 × Usize) => n.val - x.2.val)
    (fun x => x.2.val ≤ n.val ∧ x.1.val = le ((v.val.drop i.val).take x.2.val))
  · rintro ⟨x0, j0⟩ ⟨hj, hx⟩
    unfold logic.num_loop.body
    simp only at hj hx
    have hl : ((v.val.drop i.val).take j0.val).length = j0.val := by simp [Slice.length] at h ⊢; omega
    have hlt : le ((v.val.drop i.val).take j0.val) < 2 ^ (8 * j0.val) := by
      have := le_lt ((v.val.drop i.val).take j0.val); rw [hl] at this; rwa [Nat.pow_mul]
    step*
    · have hb : i2.val < 256 := by scalar_tac
      have hj7 : j0.val ≤ 7 := by scalar_tac
      have hs : i2.val * 2 ^ (8 * j0.val) < 2 ^ 64 := by
        calc _ < 256 * 2 ^ (8 * j0.val) := by apply Nat.mul_lt_mul_of_pos_right hb; positivity
          _ ≤ 256 * 2 ^ (8 * 7) := by apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_right <;> omega
          _ = 2 ^ 64 := by norm_num
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      have hv : i3.val = i2.val := by rw [i3_post]; simp
      have hd : (v.val.drop i.val)[j0.val]? = some i2 := by
        rw [List.getElem?_drop, i2_post, List.getElem?_eq_getElem (by scalar_tac)]; simp only [i1_post]
      rw [x1_post, UScalar.val_or, i5_post, hv, i4_post, U64.size_eq, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by simpa using hs),
        ← Nat.shiftLeft_eq, or_shl _ _ _ (by rw [hx]; exact hlt), j1_post, List.take_add_one, hd, hx]
      simp only [Option.toList_some, le_append, hl]
      rw [Nat.pow_mul]
    · have e : j0.val = n.val := by scalar_tac
      rw [hx, e]; rfl
  · simp [le]

/-- `put` writes a number as 8 bytes at `i`. -/
theorem put_spec (st : Array U8 129#usize) (i : Usize) (x : U64) (h : i.val + 8 ≤ 129) :
    logic.put st i x ⦃ r => r.val = splice st.val i.val (toBytes 8 x.val) ⦄ := by
  unfold logic.put logic.put_loop
  apply WP.spec_mono (P₀ := fun r => ∀ t, r.val[t]! = if i.val ≤ t ∧ t < i.val + 8 then (toBytes 8 x.val)[t - i.val]! else st.val[t]!)
  · apply loop.spec_decr_nat (fun (y : Array U8 129#usize × Usize) => 8 - y.2.val)
      (fun y => y.2.val ≤ 8 ∧ ∀ t, y.1.val[t]! = if i.val ≤ t ∧ t < i.val + y.2.val then (toBytes 8 x.val)[t - i.val]! else st.val[t]!)
    · rintro ⟨s1, jj⟩ ⟨hjj, hs1⟩
      unfold logic.put_loop.body
      simp only at hjj hs1
      step*
      · refine ⟨by scalar_tac, fun t => ?_, by scalar_tac⟩
        have h0 : i4 = (toBytes 8 x.val)[jj.val]! := by
          apply UScalar.eq_of_val_eq
          rw [toBytes_get _ _ _ (by scalar_tac), i4_post, UScalar.cast_val_eq, i2_post, Nat.shiftRight_eq_div_pow, i1_post, Nat.pow_mul]
          simp
        rw [a_post, Array.set_val_eq, set_get _ _ _ _ (by scalar_tac), h0, hs1 t]
        have e1 : t = i3.val ↔ t = i.val + jj.val := by rw [i3_post]
        have e2 : j1.val = jj.val + 1 := j1_post
        by_cases e : t = i.val + jj.val
        · subst e; rw [ite_eq_left (e1.mpr rfl), ite_eq_left (by omega)]; congr 1; omega
        · rw [ite_eq_right (fun g => e (e1.mp g))]
          split_ifs <;> first | rfl | omega
      · intro t; rw [hs1 t]; split_ifs <;> first | rfl | scalar_tac
    · simp
  · intro r hr
    have hl : i.val + (toBytes 8 x.val).length ≤ st.val.length := by rw [toBytes_len, st_len]; exact h
    apply ext_get
    · rw [splice_len hl]; simp
    · intro t _; rw [hr t, splice_get hl, toBytes_len]

/-- `key` reads the 32 bytes at `i`. -/
theorem key_spec (st : Array U8 129#usize) (i : Usize) (h : i.val + 32 ≤ 129) :
    logic.key st i ⦃ k => k.val = bytes st.val i.val 32 ⦄ := by
  unfold logic.key logic.key_loop
  apply WP.spec_mono (P₀ := fun r => ∀ t < 32, r.val[t]! = st.val[i.val + t]!)
  · apply loop.spec_decr_nat (fun (x : Array U8 32#usize × Usize) => 32 - x.2.val)
      (fun x => x.2.val ≤ 32 ∧ ∀ t < x.2.val, x.1.val[t]! = st.val[i.val + t]!)
    · rintro ⟨k1, j1⟩ ⟨hj1, hk1⟩
      unfold logic.key_loop.body
      simp only at hj1 hk1
      step*
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro t ht
      rw [a_post, Array.set_val_eq, set_get _ _ _ _ (by scalar_tac)]
      split_ifs with e
      · subst e
        rw [i2_post, getElem!_pos st.val _ (by scalar_tac)]
        simp only [i1_post]
      · exact hk1 t (by scalar_tac)
    · simp
  · intro r hr
    apply ext_get
    · rw [bytes_len (by rw [st_len]; exact h)]; simp
    · intro t ht
      have ht : t < 32 := by simpa using ht
      rw [hr t ht, bytes_get ht]

/-- `copy` writes `n` bytes of `v` from `i` over the state at `at`. -/
theorem copy_spec (st : Array U8 129#usize) (at' : Usize) (v : Slice U8) (i n : Usize) (h1 : at'.val + n.val ≤ 129)
    (h2 : i.val + n.val ≤ v.val.length) :
    logic.copy st at' v i n ⦃ r => r.val = splice st.val at'.val (bytes v.val i.val n.val) ⦄ := by
  have h2' : i.val + n.val ≤ v.length := h2
  unfold logic.copy logic.copy_loop
  apply WP.spec_mono (P₀ := fun r => ∀ t, r.val[t]! = if at'.val ≤ t ∧ t < at'.val + n.val then v.val[i.val + (t - at'.val)]! else st.val[t]!)
  · apply loop.spec_decr_nat (fun (y : Array U8 129#usize × Usize) => n.val - y.2.val)
      (fun y => y.2.val ≤ n.val ∧ ∀ t, y.1.val[t]! = if at'.val ≤ t ∧ t < at'.val + y.2.val then v.val[i.val + (t - at'.val)]! else st.val[t]!)
    · rintro ⟨s1, jj⟩ ⟨hjj, hs1⟩
      unfold logic.copy_loop.body
      simp only at hjj hs1
      step*
      · refine ⟨by scalar_tac, fun t => ?_, by scalar_tac⟩
        rw [a_post, Array.set_val_eq, set_get _ _ _ _ (by scalar_tac), hs1 t]
        have e1 : t = i3.val ↔ t = at'.val + jj.val := by rw [i3_post]
        have e2 : j1.val = jj.val + 1 := j1_post
        by_cases e : t = at'.val + jj.val
        · subst e; rw [ite_eq_left (e1.mpr rfl), ite_eq_left (by omega), i2_post, getElem!_pos v.val _ (by scalar_tac)]
          simp only [i1_post, Nat.add_sub_cancel_left]
        · rw [ite_eq_right (fun g => e (e1.mp g))]
          split_ifs <;> first | rfl | omega
      · intro t; rw [hs1 t]; split_ifs <;> first | rfl | scalar_tac
    · simp
  · intro r hr
    have hb := bytes_len h2
    have hl : at'.val + (bytes v.val i.val n.val).length ≤ st.val.length := by rw [hb, st_len]; exact h1
    apply ext_get
    · rw [splice_len hl]; simp
    · intro t _; rw [hr t, splice_get hl, hb]
      split_ifs with g
      · rw [bytes_get (by omega)]
      · rfl

/-- `same` compares `n` bytes. -/
theorem same_spec (st : Array U8 129#usize) (at' : Usize) (v : Slice U8) (i n : Usize) (h1 : at'.val + n.val ≤ 129)
    (h2 : i.val + n.val ≤ v.val.length) :
    logic.same st at' v i n ⦃ r => r = true ↔ bytes st.val at'.val n.val = bytes v.val i.val n.val ⦄ := by
  have h2' : i.val + n.val ≤ v.length := h2
  have key : ∀ m, m ≤ n.val → (∀ t < m, st.val[at'.val + t]! = v.val[i.val + t]!) → m = n.val →
      bytes st.val at'.val n.val = bytes v.val i.val n.val := by
    intro m _ h e; subst e
    apply ext_get
    · rw [bytes_len (by rw [st_len]; exact h1), bytes_len h2]
    · intro t ht; rw [bytes_len (by rw [st_len]; exact h1)] at ht
      rw [bytes_get ht, bytes_get ht, h t ht]
  unfold logic.same logic.same_loop
  apply loop.spec_decr_nat (fun (j : Usize) => n.val - j.val)
    (fun j => j.val ≤ n.val ∧ ∀ t < j.val, st.val[at'.val + t]! = v.val[i.val + t]!)
  · rintro jj ⟨hjj, hs1⟩
    unfold logic.same_loop.body
    step*
    · rename_i hne
      refine ⟨fun g => absurd g (by decide), fun g => ?_⟩
      exfalso
      have g := congrArg (fun l => l[jj.val]!) g
      rw [bytes_get (by scalar_tac), bytes_get (by scalar_tac)] at g
      have : i2 = i4 := ?_
      · rw [this] at hne; simp at hne
      rw [i2_post, i4_post, ← getElem!_pos st.val _ (by scalar_tac), ← getElem!_pos v.val _ (by scalar_tac)]
      simpa only [i1_post, i3_post] using g
    · rename_i heq
      refine ⟨by scalar_tac, fun t ht => ?_, by scalar_tac⟩
      by_cases e : t = jj.val
      · subst e
        have : i2 = i4 := UScalar.eq_of_val_eq (by simpa using heq)
        rw [i2_post, i4_post, ← getElem!_pos st.val _ (by scalar_tac), ← getElem!_pos v.val _ (by scalar_tac)] at this
        simpa only [i1_post, i3_post] using this
      · exact hs1 t (by scalar_tac)
  · exact ⟨by scalar_tac, fun t ht => absurd ht (by scalar_tac)⟩

/-- A single byte that is read. -/
theorem index_spec (st : Array U8 129#usize) (i : Usize) (h : i.val < 129) :
    Array.index_usize st i ⦃ b => b.val = number st.val i.val 1 ⦄ := by
  apply WP.spec_mono (Array.index_usize_spec st i (by simpa using h))
  intro b hb; rw [number_one (by simpa using h), hb, getElem!_pos st.val _ (by simpa using h)]

/-- A single byte that is written. -/
theorem update_spec (st : Array U8 129#usize) (i : Usize) (x : U8) (h : i.val < 129) :
    Array.update st i x ⦃ r => r.val = splice st.val i.val [x] ⦄ := by
  apply WP.spec_mono (Array.update_spec st i x (by simpa using h))
  intro r hr; rw [hr, Array.set_val_eq, set_splice _ (by simpa using h)]

/-! ## Arithmetic -/

/-- `add` gives the sum, or error 108 if it does not fit. -/
theorem add_spec (x y : U64) : logic.add x y ⦃ r => (x.val + y.val < 2 ^ 64 ∧ ∃ z, r = .Ok z ∧ z.val = x.val + y.val) ∨
    (2 ^ 64 ≤ x.val + y.val ∧ r = .Err logic.Error.AMOUNT) ⦄ := by
  unfold logic.add
  have := U64.checked_add_bv_spec x y
  simp only [lift, ok_bind]
  split at this <;> rename_i h <;> simp only [h, WP.spec_ok]
  · exact .inl ⟨by scalar_tac, _, rfl, this.2.1⟩
  · exact .inr ⟨by scalar_tac, trivial⟩

/-- `sub` gives the difference, or error 108 if it is negative. -/
theorem sub_spec (x y : U64) : logic.sub x y ⦃ r => (y.val ≤ x.val ∧ ∃ z, r = .Ok z ∧ z.val = x.val - y.val) ∨
    (x.val < y.val ∧ r = .Err logic.Error.AMOUNT) ⦄ := by
  unfold logic.sub
  have := U64.checked_sub_bv_spec x y
  simp only [lift, ok_bind]
  split at this <;> rename_i h <;> simp only [h, WP.spec_ok]
  · exact .inl ⟨this.1, _, rfl, by omega⟩
  · exact .inr ⟨by omega, trivial⟩

/-! ## Constants -/

@[simp] theorem PHASE_val : logic.PHASE.val = 0 := by simp [logic.PHASE]
@[simp] theorem TERMS_val : logic.TERMS.val = 1 := by simp [logic.TERMS]
@[simp] theorem SIDE_val : logic.SIDE.val = 1 := by simp [logic.SIDE]
@[simp] theorem KIND_val : logic.KIND.val = 2 := by simp [logic.KIND]
@[simp] theorem PRINCIPAL_val : logic.PRINCIPAL.val = 3 := by simp [logic.PRINCIPAL]
@[simp] theorem COLLATERAL_val : logic.COLLATERAL.val = 11 := by simp [logic.COLLATERAL]
@[simp] theorem REPAYMENT_val : logic.REPAYMENT.val = 19 := by simp [logic.REPAYMENT]
@[simp] theorem DURATION_val : logic.DURATION.val = 27 := by simp [logic.DURATION]
@[simp] theorem DEADLINE_val : logic.DEADLINE.val = 31 := by simp [logic.DEADLINE]
@[simp] theorem ENDED_AT_val : logic.ENDED_AT.val = 39 := by simp [logic.ENDED_AT]
@[simp] theorem BORROWER_val : logic.BORROWER.val = 47 := by simp [logic.BORROWER]
@[simp] theorem LENDER_val : logic.LENDER.val = 79 := by simp [logic.LENDER]
@[simp] theorem ID_val : logic.ID.val = 111 := by simp [logic.ID]
@[simp] theorem BUMP_val : logic.BUMP.val = 119 := by simp [logic.BUMP]
@[simp] theorem SOL_OWED_val : logic.SOL_OWED.val = 120 := by simp [logic.SOL_OWED]
@[simp] theorem USDC_PAID_val : logic.USDC_PAID.val = 128 := by simp [logic.USDC_PAID]

end Code
