import Step
/-!
# Accept, from the call data to the balances

The exact answer of the code (`accept_exact`), what a successful call did (`accept`), that a call which the specification allows succeeds
(`_works`), that the network keeps the result (`_kept`), and that an account which is no open offer is refused (`_phase`).

Three payments in one call: the stake of the taker comes in, the principal goes to the borrower, the fee to the treasury. Each is judged on
the accounts after the ones before. The taker can be the maker or the treasury, and the treasury can be a party: nothing here assumes that they differ.
-/
open Aeneas Aeneas.Std Result loan_core SoloLoan

namespace Code

variable {H : Type} {J : actions.Host H} {c : Call} {w : H → Ledger} {early : H → Prop} {live : Prop}
  {h h' : H} {d : Slice U8} {s : List U8} {least : Address → Nat}

/-! ## The new bytes -/

/-- The SOL that an active loan owes: nothing if SOL was borrowed (it left at once), else the collateral. -/
def owedActive (t : Terms) : Nat := if t.lent = .sol then 0 else t.C
/-- The bytes after accept: the taker `who` in the free place, the deadline `x`, the SOL owed, and the phase "active". -/
def acceptedAs (s who : List U8) (x : Nat) : List U8 :=
  splice (splice (splice (splice s (partyAt (terms s 1).side.other) who) 31 (toBytes 8 x)) 120 (toBytes 8 (owedActive (terms s 1)))) 0 [2#u8]

theorem partyAt_cases (x : Side) : partyAt x = 47 ∨ partyAt x = 79 := by cases x <;> simp [partyAt]

theorem owedActive_lt (s : List U8) : owedActive (terms s 1) < 2 ^ 64 := by
  unfold owedActive; split
  · omega
  · exact number_lt (n := 8)

section
variable {who : List U8} (hs : s.length = 129) (hw : who.length = 32) (x : Nat)
include hs hw

theorem accepted_len : (acceptedAs s who x).length = 129 := by
  have p := partyAt_le (terms s 1).side.other
  exact splice_129 (splice_129 (splice_129 (splice_129 hs (by omega)) (by simp)) (by simp)) (by simp)

/-- Every byte that is not named in `acceptedAs` is as before. -/
theorem accepted_far {i n : Nat} (h1 : 1 ≤ i) (h2 : i + n ≤ 129) (h3 : i + n ≤ 31 ∨ 39 ≤ i) (h4 : i + n ≤ 120 ∨ 128 ≤ i)
    (h5 : i + n ≤ partyAt (terms s 1).side.other ∨ partyAt (terms s 1).side.other + 32 ≤ i) : bytes (acceptedAs s who x) i n = bytes s i n := by
  have p := partyAt_le (terms s 1).side.other
  have l1 : (splice s (partyAt (terms s 1).side.other) who).length = 129 := splice_129 hs (by omega)
  have l2 : (splice (splice s (partyAt (terms s 1).side.other) who) 31 (toBytes 8 x)).length = 129 := splice_129 l1 (by simp)
  have l3 := splice_129 (b := toBytes 8 (owedActive (terms s 1))) (j := 120) l2 (by simp)
  rw [acceptedAs, bytes_out (by simp [l3]) (by omega) (.inr (by simpa using h1)), bytes_out (by simp [l2]) (by omega) (by simpa using h4),
    bytes_out (by simp [l1]) (by omega) (by simpa using h3), bytes_out (by omega) (by omega) (by omega)]

theorem accepted_phase : number (acceptedAs s who x) 0 1 = 2 := by
  have p := partyAt_le (terms s 1).side.other
  rw [acceptedAs, number_set _ (by rw [splice_129 (splice_129 (splice_129 hs (by omega)) (by simp)) (by simp)]; omega)]; simp

theorem accepted_deadline (hx : x < 2 ^ 64) : number (acceptedAs s who x) 31 8 = x := by
  have p := partyAt_le (terms s 1).side.other
  have l1 : (splice s (partyAt (terms s 1).side.other) who).length = 129 := splice_129 hs (by omega)
  have l2 : (splice (splice s (partyAt (terms s 1).side.other) who) 31 (toBytes 8 x)).length = 129 := splice_129 l1 (by simp)
  have l3 := splice_129 (b := toBytes 8 (owedActive (terms s 1))) (j := 120) l2 (by simp)
  rw [acceptedAs, number_out (by simp [l3]) (by omega) (.inr (by simp)), number_out (by simp [l2]) (by omega) (.inl (by omega)),
    number_put (by omega) hx]

theorem accepted_owed : number (acceptedAs s who x) 120 8 = owedActive (terms s 1) := by
  have p := partyAt_le (terms s 1).side.other
  have l1 : (splice s (partyAt (terms s 1).side.other) who).length = 129 := splice_129 hs (by omega)
  have l2 : (splice (splice s (partyAt (terms s 1).side.other) who) 31 (toBytes 8 x)).length = 129 := splice_129 l1 (by simp)
  have l3 := splice_129 (b := toBytes 8 (owedActive (terms s 1))) (j := 120) l2 (by simp)
  rw [acceptedAs, number_out (by simp [l3]) (by omega) (.inr (by simp)), number_put (by omega) (owedActive_lt s)]

/-- The taker is written in at the place of the other side. -/
theorem accepted_taker : bytes (acceptedAs s who x) (partyAt (terms s 1).side.other) 32 = who := by
  have p := partyAt_le (terms s 1).side.other
  have q := partyAt_cases (terms s 1).side.other
  have l1 : (splice s (partyAt (terms s 1).side.other) who).length = 129 := splice_129 hs (by omega)
  have l2 : (splice (splice s (partyAt (terms s 1).side.other) who) 31 (toBytes 8 x)).length = 129 := splice_129 l1 (by simp)
  have l3 := splice_129 (b := toBytes 8 (owedActive (terms s 1))) (j := 120) l2 (by simp)
  rw [acceptedAs, bytes_out (by simp [l3]) (by omega) (.inr (by simp; omega)), bytes_out (by simp [l2]) (by omega) (.inl (by omega)),
    bytes_out (by simp [l1]) (by omega) (.inr (by simp; omega)), bytes_in (by omega) (le_refl _) (by omega), Nat.sub_self, ← hw, bytes_all]

theorem accepted_terms : terms (acceptedAs s who x) 1 = terms s 1 := by
  have q := partyAt_cases (terms s 1).side.other
  exact terms_congr (accepted_far hs hw x (by omega) (by omega) (by omega) (by omega) (by omega))

/-- The borrower and the lender after accept. -/
theorem accepted_borrower : bytes (acceptedAs s who x) 47 32 = match (terms s 1).side with | .borrower => bytes s 47 32 | .lender => who := by
  have t := accepted_taker hs hw x
  have f := accepted_far hs hw x (i := 47) (n := 32) (by omega) (by omega) (by omega) (by omega)
  cases e : (terms s 1).side <;> simp only [e, Side.other, partyAt] at t f ⊢
  · exact f (by omega)
  · exact t
theorem accepted_lender : bytes (acceptedAs s who x) 79 32 = match (terms s 1).side with | .borrower => who | .lender => bytes s 79 32 := by
  have t := accepted_taker hs hw x
  have f := accepted_far hs hw x (i := 79) (n := 32) (by omega) (by omega) (by omega) (by omega)
  cases e : (terms s 1).side <;> simp only [e, Side.other, partyAt] at t f ⊢
  · exact t
  · exact f (by omega)

/-- What the new bytes say: exactly the new state of the specification. -/
theorem read_acceptedAs (hx : x < 2 ^ 64) : read (acceptedAs s who x) = { read s with
      phase := .active
      borrower := match (terms s 1).side with | .borrower => (read s).borrower | .lender => le who
      lender := match (terms s 1).side with | .borrower => le who | .lender => (read s).lender
      deadline := signed x
      solOwed := if (terms s 1).lent = .sol then 0 else (terms s 1).C } := by
  have q := partyAt_cases (terms s 1).side.other
  have far : ∀ i n, 1 ≤ i → i + n ≤ 129 → i + n ≤ 31 ∨ 39 ≤ i → i + n ≤ 120 ∨ 128 ≤ i → i + n ≤ 47 ∨ 111 ≤ i →
      number (acceptedAs s who x) i n = number s i n := by
    intro i n a b o1 o2 o3; rw [number, accepted_far hs hw x a b o1 o2 (by omega), number]
  have b : number (acceptedAs s who x) 47 32 = match (terms s 1).side with | .borrower => (read s).borrower | .lender => le who := by
    rw [number, accepted_borrower hs hw]; split <;> rfl
  have l : number (acceptedAs s who x) 79 32 = match (terms s 1).side with | .borrower => le who | .lender => (read s).lender := by
    rw [number, accepted_lender hs hw]; split <;> rfl
  rw [read, b, l, accepted_phase hs hw, accepted_deadline hs hw x hx, accepted_owed hs hw, accepted_terms hs hw,
    far 39 8 (by omega) (by omega) (by omega) (by omega) (by omega), far 111 8 (by omega) (by omega) (by omega) (by omega) (by omega),
    far 119 1 (by omega) (by omega) (by omega) (by omega) (by omega), far 128 1 (by omega) (by omega) (by omega) (by omega) (by omega)]
  rfl
end

/-- An accepted offer is again a proper loan. -/
theorem Stored.accepts {L who : Address} (S : Stored c L s) (hw : who.length = 32) (pw : Person c who) (x : Nat) : Stored c L (acceptedAs s who x) := by
  have hs := S.len
  have q := partyAt_cases (terms s 1).side.other
  have p := accepted_phase hs hw x
  have b := accepted_borrower hs hw x
  have l := accepted_lender hs hw x
  refine S.change (accepted_len hs hw x) (accepted_far hs hw x (by omega) (by omega) (by omega) (by omega) (by omega))
    (accepted_far hs hw x (by omega) (by omega) (by omega) (by omega) (by omega)) ?_ ?_ ?_ (by omega) (by omega)
  · change bytes _ (partyAt (terms s 1).side) 32 = bytes _ (partyAt (terms s 1).side) 32
    cases e : (terms s 1).side <;> simp only [e] at b l
    · exact b
    · exact l
  · rw [b]; split
    · exact S.borrower
    · exact pw
  · rw [l]; split
    · exact pw
    · exact S.lender

/-! ## The rule -/

/-- An i64 written as 8 bytes and read back. -/
theorem signed_hcast (t : I64) : signed (IScalar.hcast .U64 t).val = t.val := by
  have := IScalar.hcast_val_eq .U64 t
  unfold signed
  have h2 := t.hBounds
  split <;> scalar_tac

/-- The deadline fits exactly when it is below 2^63. -/
theorem deadline_fits {n : Int} (hn : -2 ^ 63 ≤ n) (T : Nat) : I64.min ≤ n + T ∧ n + T ≤ I64.max ↔ n + T < 2 ^ 63 := by
  have m1 : I64.max = 9223372036854775807 := by simp [I64.max, I64.numBits]
  have m2 : I64.min = -9223372036854775808 := by simp [I64.min, I64.numBits]
  rw [m1, m2]; norm_num at hn ⊢; omega

/-- `accept`: an open offer with the terms of the call data starts, and the stake of the other side is asked for; else error 105 (not open),
106 (other terms) or 108 (the deadline or the principal with its fee is too large). -/
theorem accept_spec (st : Array U8 129#usize) (d : Slice U8) (k : Array U8 32#usize) (now : I64) (hd : d.val.length = 31) :
    logic.accept st d k now ⦃ r =>
      (number st.val 0 1 = 1 ∧ bytes st.val 1 30 = bytes d.val 1 30 ∧ now.val + (terms st.val 1).T < 2 ^ 63 ∧
        ∃ p, ∃ x : U64, signed x.val = now.val + (terms st.val 1).T ∧ r = (.Ok p, r.2) ∧ r.2.val = acceptedAs st.val k.val x.val ∧
          coinOf p.coin.val = (terms st.val 1).coinOf (terms st.val 1).side.other ∧ p.amount.val = (terms st.val 1).stake (terms st.val 1).side.other) ∨
      (number st.val 0 1 ≠ 1 ∧ r = (.Err logic.Error.PHASE, st)) ∨
      (bytes st.val 1 30 ≠ bytes d.val 1 30 ∧ r = (.Err logic.Error.TERMS, st)) ∨
      ((2 ^ 63 ≤ now.val + (terms st.val 1).T ∨ 2 ^ 64 ≤ (terms st.val 1).P + SoloLoan.fee (terms st.val 1).P) ∧
        r = (.Err logic.Error.AMOUNT, r.2)) ⦄ := by
  have hl := st_len st
  have hk : k.val.length = 32 := by simp
  unfold logic.accept
  apply WP.spec_bind (index_spec st logic.PHASE (by simp)); intro p hp
  rw [PHASE_val] at hp
  have e : p = logic.OPEN ↔ number st.val 0 1 = 1 := by rw [← hp]; simp [UScalar.eq_equiv, logic.OPEN]
  by_cases g : p = logic.OPEN
  swap
  · have g2 := fun q => g (e.mpr q)
    simp only [bne_iff_ne, ne_eq, g, not_false_eq_true, ite_true, WP.spec_ok]; exact .inr (.inl ⟨g2, trivial⟩)
  simp only [g, bne_self_eq_false, Bool.false_eq_true, ite_false]
  apply WP.spec_bind (same_spec st logic.TERMS d 1#usize 30#usize (by simp) (by rw [hd]; simp)); intro b hb
  have hb : b = true ↔ bytes st.val 1 30 = bytes d.val 1 30 := by simpa using hb
  cases b
  · simp only [Bool.false_eq_true, ite_false, WP.spec_ok]; exact .inr (.inr (.inl ⟨fun q => by simpa using hb.mpr q, trivial⟩))
  simp only [ite_true]
  apply WP.spec_bind (index_spec st logic.SIDE (by simp)); intro i1 hi1
  apply WP.spec_bind (other_spec i1); rintro side ⟨-, hside, -⟩
  have hside : sideOf side.val = (terms st.val 1).side.other := by rw [hside, hi1, SIDE_val]; rfl
  apply WP.spec_bind (party_spec side); intro i2 hi2
  rw [hside] at hi2
  have pl := partyAt_le (terms st.val 1).side.other
  have pc := partyAt_cases (terms st.val 1).side.other
  simp only [lift, ok_bind]
  have hks : (Array.to_slice k).val = k.val := by simp [Array.to_slice]
  apply WP.spec_bind (copy_spec st i2 (Array.to_slice k) 0#usize 32#usize (by rw [hi2]; simpa using pl) (by rw [hks]; simp)); intro st1 h1
  have h1 : st1.val = splice st.val (partyAt (terms st.val 1).side.other) k.val := by
    have a : bytes k.val (0#usize).val (32#usize).val = k.val := by have := bytes_all (s := k.val); simpa using this
    rw [h1, hi2, hks, a]
  have l1 : (splice st.val (partyAt (terms st.val 1).side.other) k.val).length = 129 := splice_129 hl (by omega)
  have sl : ∀ z : Array U8 129#usize, (Array.to_slice z).val = z.val := fun z => by simp [Array.to_slice]
  apply WP.spec_bind (num_spec (Array.to_slice st1) logic.DURATION 4#usize (by rw [sl, st_len]; simp) (by simp)); intro i3 h3
  have h3 : i3.val = (terms st.val 1).T := by
    rw [h3, sl, h1, DURATION_val, show (4#usize).val = 4 by simp, number_out (by omega) (by omega) (.inl (by omega))]; rfl
  have T32 : (terms st.val 1).T < 2 ^ 32 := number_lt (n := 4)
  have h4 : (UScalar.hcast .I64 i3).val = i3.val := by
    have := UScalar.hcast_inBounds_spec .I64 i3 (by scalar_tac)
    simpa [lift] using this
  have h5 := I64.checked_add_bv_spec now (UScalar.hcast .I64 i3)
  rw [h4, h3] at h5
  have nb : -2 ^ 63 ≤ now.val := by have := now.hBounds; simpa using this.1
  have fits := deadline_fits nb (terms st.val 1).T
  change match I64.checked_add now (UScalar.hcast .I64 i3) with | some z => _ | none => _ at h5
  cases hc : I64.checked_add now (UScalar.hcast .I64 i3) with
  | none =>
    rw [hc] at h5; simp only at h5
    simp only [WP.spec_ok]
    exact .inr (.inr (.inr ⟨.inl (not_lt.mp fun q => h5 (fits.mpr q)), trivial⟩))
  | some t =>
    rw [hc] at h5; simp only at h5
    obtain ⟨h5, h6, h7, -⟩ := h5
    simp only
    apply WP.spec_bind (put_spec st1 logic.DEADLINE _ (by simp)); intro st2 h2
    rw [DEADLINE_val, h1] at h2
    have l2 := splice_129 (b := toBytes 8 (IScalar.hcast .U64 t).val) (j := 31) l1 (by simp)
    apply WP.spec_bind (index_spec st2 logic.KIND (by simp)); intro i6 h6'
    have h6' : coinOf i6.val = (terms st.val 1).lent := by
      rw [h6', h2, KIND_val, number_out (by simp [l1]) (by omega) (.inl (by omega)), number_out (by omega) (by omega) (.inl (by omega))]; rfl
    apply WP.spec_bind (Pₘ := fun y : U64 => y.val = owedActive (terms st.val 1))
    · unfold owedActive; rw [← h6']
      by_cases q : i6 = logic.SOL
      · simp [q, coinOf_sol.mp rfl]
      · have q2 := fun z => q (coinOf_sol.mpr z)
        rw [ite_eq_right q, ite_eq_right q2]
        apply WP.spec_mono (num_spec (Array.to_slice st2) logic.COLLATERAL 8#usize (by rw [sl, st_len]; simp) (by simp)); intro y hy
        rw [hy, sl, h2, COLLATERAL_val, show (8#usize).val = 8 by simp, number_out (by simp [l1]) (by omega) (.inl (by omega)),
          number_out (by omega) (by omega) (.inl (by omega))]; rfl
    intro y hy
    apply WP.spec_bind (put_spec st2 logic.SOL_OWED y (by simp)); intro st3 h3'
    apply WP.spec_bind (update_spec st3 logic.PHASE logic.ACTIVE (by simp)); intro st4 h4'
    have h4' : st4.val = acceptedAs st.val k.val (IScalar.hcast .U64 t).val := by
      rw [h4', h3', h2, hy, PHASE_val, SOL_OWED_val, acceptedAs, logic.ACTIVE]
    have ht : terms st4.val 1 = terms st.val 1 := by rw [h4']; exact accepted_terms hl hk _
    apply WP.spec_bind (stake_spec st4 side); rw [ht, hside]
    rintro r (⟨-, p, rfl, a, b⟩ | ⟨a, rfl⟩) <;> rw [WP.spec_ok]
    · exact .inl ⟨e.mp g, hb.mp rfl, fits.mp ⟨h5, h6⟩, p, _, (signed_hcast t).trans h7, rfl, h4', a, b⟩
    · exact .inr (.inr (.inr ⟨.inr a, rfl⟩))

/-! ## The three payments -/

/-- The borrower once the loan is accepted: the maker, or the taker who signs. -/
def borrowerOf (c : Call) (s : List U8) (t : Terms) : Address := match t.side with | .borrower => bytes s 47 32 | .lender => c.keys 0

/-- The accounts after the stake came in, then after the principal went to the borrower, then after the fee went to the treasury. -/
noncomputable def staked (c : Call) (l : Ledger) (t : Terms) : Ledger :=
  l.bring c (t.coinOf t.side.other) (c.keys 1) (c.keys 0) (c.keys 3) (t.stake t.side.other)
noncomputable def lentOut (c : Call) (l : Ledger) (s : List U8) (t : Terms) : Ledger := (staked c l t).send c t.lent (c.keys 1) (borrowerOf c s t) t.P
noncomputable def feePaid (c : Call) (l : Ledger) (s : List U8) (t : Terms) : Ledger :=
  (lentOut c l s t).send c t.lent (c.keys 1) c.treasury (SoloLoan.fee t.P)

/-- All three payments are possible, each on the accounts after the ones before. -/
structure Pays (c : Call) (l : Ledger) (s : List U8) (t : Terms) : Prop where
  stake : Brings c l (t.coinOf t.side.other) (c.keys 1) (c.keys 0) (c.keys 3) (t.stake t.side.other)
  principal : Sends c (staked c l t) t.lent (c.keys 1) (c.keys 4) (borrowerOf c s t) t.P
  fee : Sends c (lentOut c l s t) t.lent (c.keys 1) (c.keys 5) c.treasury (SoloLoan.fee t.P)

/-- The offer is open, the call data name its terms, and the deadline fits. -/
def Starts (c : Call) (d s : List U8) : Prop := number s 0 1 = 1 ∧ bytes s 1 30 = bytes d 1 30 ∧ c.now + (terms s 1).T < 2 ^ 63

theorem borrower_len (N : Solana J c w) (hn : c.count = 8) (hs : s.length = 129) (t : Terms) : (borrowerOf c s t).length = 32 := by
  unfold borrowerOf; split
  · exact bytes_len (by omega)
  · exact N.address 0 (by omega)
theorem borrower_person (N : Solana J c w) {L : Address} (S : Stored c L s) (sg : c.signed (c.keys 0)) (t : Terms) : Person c (borrowerOf c s t) := by
  unfold borrowerOf; split
  · exact S.borrower
  · exact signer_person N sg

/-- The three payments in both worlds at once. -/
theorem Pays.moved (N : Solana J c w) {l : Ledger} {t : Terms} (P : Possible c l) (S : Stored c (c.keys 1) s) (hn : c.count = 8)
    (sg : c.signed (c.keys 0)) (h32 : c.treasury.length = 32) (m : Pays c l s t) :
    Moved c (c.keys 1) (c.keys 3) l [⟨.wallet (le (c.keys 0)), .loan, t.coinOf t.side.other, t.stake t.side.other⟩,
      ⟨.loan, .wallet (le (borrowerOf c s t)), t.lent, t.P⟩, ⟨.loan, .wallet (le c.treasury), t.lent, SoloLoan.fee t.P⟩] (feePaid c l s t) := by
  have m1 := Moved.bring N P S.address (N.address 0 (by omega)) sg m.stake
  have m2 := Moved.send m1.possible S.address (borrower_len N hn S.len t) (borrower_person N S sg t) m.principal (c.keys 3)
  have m3 := Moved.send m2.possible S.address h32 (treasury_person N) m.fee (c.keys 3)
  exact (m1.trans m2).trans m3

/-! ## The code -/

/-- **The code, exactly.** Eight accounts; the first signed; the third is U; the offer starts; and all three payments are possible. Then they are made,
and the taker, the deadline and the SOL owed are written into the loan. -/
theorem accept_exact (N : Solana J c w) (V : live → Live J c w early) (h : H) (d : Slice U8) (hd : d.val.length = 31) (P : Possible c (w h))
    (E : live → early h) (hs : (w h).acc (c.keys 1) = .loan s) (S : Stored c (c.keys 1) s)
    (W : live → (terms s 1).coinOf (terms s 1).side.other = .usdc → (terms s 1).stake (terms s 1).side.other ≠ 0 → (w h).acc (c.keys 0) = .wallet) :
    Exact live (actions.accept J h d)
      (c.count = 8 ∧ c.signed (c.keys 0) ∧ c.keys 2 = c.ata (c.keys 1) ∧ Starts c d.val s ∧ Pays c (w h) s (terms s 1))
      (fun h' => c.treasury.length = 32 ∧ ∃ x, x < 2 ^ 64 ∧ signed x = c.now + (terms s 1).T ∧
        w h' = (feePaid c (w h) s (terms s 1)).write (c.keys 1) (acceptedAs s (c.keys 0) x)) := by
  have hL := S.address
  unfold actions.accept
  check count_reads N V h 8#usize
  · intro hc; simpa using hc.1
  rintro - hn -
  have hn : c.count = 8 := by simpa using hn
  check signed_reads N V h 0#usize (by simp [hn])
  · intro hc; simpa using hc.2.1
  rintro - hg -
  rw [v0] at hg
  check load_reads N V h 1#usize (by simp [hn])
  · intro _; exact ⟨s, by simpa using hs, S.len⟩
  rintro st - hst
  have hst : st.val = s := by rw [v1, hs] at hst; cases hst; rfl
  check usdc_account_reads N V h 2#usize 1#usize (by simp [hn]) (by simp [hn]) (fun _ => .inr (by simpa using hL))
  · intro hc; simpa using hc.2.2.1
  rintro - hU -
  refine Exact.read (Q := fun k => k.val = c.keys 0) (fun k e => by simpa using N.key h _ k e) (fun lv => (V lv).key h _ (by simp [hn])) ?_
  intro k hk
  check now_reads N V h logic.Error.PHASE
  · intro _; trivial
  rintro now - ht
  refine Exact.pure (accept_spec st d k now hd) ?_
  rw [hst, hk, ht]
  have k32 : (c.keys 0).length = 32 := N.address 0 (by omega)
  rintro ⟨r, st1⟩ (⟨h1, h2, h3, p, x, h4, e, h5, h6, h7⟩ | ⟨h1, e⟩ | ⟨h1, e⟩ | ⟨h1, e⟩)
  · cases e; simp only at h5
    simp only [Std.uncurry, branch_ok, ok_bind]
    -- the stake
    act bring_exact N V h p 0#usize 3#usize 1#usize 2#usize (by simp [hn]) (by simp [hn]) (by simp [hn]) (by simp [hn]) (.inr (by simpa using hL)) hU P.fits E
      (by rw [h6, h7, v0]; exact W)
    · rintro ⟨-, -, -, -, b⟩
      rw [h6, h7, v0, v1, v3]; exact b.stake
    rintro g1 c1 ⟨w1, e1⟩
    rw [h6, h7, v0, v1, v3] at c1 w1
    change w g1 = staked c (w h) (terms s 1) at w1
    have P1 : Possible c (staked c (w h) (terms s 1)) := P.bring c1
    have hs1 : (w g1).acc (c.keys (1#usize).val) = .loan s := by rw [w1, v1, staked, bring_loan (by simp [hs])]; exact hs
    -- the new data
    act save_exact N V g1 1#usize (by simp [hn]) st1 hs1 S.len
    · intro _; trivial
    rintro g2 - ⟨w2, e2⟩
    rw [w1, v1] at w2
    obtain ⟨S1, T1, B1⟩ : Stored c (c.keys 1) st1.val ∧ terms st1.val 1 = terms s 1 ∧ bytes st1.val 47 32 = borrowerOf c s (terms s 1) := by
      rw [h5]; exact ⟨S.accepts k32 (signer_person N hg) _, accepted_terms S.len k32 _, accepted_borrower S.len k32 _⟩
    have nl1 := P1.no_token hL
    have K1 : coinOf (number st1.val 2 1) = (terms s 1).lent := by rw [← T1]; rfl
    simp only [lift, ok_bind]
    have sl : (Array.to_slice st1).val = st1.val := by simp [Array.to_slice]
    refine Exact.pure (num_spec (Array.to_slice st1) logic.PRINCIPAL 8#usize (by rw [sl, st_len]; simp) (by simp)) ?_
    intro y hy
    have hy : y.val = (terms s 1).P := by rw [hy, sl, ← T1]; simp [terms]
    refine Exact.pure (key_spec st1 logic.BORROWER (by simp)) ?_
    intro b hb
    have hb : b.val = borrowerOf c s (terms s 1) := by rw [hb, BORROWER_val]; exact B1
    -- the principal
    have P2 : Possible c (w g2) := by rw [w2]; exact P1.write _
    act send_exact N V g2 st1 1#usize 2#usize 4#usize (by simp [hn]) (by simp [hn]) (by simp [hn]) b y (s := st1.val) (by rw [w2, v1]; exact write_self _ _ _) hU P2
      (by simpa using hL) (by rw [hb]; exact (borrower_person N S hg _).1) (fun _ => by rw [v1]; exact S1.signs) (fun lv _ => e2 lv (e1 lv))
    · rintro ⟨-, -, -, -, m⟩
      rw [K1, hy, hb, v1, v4, w2, sends_write nl1]; exact m.principal
    rintro g3 c3 ⟨w3, e3⟩
    rw [K1, hy, hb, v1, v4, w2, sends_write nl1] at c3
    rw [K1, hy, hb, v1, w2, write_send nl1] at w3
    change w g3 = (lentOut c (w h) s (terms s 1)).write (c.keys 1) st1.val at w3
    have P3 : Possible c (lentOut c (w h) s (terms s 1)) := P1.send c3
    have nl3 := P3.no_token hL
    -- the fee
    refine Exact.read (Q := fun z => z.val = c.treasury) (fun z e => N.treasury g3 z e) (fun lv => (V lv).treasury g3) ?_
    intro z hz
    refine Exact.pure (fee_spec y) ?_
    intro f hf
    rw [hy] at hf
    refine Exact.last (send_exact N V g3 st1 1#usize 2#usize 5#usize (by simp [hn]) (by simp [hn]) (by simp [hn]) z f (s := st1.val)
      (by rw [w3, v1]; exact write_self _ _ _) hU (by rw [w3]; exact P3.write _) (by simpa using hL) (by rw [hz]; exact N.treasury_known) (fun _ => by rw [v1]; exact S1.signs) e3) ?_ ?_
    · rintro ⟨-, -, -, -, m⟩
      rw [K1, hf, hz, v1, v5, w3, sends_write nl3]; exact m.fee
    · rintro g4 c4 ⟨w4, -⟩
      rw [K1, hf, hz, v1, v5, w3, sends_write nl3] at c4
      rw [K1, hf, hz, v1, w3, write_send nl3] at w4
      exact ⟨⟨hn, hg, by simpa using hU, ⟨h1, h2, h3⟩, c1, c3, c4⟩, by rw [← hz]; simp, x.val, by scalar_tac, h4, by rw [w4, h5]; rfl⟩
  · cases e; simp only [Std.uncurry, branch_err, residual_err, ok_bind]
    exact Exact.no fun _ hc => h1 hc.2.2.2.1.1
  · cases e; simp only [Std.uncurry, branch_err, residual_err, ok_bind]
    exact Exact.no fun _ hc => h1 hc.2.2.2.1.2.1
  · cases e; simp only [Std.uncurry, branch_err, residual_err, ok_bind]
    exact Exact.no fun _ hc => h1.elim (not_le.mpr hc.2.2.2.1.2.2) (not_le.mpr S.fee)

/-- Call data that start with 2 and are accepted have 31 bytes. -/
theorem accept_len (D : Decodes d.val) (h2 : number d.val 0 1 = 2) : d.val.length = 31 := by rw [D.2.1, h2]; rfl

/-! ## The theorems -/

/-- **(S)** The taker signed and brought exactly the other side; the borrower got the principal, the treasury the fee. -/
theorem accept (N : Solana J c w) (P : Possible c (w h)) (S : Sound c (w h) (c.keys 1)) (hd : number d.val 0 1 = 2)
    (e : actions.run J h d = ok (.Ok (), h')) :
    c.count = 8 ∧ c.signed (c.keys 0) ∧ c.keys 2 = c.ata (c.keys 1) ∧
    ∃ t, said c d.val = some (.accept t) ∧ Did c (w h) (w h') (c.keys 1) (c.keys 3) (c.keys 0) (.accept t) := by
  obtain ⟨s, hs, S⟩ := S
  have D := run_decodes e
  rw [(run_action D).2.2.1 hd] at e
  obtain ⟨⟨hn, hg, hu, ⟨hp, n1, hT⟩, m⟩, h32, x, hx, ht, hw⟩ :=
    (accept_exact (live := False) (early := fun _ => True) N False.elim h d (accept_len D hd) P False.elim hs S False.elim).1 h' e
  have d1 : number d.val 1 1 = number s 1 1 := by
    rw [← number_bytes (s := d.val) (i := 1) (j := 0) (n := 30) (by omega), ← n1, number_bytes (by omega)]
  have d2 : number d.val 2 1 = number s 2 1 := by
    rw [← number_bytes (s := d.val) (i := 1) (j := 1) (n := 30) (by omega), ← n1, number_bytes (by omega)]
  refine ⟨hn, hg, hu, _, (said_of D).2.2.1 hd (d1 ▸ S.side) (d2 ▸ S.kind), ?_⟩
  rw [← terms_congr n1, hw]
  have k32 : (c.keys 0).length = 32 := N.address 0 (by omega)
  refine (m.moved N P S hn hg h32).did S.address ?_ (by simp) (S.accepts k32 (signer_person N hg) x)
  have h2 : (read s).phase = .opened := by simp [read, hp, phaseOf]
  have h3 : (read s).terms = terms s 1 := rfl
  simp only [rule, view, hs, Loan.act, h2, h3, hT, and_self, ite_true, read_acceptedAs S.len k32 x hx, ht, borrowerOf]
  cases (terms s 1).side <;> rfl

/-- **(C)** If the specification allows it, the call works. The taker lists the eight accounts, signs, and has his stake. -/
theorem accept_works (N : Solana J c w) (V : Live J c w early) {t : Terms} (P : Possible c (w h)) (E : early h)
    (hs : (w h).acc (c.keys 1) = .loan s) (S : Stored c (c.keys 1) s) (hd : said c d.val = some (.accept t))
    (spec : (step (le c.treasury) (view c (w h) (c.keys 1)) (le (c.keys 0)) (.accept t)).isSome)
    (hc : c.count = 8) (sg : c.signed (c.keys 0)) (hu : c.keys 2 = c.ata (c.keys 1))
    (pay : CanPay c (w h) (t.coinOf t.side.other) (c.keys 0) (c.keys 3) (t.stake t.side.other))
    (hb : t.P = 0 ∨ c.keys 4 = c.place t.lent (borrowerOf c s t)) (ht : t.P = 0 ∨ c.keys 5 = c.place t.lent c.treasury) :
    ∃ h', actions.run J h d = ok (.Ok (), h') := by
  obtain ⟨D, h1, htd, d1, d2⟩ := said_inv hd
  obtain ⟨s', ms, v, h2, h3⟩ := step_inv spec
  simp only [rule, view, hs, Loan.act] at h2
  split at h2
  swap
  · simp at h2
  rename_i g
  obtain ⟨g1, g2, g3⟩ := g
  simp only [Option.some.injEq, Prod.mk.injEq] at h2; obtain ⟨-, rfl⟩ := h2
  have g2 : t = terms s 1 := g2
  have g1 : number s 0 1 = 1 := by
    have g1 : phaseOf (number s 0 1) = .opened := g1
    unfold phaseOf at g1; split at g1 <;> simp_all
  have hz : c.treasury.length = 32 := by obtain ⟨k, hk⟩ := V.treasury h; rw [← N.treasury h k hk]; simp
  have h3 : (view c (w h) (c.keys 1)).moves [⟨.wallet (le (c.keys 0)), .loan, t.coinOf t.side.other, t.stake t.side.other⟩,
      ⟨.loan, .wallet (le (borrowerOf c s t)), t.lent, t.P⟩, ⟨.loan, .wallet (le c.treasury), t.lent, SoloLoan.fee t.P⟩] = some v := by
    rw [← h3]; unfold borrowerOf; cases t.side <;> rfl
  have pb := borrower_person N S sg t
  have lb := borrower_len N hc S.len t
  have hL := S.address
  -- each move of the specification is one payment of the code
  obtain ⟨u1, a1, h3⟩ := moves_cons h3
  have m1 := brings_of_move (F := c.keys 3) (by rw [a1]; rfl) pay
  have b1 := move_bring N P hL (P.no_token hL) sg m1
  rw [a1] at b1; cases b1
  have P1 := P.bring m1
  obtain ⟨u2, a2, h3⟩ := moves_cons h3
  have m2 := sends_of_move (T := c.keys 4) (by rw [a2]; rfl) lb hb
  have b2 := move_send P1 hL (P1.no_token hL) lb pb m2
  rw [a2] at b2; cases b2
  have m3 := sends_of_move (T := c.keys 5) (moves_head h3) hz (ht.imp (fun q => by rw [q]; rfl) id)
  rw [(run_action D).2.2.1 h1]
  rw [g2] at m1 m2 m3 pay g3
  refine (accept_exact (live := True) N (fun _ => V) h d (accept_len D h1) P (fun _ => E) hs S ?_).2 trivial
    ⟨hc, sg, hu, ⟨g1, ?_, g3⟩, m1, m2, m3⟩
  · intro _ k r
    rw [k] at pay; exact (pay.resolve_left r).1
  · exact (terms_eq (by rw [S.len]; omega) (by rw [accept_len D h1]) S.side S.kind d1 d2).mp (g2.symm.trans htd)

/-- Lamports of an account that neither pays nor receives. -/
theorem bring_sol_ne {l : Ledger} {coin : Coin} {L S F k : Address} {x : Nat} (h1 : k ≠ S) (h2 : k ≠ L) : (l.bring c coin L S F x).sol k = l.sol k := by
  unfold Ledger.bring; split
  · rfl
  · cases coin
    · exact move_ne _ _ h1 h2
    · simp
theorem send_sol_ne {l : Ledger} {coin : Coin} {L T k : Address} {x : Nat} (h1 : k ≠ L) (h2 : k ≠ T) : (l.send c coin L T x).sol k = l.sol k := by
  unfold Ledger.send; split
  · rfl
  · cases coin
    · exact move_ne _ _ h1 h2
    · simp

/-- **(K)** Only four accounts can have other lamports. If each ends empty or with its minimum, the network keeps the result. -/
theorem accept_kept (N : Solana J c w) {t : Terms} (P : Possible c (w h)) (hs : (w h).acc (c.keys 1) = .loan s) (S : Stored c (c.keys 1) s)
    (hd : said c d.val = some (.accept t)) (e : actions.run J h d = ok (.Ok (), h'))
    (hk : ∀ k, k = c.keys 0 ∨ k = c.keys 1 ∨ k = borrowerOf c s t ∨ k = c.treasury → (w h').sol k = 0 ∨ least k ≤ (w h').sol k) :
    RentRule least (w h) (w h') := by
  obtain ⟨D, h1, htd, -, -⟩ := said_inv hd
  rw [(run_action D).2.2.1 h1] at e
  obtain ⟨⟨-, -, -, ⟨-, n1, -⟩, -⟩, -, x, -, -, hw⟩ :=
    (accept_exact (live := False) (early := fun _ => True) N False.elim h d (accept_len D h1) P False.elim hs S False.elim).1 h' e
  have g : t = terms s 1 := htd.trans (terms_congr n1).symm
  intro k
  by_cases q : k = c.keys 0 ∨ k = c.keys 1 ∨ k = borrowerOf c s t ∨ k = c.treasury
  · exact (hk k q).imp id .inl
  · push Not at q
    obtain ⟨q1, q2, q3, q4⟩ := q
    rw [g] at q3
    exact .inr (.inr (by rw [hw, write_sol, feePaid, send_sol_ne q2 q4, lentOut, send_sol_ne q2 q3, staked, bring_sol_ne q1 q2]))

/-- **(Z)** An account that is no open offer is refused, whatever it holds. -/
theorem accept_phase (N : Solana J c w) (hd : number d.val 0 1 = 2) (e : actions.run J h d = ok (.Ok (), h')) :
    ∃ s, (w h).acc (c.keys 1) = .loan s ∧ s.length = 129 ∧ number s 0 1 = 1 := by
  by_contra no
  have D := run_decodes e
  suffices g : Exact False (actions.run J h d) False (fun _ => True) from (g.1 h' e).1
  have V : False → Live J c w (fun _ => True) := False.elim
  rw [(run_action D).2.2.1 hd]
  unfold actions.accept
  check count_reads N V h 8#usize
  · exact False.elim
  rintro - hn -
  check signed_reads N V h 0#usize (by rw [hn]; simp)
  · exact False.elim
  rintro - - -
  check load_reads N V h 1#usize (by rw [hn]; simp)
  · exact False.elim
  rintro st - hst
  check usdc_account_reads N V h 2#usize 1#usize (by rw [hn]; simp) (by rw [hn]; simp) False.elim
  · exact False.elim
  rintro - - -
  refine Exact.read (Q := fun _ => True) (fun _ _ => trivial) (fun lv => lv.elim) ?_
  intro k _
  check now_reads N V h logic.Error.PHASE
  · exact False.elim
  rintro t - -
  refine Exact.pure (accept_spec st d k t (accept_len D hd)) ?_
  rintro ⟨r, st1⟩ (⟨h1, -⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩)
  · exact absurd ⟨_, by simpa using hst, st_len st, h1⟩ no
  all_goals cases e; simp only [Std.uncurry, branch_err, residual_err, ok_bind]; exact Exact.no fun g => g.elim

end Code
