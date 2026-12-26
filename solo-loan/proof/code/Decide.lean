import Money
/-!
# The decisions of `logic.rs`

What each function answers, in both directions, and which action the call data start.
Here: `decode`, `fee`, `stake`, `maker`, `ended`, `receiver`, `finish`, and the decisions of both payouts.
-/
open Aeneas Aeneas.Std Result loan_core SoloLoan

namespace Code

/-! ## Reading after writing

`reads` works out `number`, `bytes` and `terms` of a state with writes, if the length of the state is known. -/

@[simp] theorem number_zero_len (s : List U8) (i : Nat) : number s i 0 = 0 := by simp [number, bytes, le]

/-- Proves that places do not overlap and lie inside the state. -/
macro "places" : tactic => `(tactic| (simp only [splice_len, toBytes_len, bytes_len, List.length_cons, List.length_nil, st_len, *]; try omega))

theorem splice_129 {s b : List U8} {j : Nat} (h : s.length = 129) (hj : j + b.length ≤ 129) : (splice s j b).length = 129 := by
  rw [splice_len (by omega)]; exact h

/-- Terms after a write somewhere else. -/
theorem terms_out {s b : List U8} {j : Nat} (h : s.length = 129) (hj : j + b.length ≤ 129) (ho : j + b.length ≤ 1 ∨ 31 ≤ j) :
    terms (splice s j b) 1 = terms s 1 := by
  simp only [terms]
  rw [number_out, number_out, number_out, number_out, number_out, number_out] <;> omega

/-! ## Small functions -/

/-- `fee`: 1% rounded up, as in the specification. -/
theorem fee_spec (p : U64) : logic.fee p ⦃ r => r.val = SoloLoan.fee p.val ⦄ := by
  unfold logic.fee SoloLoan.fee
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  apply WP.spec_bind (Pₘ := fun i2 : U64 => i2.val = if p.val % 100 = 0 then 0 else 1)
  · by_cases g : p.val % 100 = 0
    · have : i1 = 0#u64 := UScalar.eq_of_val_eq (by simpa [hi1] using g)
      simp [this, g]
    · have : ¬ i1 = 0#u64 := fun e => g (by rw [← hi1, e]; simp)
      simp [this, g]
  · intro i2 h2
    apply WP.spec_mono (U64.add_spec (x := i) (y := i2) (by split at h2 <;> scalar_tac)); intro r hr
    rw [hr, hi, h2]

/-- `other` is the other coin, or the other side. -/
theorem other_spec (b : U8) : logic.other b ⦃ r => coinOf r.val = (coinOf b.val).other ∧ sideOf r.val = (sideOf b.val).other ∧ r.val ≤ 1 ⦄ := by
  unfold logic.other
  by_cases g : b = 0#u8
  · subst g; simp [coinOf, sideOf, Coin.other, Side.other]
  · have : ¬ b.val = 0 := fun e => g (UScalar.eq_of_val_eq (by simpa using e))
    simp only [g, ite_false, WP.spec_ok]
    simp [coinOf, sideOf, this, Coin.other, Side.other]

/-- Where the key of a side is stored. -/
def partyAt : Side → Nat
  | .borrower => 47
  | .lender => 79

theorem party_spec (b : U8) : logic.party b ⦃ i => i.val = partyAt (sideOf b.val) ⦄ := by
  unfold logic.party
  by_cases g : b = 0#u8
  · subst g; simp [sideOf, partyAt]
  · have : ¬ b.val = 0 := fun e => g (UScalar.eq_of_val_eq (by simpa using e))
    simp [g, sideOf, this, partyAt]

theorem maker_spec (st : Array U8 129#usize) : logic.maker st ⦃ i => i.val = partyAt (read st.val).terms.side ⦄ := by
  unfold logic.maker
  apply WP.spec_bind (index_spec st logic.SIDE (by simp)); intro b hb
  apply WP.spec_mono (party_spec b); intro i hi
  rw [hi, hb, SIDE_val]; rfl

theorem partyAt_le (x : Side) : partyAt x + 32 ≤ 129 := by cases x <;> simp [partyAt]
theorem read_maker (s : List U8) : (read s).maker = number s (partyAt (read s).terms.side) 32 := by
  unfold Loan.maker; cases h : (read s).terms.side <;> rfl

/-- `stake`: the coin and the amount of a side, as in the specification; error 108 if principal and fee do not fit in 64 bits. -/
theorem stake_spec (st : Array U8 129#usize) (b : U8) :
    logic.stake st b ⦃ r => ((terms st.val 1).P + SoloLoan.fee (terms st.val 1).P < 2 ^ 64 ∧ ∃ p, r = .Ok p ∧
        coinOf p.coin.val = (terms st.val 1).coinOf (sideOf b.val) ∧ p.amount.val = (terms st.val 1).stake (sideOf b.val)) ∨
      (2 ^ 64 ≤ (terms st.val 1).P + SoloLoan.fee (terms st.val 1).P ∧ r = .Err logic.Error.AMOUNT) ⦄ := by
  unfold logic.stake
  simp only [lift, ok_bind]
  have hs : (Array.to_slice st).val = st.val := by simp [Array.to_slice]
  apply WP.spec_bind (num_spec (Array.to_slice st) logic.PRINCIPAL 8#usize (by rw [hs, st_len]; simp) (by simp)); intro p hp
  have hp : p.val = (terms st.val 1).P := by rw [hp, hs]; simp [terms]
  apply WP.spec_bind (fee_spec p); intro f hf
  apply WP.spec_bind (add_spec p f)
  rw [hf, hp]
  rintro r (⟨h1, z, rfl, hz⟩ | ⟨h1, rfl⟩)
  swap
  · simp only [branch_err, residual_err, ok_bind, WP.spec_ok]; exact .inr ⟨h1, trivial⟩
  simp only [branch_ok, ok_bind]
  split
  · rename_i g; subst g
    apply WP.spec_bind (index_spec st logic.KIND (by simp)); intro k hk
    apply WP.spec_bind (other_spec k); rintro o ⟨ho, -⟩
    apply WP.spec_bind (num_spec (Array.to_slice st) logic.COLLATERAL 8#usize (by rw [hs, st_len]; simp) (by simp)); intro a ha
    rw [WP.spec_ok]
    refine .inl ⟨h1, _, rfl, ?_, ?_⟩
    · simp only [ho, hk, KIND_val]; rfl
    · simp only [ha, hs, COLLATERAL_val]; rfl
  · rename_i g
    have g : ¬ b.val = 0 := fun e => g (UScalar.eq_of_val_eq (by simpa using e))
    apply WP.spec_bind (index_spec st logic.KIND (by simp)); intro k hk
    rw [WP.spec_ok]
    refine .inl ⟨h1, _, rfl, ?_, ?_⟩
    · simp only [hk, KIND_val, sideOf, g, ite_false]; rfl
    · simp only [hz, sideOf, g, ite_false]; rfl

/-! ## A stored loan stays one -/

theorem terms_congr {s s' : List U8} {i j : Nat} (h : bytes s i 30 = bytes s' j 30) : terms s i = terms s' j := by
  have part : ∀ a n, a + n ≤ 30 → number s (i + a) n = number s' (j + a) n := by
    intro a n h1; rw [← number_bytes h1, h, number_bytes h1]
  simp only [terms, part 1 1 (by omega), part 2 8 (by omega), part 10 8 (by omega), part 18 8 (by omega), part 26 4 (by omega)]
  have := part 0 1 (by omega); simp only [Nat.add_zero] at this; rw [this]

theorem signs_eq (c : Call) (s : List U8) (L : Address) : c.Signs s L ↔
    c.derive (bytes s (partyAt (sideOf (number s 1 1))) 32) (number s 111 8) (number s 119 1) = some L := by
  unfold Call.Signs sideOf; split <;> rfl

/-- New bytes with the same terms, maker, id and bump are again a stored loan. -/
theorem Stored.change {c : Call} {L : Address} {s s' : List U8} (S : Stored c L s) (hl : s'.length = 129)
    (ht : bytes s' 1 30 = bytes s 1 30) (hi : bytes s' 111 9 = bytes s 111 9)
    (hm : bytes s' (partyAt (sideOf (number s 1 1))) 32 = bytes s (partyAt (sideOf (number s 1 1))) 32)
    (pb : Person c (bytes s' 47 32)) (pl : Person c (bytes s' 79 32)) (hp : 1 ≤ number s' 0 1 ∧ number s' 0 1 ≤ 5)
    (hq : number s' 0 1 = 1 ∨ number s' 0 1 = 5 → bytes s' 47 32 = bytes s' 79 32) : Stored c L s' := by
  have e1 : number s' 1 1 = number s 1 1 := by
    have := number_bytes (s := s') (i := 1) (j := 0) (n := 30) (m := 1) (by omega); rw [← this, ht, number_bytes (by omega)]
  have e2 : number s' 2 1 = number s 2 1 := by
    have := number_bytes (s := s') (i := 1) (j := 1) (n := 30) (m := 1) (by omega); rw [← this, ht, number_bytes (by omega)]
  have e3 : number s' 111 8 = number s 111 8 := by
    have := number_bytes (s := s') (i := 111) (j := 0) (n := 9) (m := 8) (by omega); rw [← this, hi, number_bytes (by omega)]
  have e4 : number s' 119 1 = number s 119 1 := by
    have := number_bytes (s := s') (i := 111) (j := 8) (n := 9) (m := 1) (by omega); rw [← this, hi, number_bytes (by omega)]
  exact ⟨hl, hp, by rw [e1]; exact S.side, by rw [e2]; exact S.kind, by rw [terms_congr ht]; exact S.fee,
    by rw [signs_eq, e1, e3, e4, hm]; exact (signs_eq c s L).mp S.signs, S.address, pb, pl, hq⟩

/-- A write behind the bump (SOL owed, USDC paid) keeps a stored loan. -/
theorem Stored.tail {c : Call} {L : Address} {s b : List U8} {j : Nat} (S : Stored c L s) (h1 : 120 ≤ j) (h2 : j + b.length ≤ 129) :
    Stored c L (splice s j b) := by
  have h := S.len
  have o : ∀ i n, i + n ≤ 120 → bytes (splice s j b) i n = bytes s i n := fun i n g => bytes_out (by omega) (by omega) (.inl (by omega))
  have o1 : number (splice s j b) 0 1 = number s 0 1 := by rw [number, o _ _ (by omega), number]
  refine S.change (splice_129 h h2) (o _ _ (by omega)) (o _ _ (by omega)) (o _ _ ?_) ?_ ?_ (by rw [o1]; exact S.phase) ?_
  · cases sideOf (number s 1 1) <;> simp [partyAt]
  · rw [o _ _ (by omega)]; exact S.borrower
  · rw [o _ _ (by omega)]; exact S.lender
  · rw [o1, o _ _ (by omega), o _ _ (by omega)]; exact S.maker

/-! ## The end -/

/-- Repaid, defaulted or cancelled. -/
def Ended (s : List U8) : Prop := number s 0 1 = 3 ∨ number s 0 1 = 4 ∨ number s 0 1 = 5

theorem ended_final {c : Call} {L : Address} {s : List U8} (S : Stored c L s) : (read s).phase.final = true ↔ Ended s := by
  have := S.phase
  rcases (by omega : number s 0 1 = 1 ∨ number s 0 1 = 2 ∨ number s 0 1 = 3 ∨ number s 0 1 = 4 ∨ number s 0 1 = 5) with h | h | h | h | h <;>
    simp [read, Ended, h, phaseOf, Phase.final]

/-- `ended` accepts exactly the three final phases; else error 105. -/
theorem ended_spec (st : Array U8 129#usize) :
    logic.ended st ⦃ r => (Ended st.val ∧ r = .Ok ()) ∨ (¬ Ended st.val ∧ r = .Err logic.Error.PHASE) ⦄ := by
  unfold logic.ended
  apply WP.spec_bind (index_spec st logic.PHASE (by simp)); intro p h
  rw [PHASE_val] at h
  simp only [UScalar.eq_equiv, h, logic.REPAID, logic.DEFAULTED, logic.CANCELLED, Ended]
  split_ifs <;> simp_all

/-- `finish` writes the phase and the time. -/
theorem finish_spec (st : Array U8 129#usize) (p : U8) (t : I64) :
    logic.finish st p t ⦃ r => ∃ x : U64, signed x.val = t.val ∧ r.val = splice (splice st.val 0 [p]) 39 (toBytes 8 x.val) ⦄ := by
  unfold logic.finish
  apply WP.spec_bind (update_spec st logic.PHASE p (by simp)); intro s1 h1
  simp only [lift, ok_bind]
  apply WP.spec_mono (put_spec s1 logic.ENDED_AT _ (by simp)); intro r hr
  refine ⟨IScalar.hcast .U64 t, ?_, by rw [hr, h1, PHASE_val, ENDED_AT_val]⟩
  have := IScalar.hcast_val_eq .U64 t
  unfold signed
  have h2 := t.hBounds
  split <;> scalar_tac

/-- Where the receiver of a coin is stored. -/
def receiverAt (s : List U8) (coin : Coin) : Nat :=
  if (if (read s).phase = .defaulted then coin.other else coin) = (read s).terms.lent then 79 else 47

theorem receiver_read (s : List U8) (coin : Coin) : (read s).receiver coin = number s (receiverAt s coin) 32 := by
  unfold Loan.receiver receiverAt; split_ifs <;> rfl
theorem receiverAt_cases (s : List U8) (coin : Coin) : receiverAt s coin = 79 ∨ receiverAt s coin = 47 := by
  unfold receiverAt; split_ifs <;> simp
theorem receiverAt_le (s : List U8) (coin : Coin) : receiverAt s coin + 32 ≤ 129 := by
  rcases receiverAt_cases s coin with h | h <;> omega

theorem phaseOf_defaulted (b : Nat) : phaseOf b = .defaulted ↔ b = 4 := by
  unfold phaseOf; split <;> simp_all

theorem receiver_spec (st : Array U8 129#usize) (b : U8) (hb : b.val ≤ 1) (hk' : number st.val 2 1 ≤ 1) :
    logic.receiver st b ⦃ i => i.val = receiverAt st.val (coinOf b.val) ⦄ := by
  unfold logic.receiver
  apply WP.spec_bind (index_spec st logic.PHASE (by simp)); intro p h
  rw [PHASE_val] at h
  have e : p = logic.DEFAULTED ↔ (read st.val).phase = .defaulted := by
    rw [show (read st.val).phase = phaseOf (number st.val 0 1) from rfl, phaseOf_defaulted, ← h]
    simp [UScalar.eq_equiv, logic.DEFAULTED]
  apply WP.spec_bind (Pₘ := fun q : U8 => q.val ≤ 1 ∧ coinOf q.val = if (read st.val).phase = .defaulted then (coinOf b.val).other else coinOf b.val)
  · by_cases g : p = logic.DEFAULTED
    · simp only [g, ite_true, e.mp g]
      apply WP.spec_mono (other_spec b); rintro o ⟨h1, -, h2⟩; exact ⟨h2, h1⟩
    · have g2 := fun q => g (e.mpr q)
      simp only [g, ite_false, WP.spec_ok]; exact ⟨hb, by rw [ite_eq_right g2]⟩
  rintro q ⟨h1, h2⟩
  apply WP.spec_bind (index_spec st logic.KIND (by simp)); intro k hk
  rw [KIND_val] at hk
  unfold receiverAt
  rw [← h2, show (read st.val).terms.lent = coinOf (number st.val 2 1) from rfl, ← hk]
  have e2 : q = k ↔ coinOf q.val = coinOf k.val := by
    constructor
    · intro g; rw [g]
    · intro g; apply UScalar.eq_of_val_eq
      unfold coinOf at g; split at g <;> split at g <;> simp at g <;> omega
  by_cases g : q = k
  · simp [g]
  · have g2 : ¬ coinOf q.val = coinOf k.val := fun x => g (e2.mpr x)
    simp [g, g2]

/-! ## Both payouts -/

/-- The bytes after the SOL payout, and after the USDC payout. Every other byte is as before. -/
def solPaid (s : List U8) : List U8 := splice s 120 (toBytes 8 0)
def usdcPaid (s : List U8) : List U8 := splice s 128 [1#u8]

theorem read_solPaid {s : List U8} (h : s.length = 129) : read (solPaid s) = { read s with solOwed := 0 } := by
  have hb : (toBytes 8 0).length = 8 := by simp
  simp only [read, solPaid, Loan.mk.injEq]
  refine ⟨?_, terms_out h (by simp) (.inr (by omega)), ?_, ?_, ?_, ?_, ?_, ?_, number_put (by omega) (by omega), ?_⟩
  all_goals first
    | rw [number_out (by omega) (by omega) (by omega)]
    | simp only [number_out (s := s) (b := toBytes 8 0) (j := 120) (i := 128) (n := 1) (by omega) (by omega) (.inr (by omega))]

theorem read_usdcPaid {s : List U8} (h : s.length = 129) : read (usdcPaid s) = { read s with usdcPaid := true } := by
  have hb : [1#u8].length = 1 := rfl
  simp only [read, usdcPaid, Loan.mk.injEq]
  refine ⟨?_, terms_out h (by simp) (.inr (by omega)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | (simp only [number_set _ (show 128 < s.length by omega)]; rfl) | rw [number_out (by omega) (by omega) (by omega)]

/-- A state in which the first 120 bytes are the same has the same receivers. -/
theorem receiverAt_splice {s b : List U8} {j : Nat} (h : s.length = 129) (h1 : 120 ≤ j) (h2 : j + b.length ≤ 129) (coin : Coin) :
    receiverAt (splice s j b) coin = receiverAt s coin := by
  have e1 : (read (splice s j b)).phase = (read s).phase := by
    show phaseOf _ = phaseOf _; rw [number_out (by omega) (by omega) (.inl (by omega))]
  have e2 : (read (splice s j b)).terms = (read s).terms := terms_out h h2 (.inr (by omega))
  simp only [receiverAt, e1, e2]

/-- `pay_sol`: after the end the SOL owed goes to its receiver and nothing is owed any more; before it, error 105. -/
theorem pay_sol_spec (st : Array U8 129#usize) (hk : Ended st.val → number st.val 2 1 ≤ 1) :
    logic.pay_sol st ⦃ r => (Ended st.val ∧ ∃ i x, r = (.Ok (i, x), r.2) ∧ r.2.val = solPaid st.val ∧ x.val = number st.val 120 8 ∧
        i.val = receiverAt st.val .sol) ∨ (¬ Ended st.val ∧ r = (.Err logic.Error.PHASE, st)) ⦄ := by
  have hl := st_len st
  unfold logic.pay_sol
  apply WP.spec_bind (ended_spec st); rintro r (⟨h, rfl⟩ | ⟨h, rfl⟩)
  · simp only [branch_ok, ok_bind, lift]
    have hs : (Array.to_slice st).val = st.val := by simp [Array.to_slice]
    apply WP.spec_bind (num_spec (Array.to_slice st) logic.SOL_OWED 8#usize (by rw [hs, st_len]; simp) (by simp)); intro x hx
    apply WP.spec_bind (put_spec st logic.SOL_OWED 0#u64 (by simp)); intro st1 h1
    have h1 : st1.val = solPaid st.val := by rw [h1, SOL_OWED_val]; rfl
    apply WP.spec_bind (receiver_spec st1 logic.SOL (by simp [logic.SOL]) (by
      rw [h1, solPaid, number_out (by simp) (by simp) (.inl (by omega))]; exact hk h)); intro i hi
    rw [WP.spec_ok]
    refine .inl ⟨h, i, x, rfl, h1, by simpa [hs] using hx, ?_⟩
    rw [hi, h1, solPaid, receiverAt_splice hl (by omega) (by simp)]; simp [logic.SOL, coinOf]
  · simp [h]

/-- `pay_usdc`: after the end the USDC goes to its receiver and is marked as paid; before it, error 105. -/
theorem pay_usdc_spec (st : Array U8 129#usize) (hk : Ended st.val → number st.val 2 1 ≤ 1) :
    logic.pay_usdc st ⦃ r => (Ended st.val ∧ ∃ i, r = (.Ok i, r.2) ∧ r.2.val = usdcPaid st.val ∧ i.val = receiverAt st.val .usdc) ∨
      (¬ Ended st.val ∧ r = (.Err logic.Error.PHASE, st)) ⦄ := by
  have hl := st_len st
  unfold logic.pay_usdc
  apply WP.spec_bind (ended_spec st); rintro r (⟨h, rfl⟩ | ⟨h, rfl⟩)
  · simp only [branch_ok, ok_bind]
    apply WP.spec_bind (update_spec st logic.USDC_PAID 1#u8 (by simp)); intro st1 h1
    have h1 : st1.val = usdcPaid st.val := by rw [h1, USDC_PAID_val]; rfl
    apply WP.spec_bind (receiver_spec st1 logic.USDC (by simp [logic.USDC]) (by
      rw [h1, usdcPaid, number_out (by simp) (by simp) (.inl (by omega))]; exact hk h)); intro i hi
    rw [WP.spec_ok]
    refine .inl ⟨h, i, rfl, h1, ?_⟩
    rw [hi, h1, usdcPaid, receiverAt_splice hl (by omega) (by simp)]; simp [logic.USDC, coinOf]
  · simp [h]

/-! ## The call data -/

/-- The exact length for an action, 0 if there is none. -/
def lengthOf : Nat → Nat
  | 0 => 39
  | 1 => 1
  | 2 => 31
  | 3 => 63
  | 4 => 1
  | 5 => 2
  | 6 => 1
  | _ => 0

/-- **The numbers of the errors** are those of DESIGN-V2.md, in its order. Apps rely on them, and they are fixed for ever. -/
theorem error_numbers : logic.Error.DATA = 101#u64 ∧ logic.Error.ACCOUNT = 102#u64 ∧ logic.Error.SIGNER = 103#u64 ∧ logic.Error.LOAN = 104#u64 ∧
    logic.Error.PHASE = 105#u64 ∧ logic.Error.TERMS = 106#u64 ∧ logic.Error.EARLY = 107#u64 ∧ logic.Error.AMOUNT = 108#u64 ∧ logic.Error.TOKEN = 109#u64 := by
  simp only [global_simps, and_self]

/-- What `decode` accepts. Side and kind of accept and repay are not looked at here; the stored terms decide. -/
def Decodes (d : List U8) : Prop :=
  d.length ≠ 0 ∧ d.length = lengthOf (number d 0 1) ∧ (number d 0 1 = 0 → number d 9 1 ≤ 1 ∧ number d 10 1 ≤ 1) ∧
  (number d 0 1 = 5 → number d 1 1 ≤ 1)

theorem length_spec (a : U8) : logic.length a ⦃ n => n.val = lengthOf a.val ⦄ := by
  unfold logic.length
  split <;> simp only [WP.spec_ok] <;> try rfl
  rename_i h0 h1 h2 h3 h4 h5 h6
  have : lengthOf a.val = 0 := by
    unfold lengthOf; split <;> first | rfl | (exfalso; simp only [UScalar.eq_equiv, *] at h0 h1 h2 h3 h4 h5 h6; first | exact h0 rfl | exact h1 rfl | exact h2 rfl | exact h3 rfl | exact h4 rfl | exact h5 rfl | exact h6 rfl)
  rw [this]; rfl

theorem index_slice (d : Slice U8) (i : Usize) (h : i.val < d.val.length) : Slice.index_usize d i ⦃ b => b.val = number d.val i.val 1 ⦄ := by
  apply WP.spec_mono (Slice.index_usize_spec d i h)
  intro b hb; rw [number_one h, hb, getElem!_pos d.val _ h]

/-- `decode` answers the action exactly for well-formed call data; else error 101. -/
theorem decode_spec (d : Slice U8) :
    logic.decode d ⦃ r => (Decodes d.val ∧ ∃ a, r = .Ok a ∧ a.val = number d.val 0 1) ∨ (¬ Decodes d.val ∧ r = .Err logic.Error.DATA) ⦄ := by
  have hlen : (Slice.len d).val = d.val.length := by simp [Slice.len]
  unfold logic.decode
  simp only
  split
  · rename_i g
    have : d.val.length = 0 := by rw [← hlen, g]; simp
    rw [WP.spec_ok]; exact .inr ⟨fun D => D.1 this, rfl⟩
  rename_i g
  have g : d.val.length ≠ 0 := fun e => g (UScalar.eq_of_val_eq (by rw [hlen, e]; simp))
  apply WP.spec_bind (index_slice d 0#usize (by simp; omega)); intro a ha
  have ha : a.val = number d.val 0 1 := by simpa using ha
  apply WP.spec_bind (length_spec a); intro n hn
  rw [ha] at hn
  split
  · rename_i g2
    rw [WP.spec_ok]; refine .inr ⟨fun D => ?_, rfl⟩
    have : Slice.len d = n := UScalar.eq_of_val_eq (by rw [hlen, D.2.1, hn])
    simp [this] at g2
  rename_i g2
  have g2 : d.val.length = lengthOf (number d.val 0 1) := by
    have : (Slice.len d).val = n.val := by simpa [hlen] using g2
    rw [← hlen, this, hn]
  have small : ∀ b : U8, b > 1#u8 ↔ ¬ b.val ≤ 1 := fun b => by scalar_tac
  have c0 : a = logic.CREATE ↔ number d.val 0 1 = 0 := by rw [← ha]; simp [UScalar.eq_equiv, logic.CREATE]
  have c5 : a = logic.PAY_OUT ↔ number d.val 0 1 = 5 := by rw [← ha]; simp [UScalar.eq_equiv, logic.PAY_OUT]
  by_cases h0 : number d.val 0 1 = 0
  · have h5 : ¬ number d.val 0 1 = 5 := by omega
    have hl : d.val.length = 39 := by rw [g2, h0]; rfl
    simp only [c0.mpr h0, ite_true]
    apply WP.spec_bind (index_slice d 9#usize (by simp [hl])); intro b hb
    have hb : b.val = number d.val 9 1 := by simpa using hb
    simp only [small, hb]
    split
    · rename_i q; rw [WP.spec_ok]; exact .inr ⟨fun D => q (D.2.2.1 h0).1, rfl⟩
    rename_i q1
    apply WP.spec_bind (index_slice d 10#usize (by simp [hl])); intro b hb
    have hb : b.val = number d.val 10 1 := by simpa using hb
    simp only [hb]
    split
    · rename_i q; rw [WP.spec_ok]; exact .inr ⟨fun D => q (D.2.2.1 h0).2, rfl⟩
    rename_i q2
    have e : ¬ logic.CREATE = logic.PAY_OUT := by simp [logic.CREATE, logic.PAY_OUT]
    simp only [e, ite_false, WP.spec_ok]
    exact .inl ⟨⟨g, g2, fun _ => ⟨not_not.mp q1, not_not.mp q2⟩, fun h => absurd h h5⟩, _, rfl, by rw [h0]; simp [logic.CREATE]⟩
  · have n0 : ¬ a = logic.CREATE := fun x => h0 (c0.mp x)
    simp only [n0, ite_false]
    by_cases h5 : number d.val 0 1 = 5
    · have hl : d.val.length = 2 := by rw [g2, h5]; rfl
      simp only [c5.mpr h5, ite_true]
      apply WP.spec_bind (index_slice d 1#usize (by simp [hl])); intro b hb
      have hb : b.val = number d.val 1 1 := by simpa using hb
      simp only [small, hb]
      split
      · rename_i q; rw [WP.spec_ok]; exact .inr ⟨fun D => q (D.2.2.2 h5), rfl⟩
      · rename_i q; rw [WP.spec_ok]
        exact .inl ⟨⟨g, g2, fun h => absurd h h0, fun _ => not_not.mp q⟩, _, rfl, by rw [h5]; simp [logic.PAY_OUT]⟩
    · have n5 : ¬ a = logic.PAY_OUT := fun x => h5 (c5.mp x)
      simp only [n5, ite_false, WP.spec_ok]
      exact .inl ⟨⟨g, g2, fun h => absurd h h0, fun h => absurd h h5⟩, a, rfl, ha⟩

variable {H : Type} {J : actions.Host H} {c : Call} {h : H} {d : Slice U8}

/-- A call that succeeds has well-formed call data. -/
theorem run_decodes {h' : H} (e : actions.run J h d = ok (.Ok (), h')) : Decodes d.val := by
  obtain ⟨r, h1, h2⟩ := bind_inv e
  rcases of_spec h1 (decode_spec d) with ⟨h, -⟩ | ⟨-, rfl⟩
  · exact h
  · simp at h2

/-- Which function runs. -/
theorem run_action (D : Decodes d.val) :
    (number d.val 0 1 = 0 → actions.run J h d = actions.create J h d) ∧
    (number d.val 0 1 = 1 → actions.run J h d = actions.cancel_or_claim J h logic.CANCEL) ∧
    (number d.val 0 1 = 2 → actions.run J h d = actions.accept J h d) ∧
    (number d.val 0 1 = 3 → actions.run J h d = actions.repay J h d) ∧
    (number d.val 0 1 = 4 → actions.run J h d = actions.cancel_or_claim J h 4#u8) ∧
    (number d.val 0 1 = 5 → number d.val 1 1 = 0 → actions.run J h d = actions.pay_out_sol J h) ∧
    (number d.val 0 1 = 5 → number d.val 1 1 = 1 → actions.run J h d = actions.pay_out_usdc J h) ∧
    (number d.val 0 1 = 6 → actions.run J h d = actions.refund J h) := by
  obtain ⟨r, h1, h2⟩ := ok_of_spec (decode_spec d)
  rcases h2 with ⟨-, a, rfl, ha⟩ | ⟨h, -⟩
  swap
  · exact absurd D h
  have go : ∀ n : U8, number d.val 0 1 = n.val → a = n := fun n e => UScalar.eq_of_val_eq (ha.trans e)
  have pay : ∀ n : U8, number d.val 0 1 = 5 → number d.val 1 1 = n.val → actions.run J h d = actions.pay_out J h n := by
    intro n e e1
    have hl : d.val.length = 2 := by rw [D.2.1, e]; rfl
    obtain ⟨b, g1, g2⟩ := ok_of_spec (index_slice d 1#usize (by simp [hl]))
    have : b = n := UScalar.eq_of_val_eq (by rw [g2, ← e1]; simp)
    subst this
    unfold actions.run; rw [h1, go 5#u8 (by simpa using e)]; simp only [ok_bind, branch_ok]
    change (do let i ← Slice.index_usize d 1#usize; actions.pay_out J h i) = _
    rw [g1]; simp
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e e1 => ?_, fun e e1 => ?_, fun e => ?_⟩
  · unfold actions.run; rw [h1, go 0#u8 (by simpa using e)]; simp only [ok_bind, branch_ok]; rfl
  · unfold actions.run; rw [h1, go 1#u8 (by simpa using e)]; simp only [ok_bind, branch_ok]; rw [logic.CANCEL]; rfl
  · unfold actions.run; rw [h1, go 2#u8 (by simpa using e)]; simp only [ok_bind, branch_ok]; rfl
  · unfold actions.run; rw [h1, go 3#u8 (by simpa using e)]; simp only [ok_bind, branch_ok]; rfl
  · unfold actions.run; rw [h1, go 4#u8 (by simpa using e)]; simp only [ok_bind, branch_ok]; rfl
  · rw [pay 0#u8 e (by simpa using e1)]; simp [actions.pay_out, logic.SOL]
  · rw [pay 1#u8 e (by simpa using e1)]; simp [actions.pay_out, logic.SOL]
  · unfold actions.run; rw [h1, go 6#u8 (by simpa using e)]; simp only [ok_bind, branch_ok]; rfl

/-- The bytes behind each meaning. -/
def Bytes (c : Call) (d : List U8) : Act → Prop
  | .create id b t => number d 0 1 = 0 ∧ id = number d 1 8 ∧ b = (c.canonical (c.keys 0) id).2 ∧ t = terms d 9
  | .cancel => number d 0 1 = 1
  | .accept t => number d 0 1 = 2 ∧ t = terms d 1 ∧ number d 1 1 ≤ 1 ∧ number d 2 1 ≤ 1
  | .repay t b => number d 0 1 = 3 ∧ t = terms d 1 ∧ b = number d 31 32 ∧ number d 1 1 ≤ 1 ∧ number d 2 1 ≤ 1
  | .claim => number d 0 1 = 4
  | .payOut coin => number d 0 1 = 5 ∧ coinOf (number d 1 1) = coin ∧ number d 1 1 ≤ 1
  | .refund => number d 0 1 = 6

/-- What the call data say, backwards. -/
theorem said_inv {d : List U8} {a : Act} (h : said c d = some a) : Decodes d ∧ Bytes c d a := by
  unfold said at h
  split at h <;> rename_i h1 h2
  all_goals first
    | (split at h <;> [rename_i h3; simp at h]; simp only [Option.some.injEq] at h; subst h; simp [Decodes, Bytes, h1, h2, h3, lengthOf])
    | (simp only [Option.some.injEq] at h; subst h; simp [Decodes, Bytes, h1, h2, lengthOf])
    | simp at h

/-- And forwards, for the actions whose bytes `decode` checks completely. -/
theorem said_of (D : Decodes d.val) :
    (number d.val 0 1 = 0 → said c d.val = some (.create (number d.val 1 8) (c.canonical (c.keys 0) (number d.val 1 8)).2 (terms d.val 9))) ∧
    (number d.val 0 1 = 1 → said c d.val = some .cancel) ∧
    (number d.val 0 1 = 2 → number d.val 1 1 ≤ 1 → number d.val 2 1 ≤ 1 → said c d.val = some (.accept (terms d.val 1))) ∧
    (number d.val 0 1 = 3 → number d.val 1 1 ≤ 1 → number d.val 2 1 ≤ 1 → said c d.val = some (.repay (terms d.val 1) (number d.val 31 32))) ∧
    (number d.val 0 1 = 4 → said c d.val = some .claim) ∧
    (number d.val 0 1 = 5 → said c d.val = some (.payOut (coinOf (number d.val 1 1)))) ∧
    (number d.val 0 1 = 6 → said c d.val = some .refund) := by
  obtain ⟨-, h2, h3, h4⟩ := D
  refine ⟨fun e => ?_, fun e => ?_, fun e a b => ?_, fun e a b => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;>
    rw [e] at h2 <;> simp only [lengthOf] at h2 <;> simp only [said, e, h2]
  · simp [h3 e]
  · simp [a, b]
  · simp [a, b]
  · simp [h4 e]

end Code
