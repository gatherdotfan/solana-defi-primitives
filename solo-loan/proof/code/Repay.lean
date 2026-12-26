import Cancel
/-!
# Repay, from the call data to the balances

The exact answer of the code (`repay_exact`), what a successful call did (`repay`), that a call which the specification allows succeeds
(`_works`), that the network keeps the result (`_kept`), and that an account which no loan made is refused (`_phase`).
-/
open Aeneas Aeneas.Std Result loan_core SoloLoan

namespace Code

variable {H : Type} {J : actions.Host H} {c : Call} {w : H → Ledger} {early : H → Prop} {live : Prop}
  {h h' : H} {d : Slice U8} {s : List U8} {least : Address → Nat}

/-! ## The new bytes -/

/-- If SOL was borrowed, the repayment is now the SOL that the loan owes. If USDC was borrowed, the SOL owed (the collateral) stays. -/
def owing (s : List U8) : List U8 := if (terms s 1).lent = .sol then splice s 120 (toBytes 8 (number s 19 8)) else s
/-- The bytes after the repayment. -/
def repaidAs (s : List U8) (x : Nat) : List U8 := endedAs (owing s) 3#u8 x

/-- Only the SOL owed is new. -/
theorem read_owed (hs : s.length = 129) {y : Nat} (hy : y < 2 ^ 64) : read (splice s 120 (toBytes 8 y)) = { read s with solOwed := y } := by
  have far : ∀ i n, i + n ≤ 129 → i + n ≤ 120 ∨ 128 ≤ i → number (splice s 120 (toBytes 8 y)) i n = number s i n := by
    intro i n b o; exact number_out (by simp [hs]) (by omega) (by simpa using o)
  simp only [read, terms_out hs (show 120 + (toBytes 8 y).length ≤ 129 by simp) (.inr (by omega)), number_put (show 120 + 8 ≤ s.length by omega) hy,
    far 0 1 (by omega) (by omega), far 31 8 (by omega) (by omega), far 39 8 (by omega) (by omega), far 47 32 (by omega) (by omega),
    far 79 32 (by omega) (by omega), far 111 8 (by omega) (by omega), far 119 1 (by omega) (by omega), far 128 1 (by omega) (by omega)]

theorem owing_len (hs : s.length = 129) : (owing s).length = 129 := by
  unfold owing; split
  · exact splice_129 hs (by simp)
  · exact hs

/-- What the new bytes say: exactly the new state of the specification. -/
theorem read_repaidAs (hs : s.length = 129) {x : Nat} (hx : x < 2 ^ 64) :
    read (repaidAs s x) = { read s with phase := .repaid, endedAt := signed x, solOwed :=
      if (terms s 1).lent = .sol then (terms s 1).R else (read s).solOwed } := by
  rw [repaidAs, read_endedAs (owing_len hs) _ hx, owing]
  split
  · rw [read_owed hs (number_lt (n := 8))]; rfl
  · rfl

theorem Stored.repays {L : Address} (S : Stored c L s) (x : Nat) : Stored c L (repaidAs s x) := by
  have : Stored c L (owing s) := by
    unfold owing; split
    · exact S.tail (by omega) (by simp)
    · exact S
  exact this.ends (by simp) (by simp) (by simp) x

/-! ## The rule and the code -/

/-- The call data name this loan: the same 30 bytes of terms, and the same borrower. -/
def Names (d s : List U8) : Prop := bytes s 1 30 = bytes d 1 30 ∧ bytes s 47 32 = bytes d 31 32

/-- `repay`: an active loan that the call data name ends, and the repayment is asked for; else error 105 (not active) or 106 (other terms or borrower). -/
theorem repay_spec (st : Array U8 129#usize) (d : Slice U8) (t : I64) (hd : d.val.length = 63) :
    logic.repay st d t ⦃ r =>
      (number st.val 0 1 = 2 ∧ Names d.val st.val ∧ ∃ p, ∃ x : U64, signed x.val = t.val ∧ r = (.Ok p, r.2) ∧ r.2.val = repaidAs st.val x.val ∧
        coinOf p.coin.val = (terms st.val 1).lent ∧ p.amount.val = (terms st.val 1).R) ∨
      (number st.val 0 1 ≠ 2 ∧ r = (.Err logic.Error.PHASE, st)) ∨
      (¬ Names d.val st.val ∧ r = (.Err logic.Error.TERMS, st)) ⦄ := by
  unfold logic.repay
  apply WP.spec_bind (index_spec st logic.PHASE (by simp)); intro p hp
  rw [PHASE_val] at hp
  have e : p = logic.ACTIVE ↔ number st.val 0 1 = 2 := by rw [← hp]; simp [UScalar.eq_equiv, logic.ACTIVE]
  by_cases g : p = logic.ACTIVE
  swap
  · have g2 := fun q => g (e.mpr q)
    simp only [bne_iff_ne, ne_eq, g, not_false_eq_true, ite_true, WP.spec_ok]; exact .inr (.inl ⟨g2, trivial⟩)
  simp only [g, bne_self_eq_false, Bool.false_eq_true, ite_false]
  apply WP.spec_bind (same_spec st logic.TERMS d 1#usize 30#usize (by simp) (by rw [hd]; simp)); intro b hb
  have hb : b = true ↔ bytes st.val 1 30 = bytes d.val 1 30 := by simpa using hb
  cases b
  · simp only [Bool.false_eq_true, ite_false, WP.spec_ok]; exact .inr (.inr ⟨fun q => by simpa using hb.mpr q.1, trivial⟩)
  simp only [ite_true]
  apply WP.spec_bind (same_spec st logic.BORROWER d 31#usize 32#usize (by simp) (by rw [hd]; simp)); intro b hb2
  have hb2 : b = true ↔ bytes st.val 47 32 = bytes d.val 31 32 := by simpa using hb2
  cases b
  · simp only [Bool.false_eq_true, ite_false, WP.spec_ok]; exact .inr (.inr ⟨fun q => by simpa using hb2.mpr q.2, trivial⟩)
  simp only [ite_true]
  apply WP.spec_bind (index_spec st logic.KIND (by simp)); intro k hk
  rw [KIND_val] at hk
  have hk : coinOf k.val = (terms st.val 1).lent := by rw [hk]; rfl
  simp only [lift, ok_bind]
  have hs : (Array.to_slice st).val = st.val := by simp [Array.to_slice]
  apply WP.spec_bind (num_spec (Array.to_slice st) logic.REPAYMENT 8#usize (by rw [hs, st_len]; simp) (by simp)); intro y hy
  have hy : y.val = number st.val 19 8 := by simpa [hs] using hy
  apply WP.spec_bind (Pₘ := fun st1 : Array U8 129#usize => st1.val = owing st.val)
  · unfold owing; rw [← hk]
    by_cases q : k = logic.SOL
    · simp only [q, ite_true, coinOf_sol.mp rfl]
      apply WP.spec_mono (put_spec st logic.SOL_OWED y (by simp)); intro r hr; rw [hr, hy, SOL_OWED_val]
    · have q2 := fun z => q (coinOf_sol.mpr z)
      rw [ite_eq_right q, ite_eq_right q2, WP.spec_ok]
  intro st1 h1
  apply WP.spec_bind (finish_spec st1 logic.REPAID t); rintro r ⟨x, h2, h3⟩
  rw [WP.spec_ok]
  exact .inl ⟨e.mp g, ⟨hb.mp rfl, hb2.mp rfl⟩, _, x, h2, rfl, by rw [h3, h1, logic.REPAID]; rfl, hk, hy⟩

/-- **The code, exactly.** Six accounts; the first signed; the third is U; the loan is active and named by the call data; and the signer can bring the
repayment. Then the repayment is in the loan, and the loan is marked as repaid, now. -/
theorem repay_exact (N : Solana J c w) (V : live → Live J c w early) (h : H) (d : Slice U8) (hd : d.val.length = 63) (hL : c.Holder (c.keys 1)) (F : (w h).Fits) (E : live → early h)
    (W : live → ∀ s, (w h).acc (c.keys 1) = .loan s → (terms s 1).lent = .usdc → (terms s 1).R ≠ 0 → (w h).acc (c.keys 0) = .wallet) :
    Exact live (actions.repay J h d)
      (c.count = 6 ∧ c.signed (c.keys 0) ∧ c.keys 2 = c.ata (c.keys 1) ∧ ∃ s, (w h).acc (c.keys 1) = .loan s ∧ s.length = 129 ∧ number s 0 1 = 2 ∧
        Names d.val s ∧ Brings c (w h) (terms s 1).lent (c.keys 1) (c.keys 0) (c.keys 3) (terms s 1).R)
      (fun h' => ∃ s x, (w h).acc (c.keys 1) = .loan s ∧ x < 2 ^ 64 ∧ signed x = c.now ∧
        w h' = ((w h).bring c (terms s 1).lent (c.keys 1) (c.keys 0) (c.keys 3) (terms s 1).R).write (c.keys 1) (repaidAs s x)) := by
  unfold actions.repay
  check count_reads N V h 6#usize
  · intro hc; simpa using hc.1
  rintro - hn -
  have hn : c.count = 6 := by simpa using hn
  check signed_reads N V h 0#usize (by simp [hn])
  · intro hc; simpa using hc.2.1
  rintro - hg -
  rw [v0] at hg
  check load_reads N V h 1#usize (by simp [hn])
  · rintro ⟨-, -, -, s, a, b, -⟩; exact ⟨s, by simpa using a, b⟩
  rintro st - hst
  check usdc_account_reads N V h 2#usize 1#usize (by simp [hn]) (by simp [hn]) (fun _ => by simpa using hL)
  · intro hc; simpa using hc.2.2.1
  rintro - hU -
  have hs := hst
  rw [v1] at hs
  check now_reads N V h logic.Error.PHASE
  · intro _; trivial
  rintro t - ht
  refine Exact.pure (repay_spec st d t hd) ?_
  rw [ht]
  rintro ⟨r, st1⟩ (⟨h1, h2, p, x, h3, e, h4, h5, h6⟩ | ⟨h1, e⟩ | ⟨h1, e⟩)
  · cases e; simp only at h4
    simp only [Std.uncurry, branch_ok, ok_bind]
    act bring_exact N V h p 0#usize 3#usize 1#usize 2#usize (by simp [hn]) (by simp [hn]) (by simp [hn]) (by simp [hn]) (by simpa using hL) hU F E
      (by rw [h5, h6, v0]; exact fun lv => W lv _ hs)
    · rintro ⟨-, -, -, s, a, -, -, -, b⟩; rw [hs] at a; cases a
      rw [h5, h6, v0, v1, v3]; exact b
    rintro g1 hc ⟨w1, -⟩
    rw [h5, h6, v0, v1, v3] at hc w1
    have hs1 : (w g1).acc (c.keys (1#usize).val) = .loan st.val := by rw [w1, v1, bring_loan (by simp [hs])]; exact hs
    refine Exact.last (save_exact N V g1 1#usize (by simp [hn]) st1 hs1 (st_len st)) (fun _ => trivial) ?_
    rintro g2 - ⟨w2, -⟩
    exact ⟨⟨hn, hg, by simpa using hU, _, hs, st_len st, h1, h2, hc⟩, _, x.val, hs, by scalar_tac, h3, by rw [w2, w1, v1, h4]⟩
  · cases e; simp only [Std.uncurry, branch_err, residual_err, ok_bind]
    refine Exact.no ?_; rintro - ⟨-, -, -, s, a, -, b, -⟩; rw [hs] at a; cases a; exact h1 b
  · cases e; simp only [Std.uncurry, branch_err, residual_err, ok_bind]
    refine Exact.no ?_; rintro - ⟨-, -, -, s, a, -, -, b, -⟩; rw [hs] at a; cases a; exact h1 b

/-- Call data that start with 3 and are accepted have 63 bytes. -/
theorem repay_len (D : Decodes d.val) (h3 : number d.val 0 1 = 3) : d.val.length = 63 := by rw [D.2.1, h3]; rfl

/-! ## The theorems -/

/-- **(S)** The payer signed and paid exactly the repayment into the loan. -/
theorem repay (N : Solana J c w) (P : Possible c (w h)) (S : Sound c (w h) (c.keys 1)) (hd : number d.val 0 1 = 3)
    (e : actions.run J h d = ok (.Ok (), h')) :
    c.count = 6 ∧ c.signed (c.keys 0) ∧ c.keys 2 = c.ata (c.keys 1) ∧
    ∃ t b, said c d.val = some (.repay t b) ∧ Did c (w h) (w h') (c.keys 1) (c.keys 3) (c.keys 0) (.repay t b) := by
  obtain ⟨s, hs, S⟩ := S
  have D := run_decodes e
  rw [(run_action D).2.2.2.1 hd] at e
  obtain ⟨⟨hn, hg, hu, s', a, -, hp, ⟨n1, n2⟩, hb⟩, s2, x, a2, hx, ht, hw⟩ :=
    (repay_exact (live := False) (early := fun _ => True) N False.elim h d (repay_len D hd) (.inr S.address) P.fits False.elim False.elim).1 h' e
  rw [hs] at a a2; cases a; cases a2
  have d1 : number d.val 1 1 = number s 1 1 := by
    rw [← number_bytes (s := d.val) (i := 1) (j := 0) (n := 30) (by omega), ← n1, number_bytes (by omega)]
  have d2 : number d.val 2 1 = number s 2 1 := by
    rw [← number_bytes (s := d.val) (i := 1) (j := 1) (n := 30) (by omega), ← n1, number_bytes (by omega)]
  refine ⟨hn, hg, hu, _, _, (said_of D).2.2.2.1 hd (d1 ▸ S.side) (d2 ▸ S.kind), ?_⟩
  rw [← terms_congr n1]
  have b1 : number d.val 31 32 = (read s).borrower := by rw [number, ← n2]; rfl
  rw [b1, hw]
  refine (Moved.bring N P S.address (N.address 0 (by omega)) hg hb).did S.address ?_ (by simp) (S.repays x)
  have h2 : (read s).phase = .active := by simp [read, hp, phaseOf]
  have h3 : (read s).terms = terms s 1 := rfl
  simp only [rule, view, hs, Loan.act, h2, h3, and_self, ite_true, read_repaidAs S.len hx, ht]

/-- **(C)** Anybody who has the repayment can pay it; nothing of the lender is needed. -/
theorem repay_works (N : Solana J c w) (V : Live J c w early) {t : Terms} {b : Key} (P : Possible c (w h)) (E : early h)
    (hs : (w h).acc (c.keys 1) = .loan s) (S : Stored c (c.keys 1) s) (hd : said c d.val = some (.repay t b))
    (spec : (step (le c.treasury) (view c (w h) (c.keys 1)) (le (c.keys 0)) (.repay t b)).isSome)
    (hc : c.count = 6) (sg : c.signed (c.keys 0)) (hu : c.keys 2 = c.ata (c.keys 1))
    (pay : CanPay c (w h) t.lent (c.keys 0) (c.keys 3) t.R) : ∃ h', actions.run J h d = ok (.Ok (), h') := by
  obtain ⟨D, h1, ht, hb, d1, d2⟩ := said_inv hd
  have hl := repay_len D h1
  obtain ⟨s', ms, v, h2, h3⟩ := step_inv spec
  simp only [rule, view, hs, Loan.act] at h2
  split at h2
  swap
  · simp at h2
  rename_i g
  obtain ⟨g1, g2, g3⟩ := g
  simp only [Option.some.injEq, Prod.mk.injEq] at h2; obtain ⟨-, rfl⟩ := h2
  have g2 : t = terms s 1 := g2
  rw [(run_action D).2.2.2.1 h1]
  refine (repay_exact (live := True) N (fun _ => V) h d hl (.inr S.address) P.fits (fun _ => E) ?_).2 trivial ⟨hc, sg, hu, s, hs, S.len, phase_active g1, ⟨?_, ?_⟩, ?_⟩
  · intro _ s2 a k r
    rw [hs] at a; cases a
    rw [g2, k] at pay; exact (pay.resolve_left r).1
  · exact (terms_eq (by rw [S.len]; omega) (by omega) S.side S.kind d1 d2).mp (g2.symm.trans ht)
  · exact le_inj (by rw [bytes_len (by rw [S.len]; omega), bytes_len (by omega)]) (g3.symm.trans hb)
  · rw [← g2]; exact brings_of_move (moves_head h3) pay

/-- **(K)** The loan only gains. A payer of SOL ends with nothing or with the minimum of a wallet. -/
theorem repay_kept (N : Solana J c w) (P : Possible c (w h)) (S : Sound c (w h) (c.keys 1)) (hd : number d.val 0 1 = 3)
    (e : actions.run J h d = ok (.Ok (), h')) (hL : least (c.keys 1) ≤ (w h).sol (c.keys 1))
    (hS : (w h').sol (c.keys 0) = 0 ∨ least (c.keys 0) ≤ (w h').sol (c.keys 0)) : RentRule least (w h) (w h') := by
  obtain ⟨s, hs, S⟩ := S
  have D := run_decodes e
  rw [(run_action D).2.2.2.1 hd] at e
  obtain ⟨⟨-, hg, -⟩, s2, x, -, -, -, hw⟩ :=
    (repay_exact (live := False) (early := fun _ => True) N False.elim h d (repay_len D hd) (.inr S.address) P.fits False.elim False.elim).1 h' e
  have ne : c.keys 0 ≠ c.keys 1 := ((signer_person N hg).2 _ S.address).1
  intro k
  by_cases a : k = c.keys 0
  · subst a; exact hS.imp id .inl
  rw [hw, write_sol]; unfold Ledger.bring; split
  · exact .inr (.inr rfl)
  split
  · simp only [Ledger.paySol]
    by_cases b : k = c.keys 1
    · subst b; rw [move_to _ _ ne]; omega
    · exact .inr (.inr (move_ne _ _ a b))
  · rw [payUsdc_sol]; exact .inr (.inr rfl)

/-- **(Z)** An account that is no active loan is refused, whatever it holds. -/
theorem repay_phase (N : Solana J c w) (hd : number d.val 0 1 = 3) (e : actions.run J h d = ok (.Ok (), h')) :
    ∃ s, (w h).acc (c.keys 1) = .loan s ∧ s.length = 129 ∧ number s 0 1 = 2 := by
  by_contra no
  have D := run_decodes e
  suffices g : Exact False (actions.run J h d) False (fun _ => True) from (g.1 h' e).1
  have V : False → Live J c w (fun _ => True) := False.elim
  rw [(run_action D).2.2.2.1 hd]
  unfold actions.repay
  check count_reads N V h 6#usize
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
  check now_reads N V h logic.Error.PHASE
  · exact False.elim
  rintro t - -
  refine Exact.pure (repay_spec st d t (repay_len D hd)) ?_
  rintro ⟨r, st1⟩ (⟨h1, -⟩ | ⟨-, e⟩ | ⟨-, e⟩)
  · exact absurd ⟨_, by simpa using hst, st_len st, h1⟩ no
  · cases e; simp only [Std.uncurry, branch_err, residual_err, ok_bind]; exact Exact.no fun g => g.elim
  · cases e; simp only [Std.uncurry, branch_err, residual_err, ok_bind]; exact Exact.no fun g => g.elim

end Code
