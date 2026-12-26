import Cancel
/-!
# Claim, from the call data to the balances

The exact answer of the code (`claim_exact`), what a successful call did (`claim`), that a call which the specification allows succeeds
(`_works`), that the network keeps the result (`_kept`), and that an account which no loan made is refused (`_phase`).
-/
open Aeneas Aeneas.Std Result loan_core SoloLoan

namespace Code

variable {H : Type} {J : actions.Host H} {c : Call} {w : H → Ledger} {early : H → Prop} {live : Prop}
  {h h' : H} {d : Slice U8} {s : List U8} {least : Address → Nat}

/-! ## The rule and the code -/

/-- `claim`: an active loan of the signer ends after its deadline; else error 105 (not active), 102 (not the lender) or 107 (too early). -/
theorem claim_spec (st : Array U8 129#usize) (k : Array U8 32#usize) (t : I64) :
    logic.claim st k t ⦃ r =>
      (number st.val 0 1 = 2 ∧ k.val = bytes st.val 79 32 ∧ signed (number st.val 31 8) ≤ t.val ∧
        ∃ x : U64, signed x.val = t.val ∧ r = (.Ok (), r.2) ∧ r.2.val = endedAs st.val 4#u8 x.val) ∨
      (number st.val 0 1 ≠ 2 ∧ r = (.Err logic.Error.PHASE, st)) ∨
      (k.val ≠ bytes st.val 79 32 ∧ r = (.Err logic.Error.ACCOUNT, st)) ∨
      (t.val < signed (number st.val 31 8) ∧ r = (.Err logic.Error.EARLY, st)) ⦄ := by
  unfold logic.claim
  apply WP.spec_bind (index_spec st logic.PHASE (by simp)); intro p hp
  rw [PHASE_val] at hp
  have e : p = logic.ACTIVE ↔ number st.val 0 1 = 2 := by rw [← hp]; simp [UScalar.eq_equiv, logic.ACTIVE]
  by_cases g : p = logic.ACTIVE
  swap
  · have g2 := fun q => g (e.mpr q)
    simp only [bne_iff_ne, ne_eq, g, not_false_eq_true, ite_true, WP.spec_ok]; exact .inr (.inl ⟨g2, trivial⟩)
  simp only [g, bne_self_eq_false, Bool.false_eq_true, ite_false, lift, ok_bind]
  have hk : (Array.to_slice k).val = k.val := by simp [Array.to_slice]
  have hs : (Array.to_slice st).val = st.val := by simp [Array.to_slice]
  apply WP.spec_bind (same_spec st logic.LENDER (Array.to_slice k) 0#usize 32#usize (by simp) (by rw [hk]; simp))
  intro b hb
  have hb : b = true ↔ k.val = bytes st.val 79 32 := by
    rw [hb, hk, LENDER_val]
    have : bytes k.val (0#usize).val (32#usize).val = k.val := by have := bytes_all (s := k.val); simpa using this
    rw [this]; exact eq_comm
  cases b
  · simp only [Bool.false_eq_true, ite_false, WP.spec_ok]; exact .inr (.inr (.inl ⟨fun q => by simpa using hb.mpr q, trivial⟩))
  simp only [ite_true]
  apply WP.spec_bind (num_spec (Array.to_slice st) logic.DEADLINE 8#usize (by rw [hs, st_len]; simp) (by simp)); intro x hx
  have hx : (UScalar.hcast .I64 x).val = signed (number st.val 31 8) := by
    have hx : x.val = number st.val 31 8 := by simpa [hs] using hx
    have := UScalar.hcast_val_eq .I64 x
    have b : x.val < 2 ^ 64 := by scalar_tac
    rw [← hx, this]; show Int.bmod x.val (2 ^ 64) = _
    unfold signed Int.bmod; dsimp only; split <;> split <;> omega
  by_cases q : t < UScalar.hcast .I64 x
  · have q2 : t.val < signed (number st.val 31 8) := by rw [← hx]; scalar_tac
    simp only [q, ite_true, WP.spec_ok]; exact .inr (.inr (.inr ⟨q2, trivial⟩))
  · have q2 : signed (number st.val 31 8) ≤ t.val := by rw [← hx]; scalar_tac
    simp only [q, ite_false]
    apply WP.spec_bind (finish_spec st logic.DEFAULTED t); rintro r ⟨x, h1, h2⟩
    rw [WP.spec_ok]
    exact .inl ⟨e.mp g, hb.mp rfl, q2, x, h1, rfl, by rw [h2, logic.DEFAULTED]; rfl⟩

/-- **The code, exactly.** Two accounts; the first signed and is the lender of the active loan in the second, and the deadline is reached. Then the
loan is marked as defaulted, now. -/
theorem claim_exact (N : Solana J c w) (V : live → Live J c w early) (h : H) :
    Exact live (actions.cancel_or_claim J h 4#u8)
      (c.count = 2 ∧ c.signed (c.keys 0) ∧ ∃ s, (w h).acc (c.keys 1) = .loan s ∧ s.length = 129 ∧ number s 0 1 = 2 ∧
        c.keys 0 = bytes s 79 32 ∧ signed (number s 31 8) ≤ c.now)
      (fun h' => ∃ s x, (w h).acc (c.keys 1) = .loan s ∧ x < 2 ^ 64 ∧ signed x = c.now ∧ w h' = (w h).write (c.keys 1) (endedAs s 4#u8 x)) := by
  unfold actions.cancel_or_claim
  check count_reads N V h 2#usize
  · intro hc; simpa using hc.1
  rintro - hn -
  have hn : c.count = 2 := by simpa using hn
  check signed_reads N V h 0#usize (by simp [hn])
  · intro hc; simpa using hc.2.1
  rintro - hg -
  rw [v0] at hg
  check load_reads N V h 1#usize (by simp [hn])
  · rintro ⟨-, -, s, a, b, -⟩; exact ⟨s, by simpa using a, b⟩
  rintro st - hst
  rw [v1] at hst
  have no : ¬ 4#u8 = logic.CANCEL := by simp [logic.CANCEL]
  simp only [no, ite_false]
  refine Exact.read (Q := fun k => k.val = c.keys 0) (fun k e => by simpa using N.key h _ k e) (fun lv => (V lv).key h _ (by simp [hn])) ?_
  intro k hk
  check now_reads N V h logic.Error.PHASE
  · intro _; trivial
  rintro t - ht
  refine Exact.pure (claim_spec st k t) ?_
  rw [hk, ht]
  rintro ⟨r, st1⟩ (⟨h1, h2, h6, x, h3, e, h4⟩ | ⟨h1, e⟩ | ⟨h1, e⟩ | ⟨h1, e⟩)
  · cases e; simp only at h4
    simp only [Std.uncurry, branch_ok, ok_bind]
    refine Exact.last (save_exact N V h 1#usize (by simp [hn]) st1 (s := st.val) (by simpa using hst) (st_len st)) (fun _ => trivial) ?_
    rintro h' - ⟨h5, -⟩
    exact ⟨⟨hn, hg, _, hst, st_len st, h1, h2, h6⟩, _, x.val, hst, by scalar_tac, h3, by rw [h5, v1, h4]⟩
  · cases e; simp only [Std.uncurry, branch_err, residual_err, ok_bind]
    refine Exact.no ?_; rintro - ⟨-, -, s, a, -, b, -⟩; rw [hst] at a; cases a; exact h1 b
  · cases e; simp only [Std.uncurry, branch_err, residual_err, ok_bind]
    refine Exact.no ?_; rintro - ⟨-, -, s, a, -, -, b, -⟩; rw [hst] at a; cases a; exact h1 b
  · cases e; simp only [Std.uncurry, branch_err, residual_err, ok_bind]
    refine Exact.no ?_; rintro - ⟨-, -, s, a, -, -, -, b⟩; rw [hst] at a; cases a; omega

/-! ## The theorems -/

/-- **(S)** Only the lender can do it, after the deadline of an active loan. No money moves. -/
theorem claim (N : Solana J c w) (P : Possible c (w h)) (S : Sound c (w h) (c.keys 1)) (hd : said c d.val = some .claim)
    (e : actions.run J h d = ok (.Ok (), h')) :
    c.count = 2 ∧ c.signed (c.keys 0) ∧ ∀ source, Did c (w h) (w h') (c.keys 1) source (c.keys 0) .claim := by
  obtain ⟨s, hs, S⟩ := S
  obtain ⟨D, h1⟩ := said_inv hd
  rw [(run_action D).2.2.2.2.1 h1] at e
  obtain ⟨⟨hn, hg, s', a, -, hp, hm, hq⟩, s2, x, a2, hx, ht, hw⟩ := (claim_exact (live := False) (early := fun _ => True) N False.elim h).1 h' e
  rw [hs] at a a2; cases a; cases a2
  refine ⟨hn, hg, fun source => ?_⟩
  rw [hw]
  refine (Moved.none P source).did S.address ?_ (by simp) (S.ends (by simp) (by simp) (by simp) x)
  have h2 : (read s).phase = .active := by simp [read, hp, phaseOf]
  have h3 : le (c.keys 0) = (read s).lender := by rw [hm]; rfl
  have h4 : (read s).deadline ≤ c.now := hq
  simp only [rule, view, hs, Loan.act, h2, h3, h4, and_self, ite_true, read_endedAs S.len _ hx, ht]; rfl

/-- **(C)** Two accounts and one signature are enough. -/
theorem claim_works (N : Solana J c w) (V : Live J c w early) (_P : Possible c (w h)) (hs : (w h).acc (c.keys 1) = .loan s) (S : Stored c (c.keys 1) s)
    (hd : said c d.val = some .claim) (spec : (step (le c.treasury) (view c (w h) (c.keys 1)) (le (c.keys 0)) .claim).isSome)
    (hc : c.count = 2) (sg : c.signed (c.keys 0)) : ∃ h', actions.run J h d = ok (.Ok (), h') := by
  obtain ⟨D, h1⟩ := said_inv hd
  rw [(run_action D).2.2.2.2.1 h1]
  refine (claim_exact (live := True) N (fun _ => V) h).2 trivial ⟨hc, sg, s, hs, S.len, ?_⟩
  obtain ⟨s', ms, v, h2, -⟩ := step_inv spec
  simp only [rule, view, hs, Loan.act] at h2
  split at h2
  · rename_i g
    exact ⟨phase_active g.1, (same_person (N.address 0 (by omega)) (by rw [S.len]; omega)).mp g.2.1, g.2.2⟩
  · simp at h2

/-- **(K)** No lamports move, so the network has nothing to refuse. -/
theorem claim_kept (N : Solana J c w) (_P : Possible c (w h)) (_S : Sound c (w h) (c.keys 1)) (hd : said c d.val = some .claim)
    (e : actions.run J h d = ok (.Ok (), h')) : RentRule least (w h) (w h') := by
  obtain ⟨D, h1⟩ := said_inv hd
  rw [(run_action D).2.2.2.2.1 h1] at e
  obtain ⟨-, s, x, -, -, -, hw⟩ := (claim_exact (live := False) (early := fun _ => True) N False.elim h).1 h' e
  rw [hw]; exact rent_write _

/-- **(Z)** An account that is no active loan is refused, whatever it holds. -/
theorem claim_phase (N : Solana J c w) (hd : said c d.val = some .claim) (e : actions.run J h d = ok (.Ok (), h')) :
    ∃ s, (w h).acc (c.keys 1) = .loan s ∧ s.length = 129 ∧ number s 0 1 = 2 := by
  obtain ⟨D, h1⟩ := said_inv hd
  rw [(run_action D).2.2.2.2.1 h1] at e
  obtain ⟨⟨-, -, s, a, b, g, -⟩, -⟩ := (claim_exact (live := False) (early := fun _ => True) N False.elim h).1 h' e
  exact ⟨s, a, b, g⟩

end Code
