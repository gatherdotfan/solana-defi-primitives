import Step
/-!
# Cancel, from the call data to the balances

Also here, because claim and repay need it too: the bytes of a loan that ends (`endedAs`).
The exact answer of the code (`_exact`), what a successful call did, that a call which the specification allows succeeds
(`_works`), that the network keeps the result (`_kept`), and that an account which no loan made is refused (`_phase`).
-/
open Aeneas Aeneas.Std Result loan_core SoloLoan

namespace Code

variable {H : Type} {J : actions.Host H} {c : Call} {w : H → Ledger} {early : H → Prop} {live : Prop}
  {h h' : H} {d : Slice U8} {s : List U8} {least : Address → Nat}

/-! ## A loan ends -/

/-- The bytes after the end: a new phase, and the time as 8 bytes. Every other byte is as before. -/
def endedAs (s : List U8) (p : U8) (x : Nat) : List U8 := splice (splice s 0 [p]) 39 (toBytes 8 x)

/-- What the new bytes say: only the phase and the time of the end are new. -/
theorem read_endedAs (hs : s.length = 129) (p : U8) {x : Nat} (hx : x < 2 ^ 64) :
    read (endedAs s p x) = { read s with phase := phaseOf p.val, endedAt := signed x } := by
  have h1 : (splice s 0 [p]).length = 129 := splice_129 hs (by simp)
  have far : ∀ i n, 1 ≤ i → i + n ≤ 129 → i + n ≤ 39 ∨ 47 ≤ i → number (endedAs s p x) i n = number s i n := by
    intro i n a b o
    rw [endedAs, number_out (by simp [h1]) (by omega) (by simpa using o), number_out (by simp [hs]) (by omega) (.inr (by simpa using a))]
  have ht : terms (endedAs s p x) 1 = terms s 1 := by
    simp only [terms]; rw [far, far, far, far, far, far] <;> omega
  have h0 : number (endedAs s p x) 0 1 = p.val := by
    rw [endedAs, number_out (by simp [h1]) (by omega) (.inl (by omega)), number_set _ (by omega)]
  have h39 : number (endedAs s p x) 39 8 = x := by rw [endedAs, number_put (by omega) hx]
  simp only [read, h0, h39, ht, far 31 8 (by omega) (by omega) (by omega), far 47 32 (by omega) (by omega) (by omega),
    far 79 32 (by omega) (by omega) (by omega), far 111 8 (by omega) (by omega) (by omega), far 119 1 (by omega) (by omega) (by omega),
    far 120 8 (by omega) (by omega) (by omega), far 128 1 (by omega) (by omega) (by omega)]

/-- A loan that ends is still a proper loan. Only an open offer may be cancelled (5): there both parties are the maker. -/
theorem Stored.ends {L : Address} (S : Stored c L s) {p : U8} (h3 : 3 ≤ p.val) (h5 : p.val ≤ 5) (hq : p.val = 5 → number s 0 1 = 1) (x : Nat) :
    Stored c L (endedAs s p x) := by
  have hs := S.len
  have h1 : (splice s 0 [p]).length = 129 := splice_129 hs (by simp)
  have far : ∀ i n, 1 ≤ i → i + n ≤ 129 → i + n ≤ 39 ∨ 47 ≤ i → bytes (endedAs s p x) i n = bytes s i n := by
    intro i n a b o
    rw [endedAs, bytes_out (by simp [h1]) (by omega) (by simpa using o), bytes_out (by simp [hs]) (by omega) (.inr (by simpa using a))]
  have h0 : number (endedAs s p x) 0 1 = p.val := by
    rw [endedAs, number_out (by simp [h1]) (by omega) (.inl (by omega)), number_set _ (by omega)]
  have b := far 47 32 (by omega) (by omega) (by omega)
  have l := far 79 32 (by omega) (by omega) (by omega)
  refine S.change (splice_129 h1 (by simp)) (far _ _ (by omega) (by omega) (by omega)) (far _ _ (by omega) (by omega) (by omega)) ?_
    (b ▸ S.borrower) (l ▸ S.lender) (by omega) ?_
  · cases sideOf (number s 1 1)
    · exact b
    · exact l
  · rw [h0, b, l]; intro g; exact S.maker (.inl (hq (by omega)))

/-- The listed address is the stored one exactly when the numbers of the specification are equal. -/
theorem same_person {k : Address} (hk : k.length = 32) {i : Nat} (hi : i + 32 ≤ s.length) : le k = number s i 32 ↔ k = bytes s i 32 :=
  ⟨fun e => le_inj (by rw [hk, bytes_len hi]) e, fun e => by rw [e, number]⟩

/-- The phase of the specification is the byte. -/
theorem phase_opened (g : (read s).phase = .opened) : number s 0 1 = 1 := by
  have g : phaseOf (number s 0 1) = .opened := g
  unfold phaseOf at g; split at g <;> simp_all
theorem phase_active (g : (read s).phase = .active) : number s 0 1 = 2 := by
  have g : phaseOf (number s 0 1) = .active := g
  unfold phaseOf at g; split at g <;> simp_all

/-- No lamports move, so the network has nothing to refuse. -/
theorem rent_write {l : Ledger} {L : Address} (s : List U8) : RentRule least l (l.write L s) := fun _ => .inr (.inr rfl)

/-! ## The rule and the code -/

/-- `cancel`: an open offer of the signer ends; else error 105 (not open) or 102 (not the maker). -/
theorem cancel_spec (st : Array U8 129#usize) (k : Array U8 32#usize) (t : I64) :
    logic.cancel st k t ⦃ r =>
      (number st.val 0 1 = 1 ∧ k.val = bytes st.val (partyAt (read st.val).terms.side) 32 ∧
        ∃ x : U64, signed x.val = t.val ∧ r = (.Ok (), r.2) ∧ r.2.val = endedAs st.val 5#u8 x.val) ∨
      (number st.val 0 1 ≠ 1 ∧ r = (.Err logic.Error.PHASE, st)) ∨
      (k.val ≠ bytes st.val (partyAt (read st.val).terms.side) 32 ∧ r = (.Err logic.Error.ACCOUNT, st)) ⦄ := by
  unfold logic.cancel
  apply WP.spec_bind (index_spec st logic.PHASE (by simp)); intro p hp
  rw [PHASE_val] at hp
  have e : p = logic.OPEN ↔ number st.val 0 1 = 1 := by rw [← hp]; simp [UScalar.eq_equiv, logic.OPEN]
  by_cases g : p = logic.OPEN
  swap
  · have g2 := fun q => g (e.mpr q)
    simp only [bne_iff_ne, ne_eq, g, not_false_eq_true, ite_true, WP.spec_ok]; exact .inr (.inl ⟨g2, trivial⟩)
  simp only [g, bne_self_eq_false, Bool.false_eq_true, ite_false]
  apply WP.spec_bind (maker_spec st); intro i hi
  simp only [lift, ok_bind]
  have hk : (Array.to_slice k).val = k.val := by simp [Array.to_slice]
  apply WP.spec_bind (same_spec st i (Array.to_slice k) 0#usize 32#usize (by rw [hi]; simpa using partyAt_le _) (by rw [hk]; simp))
  intro b hb
  have hb : b = true ↔ k.val = bytes st.val (partyAt (read st.val).terms.side) 32 := by
    rw [hb, hk, hi]
    have : bytes k.val (0#usize).val (32#usize).val = k.val := by have := bytes_all (s := k.val); simpa using this
    rw [this]; exact eq_comm
  cases b
  · simp only [Bool.false_eq_true, ite_false, WP.spec_ok]; exact .inr (.inr ⟨fun q => by simpa using hb.mpr q, trivial⟩)
  · simp only [ite_true]
    apply WP.spec_bind (finish_spec st logic.CANCELLED t); rintro r ⟨x, h1, h2⟩
    rw [WP.spec_ok]
    exact .inl ⟨e.mp g, hb.mp rfl, x, h1, rfl, by rw [h2, logic.CANCELLED]; rfl⟩

/-- **The code, exactly.** Two accounts; the first signed and is the maker of the open offer in the second. Then the offer is marked as cancelled, now. -/
theorem cancel_exact (N : Solana J c w) (V : live → Live J c w early) (h : H) :
    Exact live (actions.cancel_or_claim J h logic.CANCEL)
      (c.count = 2 ∧ c.signed (c.keys 0) ∧ ∃ s, (w h).acc (c.keys 1) = .loan s ∧ s.length = 129 ∧ number s 0 1 = 1 ∧
        c.keys 0 = bytes s (partyAt (read s).terms.side) 32)
      (fun h' => ∃ s x, (w h).acc (c.keys 1) = .loan s ∧ x < 2 ^ 64 ∧ signed x = c.now ∧ w h' = (w h).write (c.keys 1) (endedAs s 5#u8 x)) := by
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
  simp only [ite_true]
  refine Exact.read (Q := fun k => k.val = c.keys 0) (fun k e => by simpa using N.key h _ k e) (fun lv => (V lv).key h _ (by simp [hn])) ?_
  intro k hk
  check now_reads N V h logic.Error.PHASE
  · intro _; trivial
  rintro t - ht
  refine Exact.pure (cancel_spec st k t) ?_
  rw [hk]
  rintro ⟨r, st1⟩ (⟨h1, h2, x, h3, e, h4⟩ | ⟨h1, e⟩ | ⟨h1, e⟩)
  · cases e; simp only at h4
    simp only [Std.uncurry, branch_ok, ok_bind]
    refine Exact.last (save_exact N V h 1#usize (by simp [hn]) st1 (s := st.val) (by simpa using hst) (st_len st)) (fun _ => trivial) ?_
    rintro h' - ⟨h5, -⟩
    exact ⟨⟨hn, hg, _, hst, st_len st, h1, h2⟩, _, x.val, hst, by scalar_tac, by rw [h3, ht], by rw [h5, v1, h4]⟩
  · cases e; simp only [Std.uncurry, branch_err, residual_err, ok_bind]
    refine Exact.no ?_; rintro - ⟨-, -, s, a, -, b, -⟩; rw [hst] at a; cases a; exact h1 b
  · cases e; simp only [Std.uncurry, branch_err, residual_err, ok_bind]
    refine Exact.no ?_; rintro - ⟨-, -, s, a, -, -, b⟩; rw [hst] at a; cases a; exact h1 b

/-! ## The theorems -/

/-- **(S)** Only the maker can do it, while the offer is open. No money moves. -/
theorem cancel (N : Solana J c w) (P : Possible c (w h)) (S : Sound c (w h) (c.keys 1)) (hd : said c d.val = some .cancel)
    (e : actions.run J h d = ok (.Ok (), h')) :
    c.count = 2 ∧ c.signed (c.keys 0) ∧ ∀ source, Did c (w h) (w h') (c.keys 1) source (c.keys 0) .cancel := by
  obtain ⟨s, hs, S⟩ := S
  obtain ⟨D, h1⟩ := said_inv hd
  rw [(run_action D).2.1 h1] at e
  obtain ⟨⟨hn, hg, s', a, -, hp, hm⟩, s2, x, a2, hx, ht, hw⟩ := (cancel_exact (live := False) (early := fun _ => True) N False.elim h).1 h' e
  rw [hs] at a a2; cases a; cases a2
  refine ⟨hn, hg, fun source => ?_⟩
  rw [hw]
  refine (Moved.none P source).did S.address ?_ (by simp) (S.ends (by simp) (by simp) (fun _ => hp) x)
  have h2 : (read s).phase = .opened := by simp [read, hp, phaseOf]
  have h3 : le (c.keys 0) = (read s).maker := by rw [read_maker, hm, number]
  simp only [rule, view, hs, Loan.act, h2, h3, and_self, ite_true, read_endedAs S.len _ hx, ht]; rfl

/-- **(C)** Two accounts and one signature are enough. -/
theorem cancel_works (N : Solana J c w) (V : Live J c w early) (_P : Possible c (w h)) (hs : (w h).acc (c.keys 1) = .loan s) (S : Stored c (c.keys 1) s)
    (hd : said c d.val = some .cancel) (spec : (step (le c.treasury) (view c (w h) (c.keys 1)) (le (c.keys 0)) .cancel).isSome)
    (hc : c.count = 2) (sg : c.signed (c.keys 0)) : ∃ h', actions.run J h d = ok (.Ok (), h') := by
  obtain ⟨D, h1⟩ := said_inv hd
  rw [(run_action D).2.1 h1]
  refine (cancel_exact (live := True) N (fun _ => V) h).2 trivial ⟨hc, sg, s, hs, S.len, ?_⟩
  obtain ⟨s', ms, v, h2, -⟩ := step_inv spec
  simp only [rule, view, hs, Loan.act] at h2
  split at h2
  · rename_i g
    refine ⟨phase_opened g.1, (same_person (N.address 0 (by omega)) (by rw [S.len]; exact partyAt_le _)).mp (by rw [← read_maker]; exact g.2)⟩
  · simp at h2

/-- **(K)** No lamports move, so the network has nothing to refuse. -/
theorem cancel_kept (N : Solana J c w) (_P : Possible c (w h)) (_S : Sound c (w h) (c.keys 1)) (hd : said c d.val = some .cancel)
    (e : actions.run J h d = ok (.Ok (), h')) : RentRule least (w h) (w h') := by
  obtain ⟨D, h1⟩ := said_inv hd
  rw [(run_action D).2.1 h1] at e
  obtain ⟨-, s, x, -, -, -, hw⟩ := (cancel_exact (live := False) (early := fun _ => True) N False.elim h).1 h' e
  rw [hw]; exact rent_write _

/-- **(Z)** An account that is no open offer is refused, whatever it holds. -/
theorem cancel_phase (N : Solana J c w) (hd : said c d.val = some .cancel) (e : actions.run J h d = ok (.Ok (), h')) :
    ∃ s, (w h).acc (c.keys 1) = .loan s ∧ s.length = 129 ∧ number s 0 1 = 1 := by
  obtain ⟨D, h1⟩ := said_inv hd
  rw [(run_action D).2.1 h1] at e
  obtain ⟨⟨-, -, s, a, b, g, -⟩, -⟩ := (cancel_exact (live := False) (early := fun _ => True) N False.elim h).1 h' e
  exact ⟨s, a, b, g⟩

end Code
