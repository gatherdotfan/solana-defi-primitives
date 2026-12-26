import Step
/-!
# Refund, from the call data to the balances

The exact answer of the code (`refund_exact`), what a successful call did (`refund`), that a call which the specification allows succeeds
(`_works`), that the network keeps the result (`_kept`), and that an account which no loan made is refused (`_ended`).
-/
open Aeneas Aeneas.Std Result loan_core SoloLoan

namespace Code

variable {H : Type} {J : actions.Host H} {c : Call} {w : H → Ledger} {early : H → Prop} {live : Prop}
  {h h' : H} {d : Slice U8} {s : List U8} {least : Address → Nat}

/-! ## The maker -/

/-- The address of the maker, as stored. -/
def makerOf (s : List U8) : Address := bytes s (partyAt (read s).terms.side) 32

theorem makerOf_len (hs : s.length = 129) : (makerOf s).length = 32 := bytes_len (by rw [hs]; exact partyAt_le _)
theorem maker_addr (hs : s.length = 129) : addr (read s).maker = makerOf s := by
  rw [read_maker, addr_number (by rw [hs]; exact partyAt_le _), makerOf]
theorem maker_le (s : List U8) : (read s).maker = le (makerOf s) := by rw [read_maker, makerOf, number]
theorem Stored.maker_person {L : Address} (S : Stored c L s) : Person c (makerOf s) := by
  unfold makerOf; cases (read s).terms.side
  · exact S.borrower
  · exact S.lender

/-! ## The rule and the code -/

/-- The loan has ended and both coins are marked as paid. -/
def BothPaid (s : List U8) : Prop := Ended s ∧ number s 120 8 = 0 ∧ number s 128 1 ≠ 0

/-- `refund`: once both sides are paid, all SOL above the minimum (0 if there is none); before, error 105. -/
theorem refund_spec (st : Array U8 129#usize) (x m : U64) :
    logic.refund st x m ⦃ r => (BothPaid st.val ∧ ∃ y, r = .Ok y ∧ y.val = x.val - m.val) ∨ (¬ BothPaid st.val ∧ r = .Err logic.Error.PHASE) ⦄ := by
  unfold logic.refund BothPaid
  apply WP.spec_bind (ended_spec st); rintro r (⟨h, rfl⟩ | ⟨h, rfl⟩)
  swap
  · simp [h]
  simp only [branch_ok, ok_bind, lift]
  have hs : (Array.to_slice st).val = st.val := by simp [Array.to_slice]
  apply WP.spec_bind (num_spec (Array.to_slice st) logic.SOL_OWED 8#usize (by rw [hs, st_len]; simp) (by simp)); intro i hi
  have hi : i.val = number st.val 120 8 := by simpa [hs] using hi
  by_cases g : i = 0#u64
  swap
  · have g2 : number st.val 120 8 ≠ 0 := fun e => g (UScalar.eq_of_val_eq (by simpa [hi] using e))
    simp only [bne_iff_ne, ne_eq, g, not_false_eq_true, ite_true, WP.spec_ok]; exact .inr ⟨fun q => g2 q.2.1, trivial⟩
  have g2 : number st.val 120 8 = 0 := by rw [← hi, g]; simp
  simp only [g, bne_self_eq_false, Bool.false_eq_true, ite_false]
  apply WP.spec_bind (index_spec st logic.USDC_PAID (by simp)); intro b hb
  rw [USDC_PAID_val] at hb
  by_cases q : b = 0#u8
  · have q2 : number st.val 128 1 = 0 := by rw [← hb, q]; simp
    simp only [q, ite_true, WP.spec_ok]; exact .inr ⟨fun z => z.2.2 q2, trivial⟩
  have q2 : number st.val 128 1 ≠ 0 := fun e => q (UScalar.eq_of_val_eq (by simpa [hb] using e))
  simp only [q, ite_false]
  split
  · rename_i z
    rw [WP.spec_ok]; exact .inl ⟨⟨h, g2, q2⟩, _, rfl, by scalar_tac⟩
  · rename_i z
    apply WP.spec_bind (U64.sub_spec (x := x) (y := m) (by scalar_tac)); intro y hy
    rw [WP.spec_ok]; exact .inl ⟨⟨h, g2, q2⟩, _, rfl, by scalar_tac⟩

/-- **The code, exactly.** Two accounts, both sides of the loan are paid, and the second account is the maker (unless there is nothing to refund). Then all
SOL above the minimum goes to the maker. -/
theorem refund_exact (N : Solana J c w) (V : live → Live J c w early) (h : H) (F : live → (w h).Fits) :
    Exact live (actions.refund J h)
      (c.count = 2 ∧ ∃ s, (w h).acc (c.keys 0) = .loan s ∧ s.length = 129 ∧ BothPaid s ∧ ((w h).sol (c.keys 0) ≤ c.rent ∨ c.keys 1 = makerOf s))
      (fun h' => ∃ s, (w h).acc (c.keys 0) = .loan s ∧ w h' = (w h).send c .sol (c.keys 0) (makerOf s) ((w h).sol (c.keys 0) - c.rent)) := by
  unfold actions.refund
  check count_reads N V h 2#usize
  · intro hc; simpa using hc.1
  rintro - hn -
  have hn : c.count = 2 := by simpa using hn
  check load_reads N V h 0#usize (by simp [hn])
  · rintro ⟨-, s, a, b, -⟩; exact ⟨s, by simpa using a, b⟩
  rintro st - hst
  rw [v0] at hst
  refine Exact.read (Q := fun x => x.val = (w h).sol (c.keys 0)) (fun x e => by simpa using N.lamports h _ x e) (fun lv => (V lv).lamports h _ (by simp [hn])) ?_
  intro x hx
  check rent_reads N V h logic.Error.PHASE
  · intro _; trivial
  rintro m - hm
  refine Exact.pure (refund_spec st x m) ?_
  rintro r (⟨h1, y, rfl, hy⟩ | ⟨h1, rfl⟩)
  swap
  · simp only [branch_err, residual_err, ok_bind]
    refine Exact.no ?_; rintro - ⟨-, s, a, -, b, -⟩; rw [hst] at a; cases a; exact h1 b
  simp only [branch_ok, ok_bind]
  refine Exact.pure (maker_spec st) ?_; intro i hi
  refine Exact.pure (key_spec st i (by rw [hi]; exact partyAt_le _)) ?_; intro k hk
  have hk : k.val = makerOf st.val := by rw [hk, hi]; rfl
  rw [hx, hm] at hy
  refine Exact.last (send_sol_exact N V h 0#usize 1#usize (by simp [hn]) (by simp [hn]) k y (by simpa using hst) F) ?_ ?_
  · rintro ⟨-, s, a, -, -, b⟩; rw [hst] at a; cases a
    rw [hy, hk, v0, v1]
    exact b.imp (fun b => by omega) (fun b => ⟨b, by omega⟩)
  · intro h' hc e
    rw [hy, hk, v0, v1] at hc; rw [hy, hk, v0] at e
    refine ⟨⟨hn, _, hst, st_len st, h1, hc.imp (fun b => by omega) (fun b => b.1)⟩, _, hst, ?_⟩
    rw [e, Ledger.send]; split
    · rename_i g; rw [g]; simp
    · rfl

/-! ## The theorems -/

/-- **(S)** What L holds above the rent minimum went to the maker. Anybody may send it. -/
theorem refund (N : Solana J c w) (P : Possible c (w h)) (S : Sound c (w h) (c.keys 0)) (hd : said c d.val = some .refund)
    (e : actions.run J h d = ok (.Ok (), h')) : c.count = 2 ∧ ∀ source who, Did c (w h) (w h') (c.keys 0) source who .refund := by
  obtain ⟨s, hs, S⟩ := S
  obtain ⟨D, h1⟩ := said_inv hd
  rw [(run_action D).2.2.2.2.2.2.2 h1] at e
  obtain ⟨⟨hn, s', a, -, ⟨he, ho, hp⟩, hk⟩, s2, a2, hw⟩ := (refund_exact (live := False) (early := fun _ => True) N False.elim h False.elim).1 h' e
  rw [hs] at a a2; cases a; cases a2
  refine ⟨hn, fun source who => ?_⟩
  have M := Moved.send (coin := .sol) (T := c.keys 1) (x := (w h).sol (c.keys 0) - c.rent) P S.address (makerOf_len S.len) S.maker_person
    (hk.imp (fun b => by omega) (fun b => ⟨b, by omega⟩)) source
  rw [← hw] at M
  have R := M.did (who := who) (a := .refund) (s := s) S.address ?_ (by simp) S
  · rwa [write_same (M.loan.trans hs)] at R
  have h2 : (read s).solOwed = 0 := ho
  have h3 : (read s).usdcPaid = true := by simp [read, hp]
  simp only [rule, view, hs, Loan.act, (ended_final S).mpr he, h2, h3, and_self, ite_true, maker_le]

/-- **(C)** Two accounts are enough, and nobody has to sign. If there is nothing to refund, the second account may be any. -/
theorem refund_works (N : Solana J c w) (V : Live J c w early) {who : Key} (P : Possible c (w h)) (hs : (w h).acc (c.keys 0) = .loan s)
    (S : Stored c (c.keys 0) s) (hd : said c d.val = some .refund)
    (spec : (step (le c.treasury) (view c (w h) (c.keys 0)) who .refund).isSome) (hc : c.count = 2)
    (hk : (w h).sol (c.keys 0) ≤ c.rent ∨ c.keys 1 = addr (read s).maker) : ∃ h', actions.run J h d = ok (.Ok (), h') := by
  obtain ⟨D, h1⟩ := said_inv hd
  rw [(run_action D).2.2.2.2.2.2.2 h1]
  rw [maker_addr S.len] at hk
  refine (refund_exact (live := True) N (fun _ => V) h (fun _ => P.fits)).2 trivial ⟨hc, s, hs, S.len, ?_, hk⟩
  obtain ⟨s', ms, v, h2, -⟩ := step_inv spec
  simp only [rule, view, hs, Loan.act] at h2
  split at h2
  · rename_i g; exact ⟨(ended_final S).mp g.1, g.2.1, by simpa [read] using g.2.2⟩
  · simp at h2

/-- **(K)** L keeps the minimum; the maker ends with the minimum of a wallet, or gets nothing. -/
theorem refund_kept (N : Solana J c w) (_P : Possible c (w h)) (hs : (w h).acc (c.keys 0) = .loan s) (S : Stored c (c.keys 0) s)
    (hd : said c d.val = some .refund) (e : actions.run J h d = ok (.Ok (), h')) (hL : least (c.keys 0) ≤ c.rent)
    (hk : (w h).sol (c.keys 0) ≤ c.rent ∨ least (addr (read s).maker) ≤ (w h).sol (addr (read s).maker) + ((w h).sol (c.keys 0) - c.rent)) :
    RentRule least (w h) (w h') := by
  obtain ⟨D, h1⟩ := said_inv hd
  rw [(run_action D).2.2.2.2.2.2.2 h1] at e
  obtain ⟨-, s2, a2, hw⟩ := (refund_exact (live := False) (early := fun _ => True) N False.elim h False.elim).1 h' e
  rw [hs] at a2; cases a2
  rw [maker_addr S.len] at hk
  have ne := (S.maker_person.2 _ S.address).1
  intro k
  rw [hw, Ledger.send]; split
  · exact .inr (.inr rfl)
  have hk := hk.resolve_left (by omega)
  simp only [Ledger.paySol]
  by_cases b : k = makerOf s
  · subst b; rw [move_to _ _ ne.symm]; exact .inr (.inl hk)
  by_cases a : k = c.keys 0
  · subst a; rw [move_from _ _ ne.symm]; omega
  · exact .inr (.inr (move_ne _ _ a b))

/-- **(Z)** An account that is no loan which has ended is refused, whatever it holds. -/
theorem refund_ended (N : Solana J c w) (hd : said c d.val = some .refund) (e : actions.run J h d = ok (.Ok (), h')) :
    ∃ s, (w h).acc (c.keys 0) = .loan s ∧ s.length = 129 ∧ Ended s := by
  obtain ⟨D, h1⟩ := said_inv hd
  rw [(run_action D).2.2.2.2.2.2.2 h1] at e
  obtain ⟨⟨-, s, a, b, g, -⟩, -⟩ := (refund_exact (live := False) (early := fun _ => True) N False.elim h False.elim).1 h' e
  exact ⟨s, a, b, g.1⟩

end Code
