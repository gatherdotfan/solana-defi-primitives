import Life
/-!
# Lemmas for `Main.lean`: who gains and who loses in one call
-/
open Aeneas Aeneas.Std Result loan_core SoloLoan

namespace Code

variable {c : Call} {l l' : Ledger} {L source who k j : Address} {a : Act} {s : List U8} {w0 : World} {o : Offer} {tr : Trace} {es : List Entry}

/-- What the list `ps` (person, coin, amount) gives to `k` in a coin. -/
def gets (k : Key) (coin : Coin) (ps : List (Key × Coin × Nat)) : Nat := (ps.map fun p => if p.1 = k ∧ p.2.1 = coin then p.2.2 else 0).sum
/-- What the price `ps` (coin, amount) is in a coin. -/
def costs (coin : Coin) (ps : List (Coin × Nat)) : Nat := (ps.map fun p => if p.1 = coin then p.2 else 0).sum

theorem sum_pos {f : Move → Nat} : ∀ {ms : List Move}, 0 < sum f ms → ∃ m ∈ ms, 0 < f m
  | [], h => by simp [sum] at h
  | m :: ms, h => by
    by_cases g : 0 < f m
    · exact ⟨m, by simp, g⟩
    · obtain ⟨x, hx, i⟩ := sum_pos (ms := ms) (by simp only [sum] at h; simp only [Nat.not_lt, Nat.le_zero] at g; rw [g, Nat.zero_add] at h; exact h); exact ⟨x, by simp [hx], i⟩

/-- The moves of a call are its price and its payments. -/
theorem step_net {tre p : Key} {w v : World} {ms : List Move} {t : Loan} (h : step tre w p a = some (v, ms)) (hv : v.loan = some t) (n : Key) (coin : Coin) :
    net n coin ms = (gets n coin (payees tre w t a) : Int) - (if n = p then costs coin (price w a) else 0 : Nat) := by
  have h1 := only_the_signer_pays h
  obtain ⟨h2, h3⟩ := money_leaves_only_to h hv
  have q : ∀ ms : List Move, (∀ m ∈ ms, m.src = .deposit → m.dst = .loan) → (∀ m ∈ ms, m.src ≠ .loan ∧ m.src ≠ .deposit → m.dst = .loan) →
      into (.wallet n) coin ms = into (.wallet n) coin (ms.filter fun m => m.src = .loan) ∧
      outOf (.wallet n) coin ms = outOf (.wallet n) coin (ms.filter fun m => m.src ≠ .loan ∧ m.src ≠ .deposit) := by
    intro ms; induction ms with
    | nil => simp
    | cons m ms ih =>
      intro x1 x2
      obtain ⟨i1, i2⟩ := ih (fun y hy => x1 y (by simp [hy])) (fun y hy => x2 y (by simp [hy]))
      have y1 := x1 m (by simp); have y2 := x2 m (by simp)
      obtain ⟨src, dst, c', x⟩ := m
      simp only [into, outOf] at i1 i2 ⊢
      cases src <;> simp_all [sum]
  obtain ⟨q1, q2⟩ := q ms h3 (by
    intro m hm g
    have : m ∈ ms.filter (fun m => m.src ≠ .loan ∧ m.src ≠ .deposit) := by simp [hm, g]
    rw [h1] at this; simp only [List.mem_map] at this; obtain ⟨x, -, rfl⟩ := this; rfl)
  have r1 : ∀ ps : List (Key × Coin × Nat), into (.wallet n) coin (ps.map fun p => ⟨.loan, .wallet p.1, p.2.1, p.2.2⟩) = gets n coin ps := by
    intro ps; induction ps with
    | nil => rfl
    | cons x ps ih => simp only [into, gets, List.map_cons, sum, List.sum_cons, Place.wallet.injEq] at ih ⊢; rw [ih]
  have r2 : ∀ ps : List (Coin × Nat), outOf (.wallet n) coin (ps.map fun x => ⟨.wallet p, .loan, x.1, x.2⟩) = if n = p then costs coin ps else 0 := by
    intro ps; induction ps with
    | nil => simp [outOf, sum, costs]
    | cons x ps ih =>
      simp only [outOf, costs, List.map_cons, sum, List.sum_cons, Place.wallet.injEq] at ih ⊢; rw [ih]
      by_cases e : n = p
      · simp [e]
      · simp [e, Ne.symm e]
  unfold net; rw [q1, q2, h1, h2, r1, r2]

/-- Who can lose and who can gain in a call, whoever they are. -/
theorem Did.changes (D : Did c l l' L source who a) (len : ∀ k, c.known k → k.length = 32) (T : c.known c.treasury) (sg : ¬ a.free → c.known who) :
    ∃ s, l'.acc L = .loan s ∧ Stored c L s ∧
    (∀ k, k.length = 32 → k ≠ L → k ≠ c.ata L →
      (l'.sol k < l.sol k → k = who ∧ ¬ a.free) ∧
      (l.sol k < l'.sol k → k = bytes s 47 32 ∨ k = bytes s 79 32 ∨ k = c.treasury ∧ ∃ t, a = .accept t)) ∧
    ∀ j, j ≠ c.ata L →
      (l'.usdc j < l.usdc j → j = source ∧ ¬ a.free) ∧
      (l.usdc j < l'.usdc j → j = c.ata (bytes s 47 32) ∨ j = c.ata (bytes s 79 32) ∨ j = c.ata c.treasury ∧ ∃ t, a = .accept t) := by
  obtain ⟨v, ms, s, st, hv, eq, F⟩ := D.step
  obtain ⟨s', h1, S⟩ := D.sound
  have : s' = s := by rw [eq] at h1; simp only [after, Ledger.write, set_self] at h1; cases h1; rfl
  subst this
  have vl : v.loan = some (read s') := by
    have : (view c l' L).loan = some (read s') := by simp only [view, h1]
    rw [hv] at this; unfold tidy at this; split at this <;> exact this
  have b1 : le (bytes s' 47 32) = (read s').borrower := rfl
  have b2 : le (bytes s' 79 32) = (read s').lender := rfl
  have a1 : addr (read s').borrower = bytes s' 47 32 := by rw [← b1, addr_le (len _ S.borrower.1)]
  have a2 : addr (read s').lender = bytes s' 79 32 := by rw [← b2, addr_le (len _ S.lender.1)]
  refine ⟨s', h1, S, fun k hk k1 k2 => ⟨fun h => ?_, fun h => ?_⟩, fun j hj => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have f := F.sol k hk k1 k2
    obtain ⟨m, hm, g⟩ := sum_pos (show 0 < outOf (.wallet (le k)) .sol ms by omega)
    split at g
    · rename_i q; obtain ⟨q1, q2, -⟩ := (step_wallets (n := le k) st vl hm).1 q.1
      exact ⟨le_inj (by rw [hk, len _ (sg q2)]) q1, q2⟩
    · omega
  · have f := F.sol k hk k1 k2
    obtain ⟨m, hm, g⟩ := sum_pos (show 0 < into (.wallet (le k)) .sol ms by omega)
    split at g
    · rename_i q; rcases (step_wallets (n := le k) st vl hm).2 q.1 with ⟨q1, q2⟩ | q1 | q1
      · exact .inr (.inr ⟨le_inj (by rw [hk, len _ T]) q1, q2⟩)
      · exact .inl (le_inj (by rw [hk, len _ S.borrower.1]) q1)
      · exact .inr (.inl (le_inj (by rw [hk, len _ S.lender.1]) q1))
    · omega
  · have f := F.usdc j hj
    obtain ⟨m, hm, g⟩ := sum_pos (show 0 < drawn source j ms by omega)
    obtain ⟨src, dst, coin, x⟩ := m
    cases src <;> cases coin <;> simp only [Nat.lt_irrefl] at g
    rename_i n; split at g <;> [skip; omega]
    exact ⟨‹j = source›, ((step_wallets (n := n) st vl hm).1 rfl).2.1⟩
  · have f := F.usdc j hj
    obtain ⟨m, hm, g⟩ := sum_pos (show 0 < arrives c j ms by omega)
    obtain ⟨src, dst, coin, x⟩ := m
    cases dst <;> cases coin <;> simp only [Nat.lt_irrefl] at g
    rename_i n; split at g <;> [skip; omega]
    rw [← ‹c.ata (addr n) = j›]
    rcases (step_wallets (n := n) st vl hm).2 rfl with ⟨q1, q⟩ | q1 | q1 <;> rw [q1]
    · exact .inr (.inr ⟨by rw [addr_le (len _ T)], q⟩)
    · exact .inl (by rw [a1])
    · exact .inr (.inl (by rw [a2]))

/-- The exact amounts. -/
theorem Did.amounts (D : Did c l l' L source who a) (len : ∀ k, c.known k → k.length = 32) (T : c.known c.treasury) (sg : ¬ a.free → c.known who)
    (hk : Person c k) : ∃ s, l'.acc L = .loan s ∧
    (l'.sol k : Int) - l.sol k = (gets (le k) .sol (payees (le c.treasury) (view c l L) (read s) a) : Int) -
      (if le k = le who then costs .sol (price (view c l L) a) else 0 : Nat) ∧
    ((paidCoin a = some .usdc → source = c.ata who) → OwnAccount c k → (l'.usdc (c.ata k) : Int) - l.usdc (c.ata k) =
      (gets (le k) .usdc (payees (le c.treasury) (view c l L) (read s) a) : Int) - (if le k = le who then costs .usdc (price (view c l L) a) else 0 : Nat)) := by
  obtain ⟨v, ms, s, st, hv, eq, F⟩ := D.step
  obtain ⟨s', h1, S⟩ := D.sound
  have : s' = s := by rw [eq] at h1; simp only [after, Ledger.write, set_self] at h1; cases h1; rfl
  subst this
  have vl : v.loan = some (read s') := by
    have : (view c l' L).loan = some (read s') := by simp only [view, h1]
    rw [hv] at this; unfold tidy at this; split at this <;> exact this
  refine ⟨s', h1, ?_, fun own ok => ?_⟩
  · rw [← step_net st vl]; have := F.sol k (len k hk.1) (hk.2 L S.address).1 (hk.2 L S.address).2; unfold net; omega
  · rw [F.person len st vl S T sg own hk ok, step_net st vl]

/-- A call in the life is a real call. -/
theorem Tells.real {p : Key} {ms : List Move} (T : Tells c L es w0 o tr) (h : (Event.call p a, ms) ∈ tr) :
    ∃ e ∈ es, e.about L ∧ e.act = some a ∧ p = le (e.call.keys 0) := by
  have : (p, a) ∈ tr.filterMap callIn := List.mem_filterMap.mpr ⟨_, h, rfl⟩
  rw [T.calls, List.mem_filterMap] at this
  obtain ⟨e, he, g⟩ := this
  unfold callAbout at g; split at g
  · rename_i ab; cases ha : e.act with
    | none => rw [ha] at g; cases g
    | some b => rw [ha] at g; simp at g; obtain ⟨g1, g2⟩ := g; exact ⟨e, he, ab, by rw [ha, g2], g1.symm⟩
  · cases g

/-! ## The permission of the holder -/

variable {H : Type} {J : actions.Host H} {w : H → Ledger} {h h' : H} {d : Slice U8}

theorem mayTake_less {t : Token} {x y : Nat} (h : t.mayTake who x) (hy : y ≤ x) : t.mayTake who y := by
  unfold Token.mayTake at h ⊢; split <;> rename_i g <;> simp only [g] at h
  · split <;> rename_i i <;> simp only [i, ite_true, ite_false] at h
    · exact le_trans hy h
    · exact h
  · exact h

theorem drawn_le {tre p : Key} {w v : World} {ms : List Move} (h : step tre w p a = some (v, ms)) : drawn source j ms ≤ costs .usdc (price w a) := by
  have h1 := only_the_signer_pays h
  have e : drawn source j ms = drawn source j (ms.filter fun m => m.src ≠ .loan ∧ m.src ≠ .deposit) := by
    clear h h1; induction ms with
    | nil => rfl
    | cons m ms ih =>
      obtain ⟨src, dst, coin, x⟩ := m
      simp only [drawn] at ih ⊢
      cases src <;> simp [sum, ih]
  rw [e, h1]
  generalize price w a = ps
  induction ps with
  | nil => simp [drawn, sum]
  | cons x ps ih =>
    obtain ⟨coin, x⟩ := x
    simp only [drawn, costs, List.map_cons, sum, List.sum_cons] at ih ⊢
    cases coin <;> simp only [reduceCtorEq, ite_false, ite_true] <;> [omega; exact Nat.add_le_add (by split <;> omega) ih]

/-- Whoever pays USDC may take that much out of the account that he listed: he is its holder, or its delegate for at least that amount. -/
theorem paid_with_permission (N : Solana J c w) (P : Possible c (w h)) (Q : Clean c (w h)) (e : actions.run J h d = ok (.Ok (), h')) (hd : said c d.val = some a)
    (x : 0 < costs .usdc (price (view c (w h) (loanOf c a)) a)) :
    c.signed (c.keys 0) ∧ ∃ t, (w h).acc (c.keys 3) = .usdc t ∧ t.mayTake (c.keys 0) (costs .usdc (price (view c (w h) (loanOf c a)) a)) := by
  obtain ⟨D, B⟩ := said_inv hd
  cases a with
  | create id b t =>
    obtain ⟨h0, rfl, rfl, rfl⟩ := B
    have hl : d.val.length = 39 := by rw [D.2.1, h0]; rfl
    rw [(run_action D).1 h0] at e
    obtain ⟨C, -⟩ := (create_exact (live := False) (early := fun _ => True) N False.elim h P False.elim False.elim hl).1 h' e
    have S := C.stake
    simp only [price, costs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, reduceCtorEq, ite_false, Nat.zero_add, Nat.add_zero] at x ⊢
    split at x
    · rename_i g; rw [ite_eq_left g]; rw [g] at S
      rcases S with S | ⟨t, b, S1, -, -, -, S2, S3, -⟩
      · omega
      · rw [topUp_acc] at S1; exact ⟨S2, t, S1, S3⟩
    · omega
  | accept t =>
    obtain ⟨h1, ht, -, -⟩ := B
    obtain ⟨s, hs, h2, h3⟩ := accept_phase N h1 e
    have S := Q.sound ⟨s, hs, h2, by omega⟩
    obtain ⟨s', hs', S⟩ := S; rw [hs] at hs'; cases hs'
    rw [(run_action D).2.2.1 h1] at e
    obtain ⟨⟨-, sg, -, ⟨-, n1, -⟩, m⟩, -⟩ :=
      (accept_exact (live := False) (early := fun _ => True) N False.elim h d (accept_len D h1) P False.elim hs S False.elim).1 h' e
    have g : t = terms s 1 := ht.trans (terms_congr n1).symm
    subst g
    simp only [price, costs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at x ⊢
    split at x
    · rename_i g; rw [ite_eq_left g]
      have m1 := m.1; rw [g] at m1
      rcases m1 with m1 | ⟨t, b, S1, -, -, -, S2, S3, -⟩
      · omega
      · exact ⟨S2, t, S1, S3⟩
    · omega
  | repay t b =>
    obtain ⟨h1, ht, -⟩ := B
    obtain ⟨s, hs, h2, h3⟩ := repay_phase N h1 e
    obtain ⟨s', hs', S⟩ := Q.sound ⟨s, hs, h2, by omega⟩; rw [hs] at hs'; cases hs'
    rw [(run_action D).2.2.2.1 h1] at e
    obtain ⟨⟨-, sg, -, s2, a2, -, -, ⟨n1, -⟩, m⟩, -⟩ :=
      (repay_exact (live := False) (early := fun _ => True) N False.elim h d (repay_len D h1) (.inr S.address) P.fits False.elim False.elim).1 h' e
    rw [hs] at a2; cases a2
    have g : t = terms s 1 := ht.trans (terms_congr n1).symm
    subst g
    simp only [price, costs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at x ⊢
    split at x
    · rename_i g; rw [ite_eq_left g]; rw [g] at m
      rcases m with m1 | ⟨t, b, S1, -, -, -, S2, S3, -⟩
      · omega
      · exact ⟨S2, t, S1, S3⟩
    · omega
  | _ => simp [price, costs] at x

end Code
