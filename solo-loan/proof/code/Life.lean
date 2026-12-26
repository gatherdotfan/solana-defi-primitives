import History
/-!
# In every history every loan has a life of the specification

The proof of `history_life`. See `History.lean` for what `History`, `Tells` and `Life` mean.
-/
open Aeneas Aeneas.Std Result loan_core SoloLoan

namespace Code

variable {c c' : Call} {l l' : Ledger} {L source who k : Address} {a : Act} {es : List Entry} {s : List U8} {w0 : World} {o : Offer} {tr : Trace}

/-! ## The same network -/

theorem Same.loans (S : Same c c') : c'.LoanAddress L ↔ c.LoanAddress L := by unfold Call.LoanAddress; rw [S.known, S.derive]
theorem Same.holder (S : Same c c') : c'.Holder k ↔ c.Holder k := by unfold Call.Holder; rw [S.known, S.loans]
theorem Same.person (S : Same c c') : Person c' k ↔ Person c k := by
  unfold Person; rw [S.known, S.ata]; exact and_congr_right fun _ => forall_congr' fun K => by rw [S.loans]
theorem Same.own (S : Same c c') : OwnAccount c' k ↔ OwnAccount c k := by
  unfold OwnAccount; rw [S.ata]; exact forall_congr' fun K => by rw [S.holder]
theorem Same.stored (S : Same c c') (h : Stored c L s) : Stored c' L s where
  len := h.len
  phase := h.phase
  side := h.side
  kind := h.kind
  fee := h.fee
  signs := by have := h.signs; unfold Call.Signs at this ⊢; rw [S.derive]; exact this
  address := S.loans.mpr h.address
  borrower := S.person.mpr h.borrower
  lender := S.person.mpr h.lender
  maker := h.maker
theorem Same.refl (c : Call) : Same c c := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem Same.trans {c1 c2 c3 : Call} (h : Same c1 c2) (g : Same c2 c3) : Same c1 c3 :=
  ⟨g.1.trans h.1, g.2.trans h.2, g.3.trans h.3, g.4.trans h.4, g.5.trans h.5⟩

theorem Clean.same (S : Same c c') (Q : Clean c l) : Clean c' l := fun k s h => (Q k s h).imp_left S.stored

theorem zeros_clean {n : Nat} : number (List.replicate n 0#u8) 0 1 = 0 := by cases n <;> simp [number, bytes, le, List.replicate_succ]

/-- At every moment of every history: the accounts are possible, every account of the program is a proper loan or useless. -/
theorem History.good (h : History c l es) : Possible c l ∧ Clean c l ∧ 0 < c.rent ∧ ∀ k, c.known k → k.length = 32 := by
  induction h with
  | start P r k z u => exact ⟨P, fun k s e => by obtain ⟨n, rfl⟩ := z k s e; exact .inr (.inr zeros_clean), r, k⟩
  | call h N e R ih =>
    obtain ⟨P, Q, r, k⟩ := ih; subst e
    obtain ⟨a, -, D, -, Q'⟩ := run_is_step N P Q R
    exact ⟨D.possible, Q', r, k⟩
  | others h O ih =>
    obtain ⟨P, Q, r, k⟩ := ih
    refine ⟨O.possible, fun j s e => ?_, O.rent, by rw [O.same.known]; exact k⟩
    rcases O.fresh j s e with g | ⟨n, rfl⟩
    · exact Q.same O.same j s g
    · exact .inr (.inr zeros_clean)

/-- Every call in the history was one step, signed as the design says. -/
theorem History.entry (h : History c l es) {e : Entry} (he : e ∈ es) :
    (e.act = none ∧ ∃ c', Others e.call c' e.before e.after) ∨ ∃ a, e.act = some a ∧ Same e.call c ∧ c.known c.treasury ∧
      Did e.call e.before e.after (loanOf e.call a) (e.call.keys 3) (e.call.keys 0) a ∧ (¬ a.free → e.call.signed (e.call.keys 0) ∧ c.known (e.call.keys 0)) := by
  induction h with
  | start => cases he
  | call h N g R ih =>
    rcases List.mem_append.mp he with he | he
    · exact ih he
    · obtain ⟨P, Q, -⟩ := h.good; subst g
      obtain ⟨a, h1, D, h2, -⟩ := run_is_step N P Q R
      simp only [List.mem_singleton] at he; subst he
      exact .inr ⟨a, h1, .refl _, N.treasury_known, D, fun g => ⟨h2 g, N.signer_known _ (h2 g)⟩⟩
  | others h O ih =>
    rcases List.mem_append.mp he with he | he
    · refine (ih he).imp_right ?_
      rintro ⟨a, h1, h2, h3, h4, h5⟩
      exact ⟨a, h1, h2.trans O.same, by rw [O.same.known, O.same.treasury]; exact h3, h4, by rw [O.same.known]; exact h5⟩
    · simp only [List.mem_singleton] at he; subst he; exact .inl ⟨rfl, _, O⟩

/-! ## One call -/

/-- Whose wallets the moves of a call name: only the signer pays, only the parties and the treasury receive. -/
theorem step_wallets {tre n : Key} {w v : World} {p : Key} {ms : List Move} {t : Loan} {m : Move} (h : step tre w p a = some (v, ms)) (hv : v.loan = some t)
    (hm : m ∈ ms) : (m.src = .wallet n → n = p ∧ ¬ a.free ∧ (m.coin = .usdc → paidCoin a = some .usdc)) ∧
      (m.dst = .wallet n → (n = tre ∧ ∃ t', a = .accept t') ∨ n = t.borrower ∨ n = t.lender) := by
  obtain ⟨t', h1, h2, -⟩ := step_spec h
  rw [hv] at h2; cases h2
  simp only [rule] at h1
  split at h1
  · rename_i s _
    cases a with
    | create => simp [Loan.act] at h1
    | payOut coin =>
      cases coin <;> simp only [Loan.act] at h1 <;> (repeat' split at h1) <;> simp at h1 <;> obtain ⟨rfl, rfl⟩ := h1 <;> simp at hm
      · subst hm; simp; rintro rfl; exact (receivers_are_parties s .sol).1
      · rcases hm with rfl | rfl <;> simp; rintro rfl; exact (receivers_are_parties s .usdc).1
    | refund =>
      simp only [Loan.act] at h1; split at h1 <;> simp at h1; obtain ⟨rfl, rfl⟩ := h1; simp at hm; subst hm; simp
      rintro rfl; exact (receivers_are_parties s .sol).2
    | _ =>
      simp only [Loan.act] at h1 <;> split at h1 <;> simp at h1 <;> obtain ⟨rfl, rfl⟩ := h1 <;> simp at hm <;>
        rcases hm with rfl | rfl | rfl <;> simp [Act.free, paidCoin] <;> intros <;> simp_all
  · split at h1
    · split at h1 <;> simp at h1; obtain ⟨-, rfl⟩ := h1; simp at hm
      rcases hm with rfl | rfl <;> simp [Act.free, paidCoin] <;> intros <;> simp_all
    · cases h1

/-- Only a USDC payout brings something into L without a payment: the deposit of U. -/
theorem step_stray {tre : Key} {w v : World} {p : Key} {ms : List Move} (h : step tre w p a = some (v, ms)) (coin : Coin) :
    stray coin ms = if a = .payOut .usdc ∧ coin = .sol then w.has .deposit .sol else 0 := by
  obtain ⟨t', h1, -⟩ := step_spec h
  simp only [rule] at h1
  split at h1
  · cases a with
    | create => simp [Loan.act] at h1
    | payOut c' =>
      cases c' <;> simp only [Loan.act] at h1 <;> (repeat' split at h1) <;> simp at h1 <;> obtain ⟨rfl, rfl⟩ := h1 <;> cases coin <;>
        simp_all [stray, sum, World.has]
    | _ => simp only [Loan.act] at h1 <;> split at h1 <;> simp at h1 <;> obtain ⟨rfl, rfl⟩ := h1 <;> simp [stray, sum]
  · split at h1
    · split at h1 <;> simp at h1; obtain ⟨-, rfl⟩ := h1; simp [stray, sum]
    · cases h1

theorem sum_same {f g : Move → Nat} : ∀ {ms : List Move}, (∀ m ∈ ms, f m = g m) → sum f ms = sum g ms
  | [], _ => rfl
  | m :: ms, h => by simp only [sum]; rw [h m (by simp), sum_same fun x hx => h x (by simp [hx])]

theorem inside_view (coin : Coin) : (view c l L).has .loan coin = inside c L l coin := by
  cases coin
  · rfl
  · simp only [World.has, view, inside, Ledger.usdc]; cases l.acc (c.ata L) <;> rfl

theorem deposit_view {t : Token} (h : l.acc (c.ata L) = .usdc t) : (view c l L).has .deposit .sol = l.sol (c.ata L) := by simp [World.has, view, h]

/-- **The real USDC of a person changed by exactly the moves of the specification**, if whoever paid USDC paid from his own account. -/
theorem Flows.person {ms : List Move} {v : World} (F : Flows c L source l ms l') (len : ∀ k, c.known k → k.length = 32)
    (st : step (le c.treasury) (view c l L) (le who) a = some (v, ms)) (hv : v.loan = some (read s)) (S : Stored c L s) (T : c.known c.treasury)
    (sg : ¬ a.free → c.known who) (own : paidCoin a = some .usdc → source = c.ata who) (hk : Person c k) (ok : OwnAccount c k) :
    (l'.usdc (c.ata k) : Int) - l.usdc (c.ata k) = net (le k) .usdc ms := by
  have ne : c.ata k ≠ c.ata L := fun e => (hk.2 L S.address).1 (ok L (.inr S.address) e.symm).symm
  have h := F.usdc _ ne
  have inj : ∀ {j j' : Address}, c.known j → c.known j' → le j = le j' → j = j' := fun h1 h2 e => le_inj (by rw [len _ h1, len _ h2]) e
  have h1 : arrives c (c.ata k) ms = into (.wallet (le k)) .usdc ms := by
    refine sum_same fun m hm => ?_
    obtain ⟨src, dst, coin, x⟩ := m
    cases dst <;> cases coin <;> simp only [reduceCtorEq, false_and, and_false, ite_false]
    rename_i n
    obtain ⟨j, j1, j2⟩ : ∃ j, c.known j ∧ n = le j := by
      rcases (step_wallets (n := n) st hv hm).2 rfl with ⟨e, -⟩ | e | e
      · exact ⟨_, T, e⟩
      · exact ⟨_, S.borrower.1, e⟩
      · exact ⟨_, S.lender.1, e⟩
    subst j2; rw [addr_le (len j j1)]
    by_cases e : j = k
    · subst e; simp
    · have e1 : c.ata j ≠ c.ata k := fun g => e (ok j (.inl j1) g)
      have e2 : le j ≠ le k := fun g => e (inj j1 hk.1 g)
      simp [e1, e2]
  have h2 : drawn source (c.ata k) ms = outOf (.wallet (le k)) .usdc ms := by
    refine sum_same fun m hm => ?_
    obtain ⟨src, dst, coin, x⟩ := m
    cases src <;> cases coin <;> simp only [reduceCtorEq, false_and, and_false, ite_false]
    rename_i n
    obtain ⟨rfl, g1, g2⟩ := (step_wallets (n := n) st hv hm).1 rfl
    have j1 := sg g1
    rw [own (g2 rfl)]
    by_cases e : who = k
    · subst e; simp
    · have e1 : c.ata k ≠ c.ata who := fun g => e (ok who (.inl j1) g.symm)
      have e2 : le who ≠ le k := fun g => e (inj j1 hk.1 g)
      simp [e1, e2]
  rw [h1, h2] at h; unfold net; omega

/-! ## Counting one more line -/

variable {e : Entry}

theorem solGain_snoc : solGain L k (es ++ [e]) = solGain L k es + solGain L k [e] := by simp [solGain]
theorem usdcGain_snoc : usdcGain L k (es ++ [e]) = usdcGain L k es + usdcGain L k [e] := by simp [usdcGain]
theorem not_about_gain (h : ¬ e.about L) : solGain L k [e] = 0 ∧ usdcGain L k [e] = 0 ∧ callAbout L e = none := by simp [solGain, usdcGain, callAbout, h]
theorem about_gain (h : e.about L) : solGain L k [e] = (e.after.sol k : Int) - e.before.sol k ∧ usdcGain L k [e] = (e.after.usdc k : Int) - e.before.usdc k := by
  simp [solGain, usdcGain, h]

/-! ## The bridge -/

/-- The life so far of the loan at `L`. -/
def Lives (c : Call) (l : Ledger) (es : List Entry) (L : Address) : Prop :=
  ∃ s w0 o tr, l.acc L = .loan s ∧ Stored c L s ∧ Life (le c.treasury) w0 o (view c l L) tr ∧ Tells c L es w0 o tr

/-- Nothing happened to this loan but strays. -/
theorem Lives.outside (H : Lives c l es L) (S : Same c c') (hno : ¬ e.about L) (acc : ∀ s, l.acc L = .loan s → l'.acc L = .loan s)
    (sol : l.sol L ≤ l'.sol L) (time : c.now ≤ c'.now) (rent : 0 < c'.rent)
    (usdc : ∀ t, l.acc (c.ata L) = .usdc t → l.sol (c.ata L) ≤ l'.sol (c.ata L) ∧ ∃ t', l'.acc (c.ata L) = .usdc t' ∧ t.amount ≤ t'.amount)
    (st : ∀ n coin, n + (inside c L l' coin - inside c L l coin) = (match e.act with
      | none => n + (inside e.call L e.after coin - inside e.call L e.before coin) | some _ => n)) : Lives c' l' (es ++ [e]) L := by
  obtain ⟨s, w0, o, tr, h1, h2, h3, T⟩ := H
  have h1' := acc s h1
  obtain ⟨evs, tr', r1, r2, r3, r4⟩ := outside_way (tre := le c.treasury) (w := view c l L) (v := view c' l' L)
    (by simp only [view, h1, h1']) sol time rent (by
      intro b hb; simp only [view, S.ata] at hb ⊢
      cases g : l.acc (c.ata L) with
      | usdc t => rw [g] at hb; simp at hb; subst hb
                  obtain ⟨g1, t', g2, g3⟩ := usdc t g; rw [g2]; exact ⟨_, rfl, g3, g1⟩
      | _ => rw [g] at hb; simp at hb)
  have all : Trace.all (tr ++ tr') = tr.all ++ tr'.all := by simp [Trace.all]
  -- what outsiders do moves no money of a person
  have nets : ∀ n coin, net n coin tr'.all = 0 := by
    intro n coin
    have := run_ind (tre := le c.treasury) (P := fun _ t => (∀ x ∈ t, ∀ who a, x.1 ≠ .call who a) → net n coin (Trace.all t) = 0) (by
      intro w tr e v ms ih hn q
      rw [all_snoc, net_append, ih fun x hx => q x (List.mem_append_left _ hx),
        (outside_spec hn (q (e, ms) (by simp))).2.2.2.2.2]; rfl) evs _ [] _ tr' (by simp [Trace.all, net, into, outOf, sum]) r1
    exact this r2
  have none' : tr'.filterMap callIn = [] := by
    rw [List.filterMap_eq_nil_iff]; rintro ⟨x, ms⟩ hx; have := r2 _ hx; cases x <;> simp_all [callIn]
  have n3 := (not_about_gain (k := L) hno).2.2
  refine ⟨s, w0, o, tr ++ tr', h1', S.stored h2, by rw [S.treasury]; exact life_more h3 r1, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨x, hx, g⟩ := T.born; exact ⟨x, List.mem_append_left _ hx, g⟩
  · rw [List.filterMap_append, List.filterMap_append, T.calls, none']; simp [n3]
  · intro k hk; rw [solGain_snoc, (not_about_gain hno).1, T.sol k (S.person.mp hk), all, net_append, nets]
  · intro ow k hk ok
    rw [usdcGain_snoc, (not_about_gain hno).2.1, S.ata, T.usdc (fun x hx => ow x (List.mem_append_left _ hx)) k (S.person.mp hk) (S.own.mp ok), all, net_append, nets]
  · intro coin
    have q : stray coin tr'.all = inside c L l' coin - inside c L l coin := by
      have e1 := inside_view (c := c') (l := l') (L := L) coin; have e2 := inside_view (c := c) (l := l) (L := L) coin
      have e3 : inside c' L l' coin = inside c L l' coin := by cases coin <;> simp [inside, S.ata]
      cases coin
      · rw [r3]; rfl
      · rw [r4, e1, e2, e3]
    have t := st (strays L coin es) coin
    rw [all, stray_append, q, ← Nat.add_assoc, ← T.strays coin, t]
    unfold strays; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    cases ha : e.act with
    | none => rfl
    | some a => simp only; rw [ite_eq_right fun g => hno ⟨a, ha, g⟩]

/-- One call about this loan, added to a life (or to nothing, for a create). -/
theorem grow (D : Did c l l' L source who a) (len : ∀ k, c.known k → k.length = 32) (T : c.known c.treasury) (sg : ¬ a.free → c.known who)
    (hL : loanOf c a = L) (h3 : c.keys 3 = source) (h0 : c.keys 0 = who)
    (born : ∃ e ∈ es ++ [⟨c, some a, l, l'⟩], e.about L ∧ e.act = some (.create o.id o.bump o.terms) ∧ o.maker = le (e.call.keys 0) ∧ w0 = view e.call e.before L)
    (calls : tr.filterMap callIn = es.filterMap (callAbout L)) (sol : ∀ k, Person c k → solGain L k es = net (le k) .sol tr.all)
    (usdc : OwnMoney L es → ∀ k, Person c k → OwnAccount c k → usdcGain L (c.ata k) es = net (le k) .usdc tr.all)
    (str : ∀ coin, strays L coin (es ++ [⟨c, some a, l, l'⟩]) = w0.has .loan coin + stray coin tr.all +
      (if a = .payOut .usdc ∧ coin = .sol then (view c l L).has .deposit .sol else 0))
    (life : ∀ evs tr', run (le c.treasury) (view c l L) (.call (le who) a :: evs) = some (view c l' L, tr') → Life (le c.treasury) w0 o (view c l' L) (tr ++ tr')) :
    Lives c l' (es ++ [⟨c, some a, l, l'⟩]) L := by
  obtain ⟨v, ms, s, st, hv, eq, F⟩ := D.step
  obtain ⟨s', h1, S⟩ := D.sound
  have : s' = s := by rw [eq] at h1; simp only [after, Ledger.write, set_self] at h1; cases h1; rfl
  subst this
  have vl : v.loan = some (read s') := by
    have : (view c l' L).loan = some (read s') := by simp only [view, h1]
    rw [hv] at this; unfold tidy at this; split at this <;> exact this
  have r : run (le c.treasury) (view c l L) [.call (le who) a, .accounts (tidy v).works (tidy v).frozen] =
      some (view c l' L, [(.call (le who) a, ms), (.accounts (tidy v).works (tidy v).frozen, [])]) := by
    have e : ({ v with works := (tidy v).works, frozen := (tidy v).frozen } : World) = tidy v := by unfold tidy; split <;> rfl
    simp only [run, next, st, hv, e]
  have all : Trace.all (tr ++ [(.call (le who) a, ms), (.accounts (tidy v).works (tidy v).frozen, [])]) = tr.all ++ ms := by simp [Trace.all]
  have ab : Entry.about L ⟨c, some a, l, l'⟩ := ⟨a, rfl, hL⟩
  obtain ⟨-, -, -, -, -, -⟩ := step_spec st
  refine ⟨s', w0, o, _, h1, S, life _ _ r, born, ?_, ?_, ?_, ?_⟩
  · rw [List.filterMap_append, List.filterMap_append, calls]; simp [callIn, callAbout, ab, h0]
  · intro k hk
    rw [solGain_snoc, (about_gain ab).1, sol k hk, all, net_append]
    have := F.sol k (len k hk.1) (hk.2 L S.address).1 (hk.2 L S.address).2
    simp only [net]; omega
  · intro ow k hk ok
    rw [usdcGain_snoc, (about_gain ab).2, usdc (fun x hx => ow x (List.mem_append_left _ hx)) k hk ok, all, net_append]
    rw [F.person len st vl S T sg (fun g => by have := ow _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)) ab ⟨a, rfl, g⟩; rw [← h3, ← h0]; exact this) hk ok]
  · intro coin; rw [str coin, all, stray_append, step_stray st coin, Nat.add_assoc]

theorem strays_snoc_call (hL : loanOf c a = L) (coin : Coin) : strays L coin (es ++ [⟨c, some a, l, l'⟩]) = (match a with
    | .create .. => inside c L l coin
    | .payOut .usdc => (match coin with | .sol => strays L coin es + l.sol (c.ata L) | .usdc => strays L coin es)
    | _ => strays L coin es) := by
  unfold strays; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]; subst hL
  cases a with
  | payOut c' => cases c' <;> cases coin <;> simp only [ite_true]
  | _ => simp only [ite_true]

/-- No call takes the last lamport out of a loan, if there is more in it than the SOL owed. (The refund leaves the rent.) -/
theorem step_leaves_sol {tre : Key} {w v : World} {p : Key} {ms : List Move} (h : step tre w p a = some (v, ms)) (r : 0 < w.rent)
    (rich : ∀ s, w.loan = some s → s.solOwed < w.sol ∧ (s.phase.final = false → s.solOwed = s.holds .sol)) : 0 < v.sol := by
  obtain ⟨t', h1, -, -, -, -, -, b, -⟩ := step_spec h
  have b := b .loan (.inl rfl) .sol
  simp only [World.has] at b
  simp only [rule] at h1
  split at h1
  · rename_i s hs
    obtain ⟨rich, holds⟩ := rich s hs
    cases a with
    | create => simp [Loan.act] at h1
    | payOut c' =>
      cases c' <;> simp only [Loan.act] at h1 <;> (repeat' split at h1) <;> simp at h1 <;> obtain ⟨rfl, rfl⟩ := h1 <;> simp [outOf, into, sum] at b <;> omega
    | accept t =>
      simp only [Loan.act] at h1; split at h1 <;> simp at h1; rename_i hc; obtain ⟨hp, rfl, -⟩ := hc; obtain ⟨rfl, rfl⟩ := h1
      have holds := holds (by rw [hp]; rfl)
      cases e1 : s.terms.lent <;> cases e2 : s.terms.side <;>
        simp [outOf, into, sum, Loan.holds, hp, Terms.coinOf, Terms.stake, Side.other, Coin.other, e1, e2] at b holds <;> omega
    | _ =>
      simp only [Loan.act] at h1 <;> split at h1 <;> simp at h1 <;> obtain ⟨rfl, rfl⟩ := h1 <;> simp [outOf, into, sum] at b <;> (try split at b) <;> omega
  · split at h1
    · split at h1 <;> simp at h1; obtain ⟨-, rfl⟩ := h1; simp [outOf, into, sum] at b; (try split at b) <;> omega
    · cases h1

theorem Did.leaves_sol (D : Did c l l' L source who a) (r : 0 < c.rent) (rich : ∀ s, (view c l L).loan = some s → s.solOwed < l.sol L ∧ (s.phase.final = false → s.solOwed = s.holds .sol)) :
    0 < l'.sol L := by
  obtain ⟨v, ms, s, st, hv, -⟩ := D.step
  have := step_leaves_sol st r rich
  have e : (view c l' L).sol = (tidy v).sol := by rw [hv]
  have e2 : (tidy v).sol = v.sol := by unfold tidy; split <;> rfl
  rw [e2] at e; exact lt_of_lt_of_eq this e.symm

/-- A loan holds more lamports than the SOL owed. -/
theorem Lives.rich (H : Lives c l es L) (pos : 0 < l.sol L) : ∀ s, (view c l L).loan = some s → s.solOwed < l.sol L ∧ (s.phase.final = false → s.solOwed = s.holds .sol) := by
  obtain ⟨-, w0, o, tr, -, -, H, -⟩ := H
  obtain ⟨s, h1, h2, -, h4⟩ := always_solvent H
  intro t ht; rw [h1] at ht; cases ht
  refine ⟨?_, fun f => (h4 f).1⟩
  by_cases p : s.paid
  · rw [p.1]; exact pos
  · have := h2 p; have := H.2.1; simp only [World.has, view] at *; omega

/-- `history_life`, and besides: a loan always has some lamports, so the network never deletes it. -/
theorem history_life_sol (h : History c l es) (hL : c.LoanAddress L) : (l.acc L = .wallet ∧ ∀ e ∈ es, ¬ e.about L) ∨ Lives c l es L ∧ 0 < l.sol L := by
  induction h with
  | start P r k z u => exact .inl ⟨u L hL, by simp⟩
  | @call c l es H J w h h' d G N g R ih =>
    subst g
    obtain ⟨P, Q, r, len⟩ := G.good
    obtain ⟨a, hd, D, sg, -⟩ := run_is_step N P Q R
    rw [hd]
    have T := N.treasury_known
    have sg' : ¬ a.free → c.known (c.keys 0) := fun g => N.signer_known _ (sg g)
    by_cases e : loanOf c a = L
    · rw [e] at D
      rcases ih hL with ⟨i1, i2⟩ | ⟨HL, pos⟩
      · -- the address was unused: only a create passes
        obtain ⟨v, ms, s, st, -⟩ := D.step
        have vl : (view c (w h) L).loan = none := by simp only [view, i1]
        obtain ⟨id, b, t, rfl⟩ : ∃ id b t, a = .create id b t := by
          cases a with
          | create id b t => exact ⟨_, _, _, rfl⟩
          | _ => simp [step, rule, vl] at st
        refine .inr ⟨?_, D.leaves_sol r (by rw [vl]; simp)⟩
        refine (grow (w0 := view c (w h) L) (o := ⟨le (c.keys 0), id, b, t⟩) (tr := []) D len T sg' e rfl rfl
          ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), ⟨_, rfl, e⟩, rfl, rfl, rfl⟩ ?_ ?_ ?_ ?_ ?_)
        · simp only [List.filterMap_nil]; symm; rw [List.filterMap_eq_nil_iff]; intro x hx; exact (not_about_gain (k := L) (i2 x hx)).2.2
        · intro k _; simp only [solGain, Trace.all, List.flatMap_nil, net, into, outOf, sum]
          rw [List.sum_eq_zero]; · rfl
          · simp only [List.mem_map]; rintro _ ⟨x, hx, rfl⟩; simp [i2 x hx]
        · intro _ k _ _; simp only [usdcGain, Trace.all, List.flatMap_nil, net, into, outOf, sum]
          rw [List.sum_eq_zero]; · rfl
          · simp only [List.mem_map]; rintro _ ⟨x, hx, rfl⟩; simp [i2 x hx]
        · intro coin; rw [strays_snoc_call e, inside_view]; simp [Trace.all, stray, sum]
        · intro evs tr' q; exact ⟨vl, r, evs, by simpa using q⟩
      · have pos' := D.leaves_sol r (HL.rich pos)
        obtain ⟨s, w0, o, tr, h1, S, H, T'⟩ := HL
        obtain ⟨x, hx, g⟩ := T'.born
        have vl : (view c (w h) L).loan = some (read s) := by simp only [view, h1]
        refine .inr ⟨grow D len T sg' e rfl rfl ⟨x, List.mem_append_left _ hx, g⟩ T'.calls T'.sol T'.usdc ?_ ?_, pos'⟩
        · intro coin; rw [strays_snoc_call e]
          obtain ⟨v, ms, s', st, -⟩ := D.step
          have q := T'.strays coin
          cases a with
          | create => simp [step, rule, vl, Loan.act] at st
          | payOut c' =>
            cases c' with
            | sol => simpa using q
            | usdc =>
              have : ∃ t, (w h).acc (c.ata L) = .usdc t := by
                cases g : (w h).acc (c.ata L) with
                | usdc t => exact ⟨t, rfl⟩
                | _ => simp [step, rule, Loan.act, view, h1, g] at st
              obtain ⟨t, g⟩ := this
              cases coin <;> simp [q, deposit_view g]
          | _ => simpa using q
        · intro evs tr' q; exact life_more H q
    · have U := D.others L hL (Ne.symm e)
      have na : ¬ Entry.about L ⟨c, some a, w h, w h'⟩ := by rintro ⟨a', g1, g2⟩; cases g1; exact e g2
      rcases ih hL with ⟨i1, i2⟩ | ⟨H, pos⟩
      · refine .inl ⟨U.1.trans i1, fun x hx => ?_⟩
        rcases List.mem_append.mp hx with hx | hx
        · exact i2 x hx
        · rw [List.mem_singleton.mp hx]; exact na
      · refine .inr ⟨H.outside (.refl _) na (fun s g => U.1.trans g) (le_of_eq U.2.1.symm) (le_refl _) r (fun t g => ?_) (fun n coin => ?_), by rw [U.2.1]; exact pos⟩
        · obtain ⟨u1, u2⟩ := U.2.2.1 t g; exact ⟨le_of_eq u2.symm, t, u1, le_refl _⟩
        · have : inside c L (w h') coin = inside c L (w h) coin := by
            cases coin
            · exact U.2.1
            · simp only [inside, Ledger.usdc]
              by_cases g : ∃ t, (w h).acc (c.ata L) = .usdc t
              · obtain ⟨t, g⟩ := g; rw [(U.2.2.1 t g).1, g]
              · push Not at g; have g' := U.2.2.2 g
                split
                · rename_i t q; exact absurd q (g' t)
                · rfl
          simp [this]
  | @others c c' l l' es G O ih =>
    have hL' := O.same.loans.mp hL
    have na : ¬ Entry.about L ⟨c, none, l, l'⟩ := by rintro ⟨a', g1, g2⟩; cases g1
    rcases ih hL' with ⟨i1, i2⟩ | ⟨H, pos⟩
    · refine .inl ⟨O.unused L hL' i1, fun x hx => ?_⟩
      rcases List.mem_append.mp hx with hx | hx
      · exact i2 x hx
      · rw [List.mem_singleton.mp hx]; exact na
    · exact .inr ⟨H.outside O.same na (O.data L · · (by omega)) (O.sol L hL') O.time O.rent (O.usdc L · hL') (fun _ _ => rfl), lt_of_lt_of_le pos (O.sol L hL')⟩

/-- **In every history every loan address is either still unused, or it has exactly one life of the specification, and that life is the real one.** So
everything that is proved about `Life` in ../spec/Theorems.lean is true of the real balances. -/
theorem history_life (h : History c l es) (hL : c.LoanAddress L) : (l.acc L = .wallet ∧ ∀ e ∈ es, ¬ e.about L) ∨ Lives c l es L :=
  (history_life_sol h hL).imp_right And.left

end Code
