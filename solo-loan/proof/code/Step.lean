import Decide
import Lemmas
/-!
# From the moves to a whole step

`Moved` is what one or more payments did, in both worlds at once: on the real accounts and in the specification. It is built with
`Moved.bring`, `Moved.send` and `Moved.trans`. `Moved.did` turns it, together with the decision of the program, into the final statement `Did`.
-/
open Aeneas Aeneas.Std Result loan_core SoloLoan

namespace Code

theorem v0 : (0#usize).val = 0 := by simp
theorem v1 : (1#usize).val = 1 := by simp
theorem v2 : (2#usize).val = 2 := by simp
theorem v3 : (3#usize).val = 3 := by simp
theorem v4 : (4#usize).val = 4 := by simp
theorem v5 : (5#usize).val = 5 := by simp

/-- A step of the specification from its two halves: the decision and the money. -/
theorem step_of {tre who : Key} {W V : World} {a : Act} {s : Loan} {ms : List Move} (h1 : rule tre W who a = some (s, ms)) (h2 : W.moves ms = some V) :
    step tre W who a = some ({ V with loan := some s, u := if a = .payOut .usdc then none else V.u }, ms) := by
  simp only [step, h1, h2]

/-- And back. -/
theorem step_inv {tre who : Key} {W : World} {a : Act} (h : (step tre W who a).isSome) :
    ∃ s ms V, rule tre W who a = some (s, ms) ∧ W.moves ms = some V := by
  simp only [step] at h
  split at h
  · simp at h
  · rename_i s ms h1; split at h
    · simp at h
    · rename_i V h2; exact ⟨s, ms, V, h1, h2⟩

theorem coin_sol {n : Nat} (h : coinOf n = .sol) : n = 0 := by unfold coinOf at h; split at h <;> simp_all
theorem coin_usdc {n : Nat} (h : coinOf n = .usdc) (h1 : n ≤ 1) : n = 1 := by
  unfold coinOf at h; split at h
  · simp at h
  · omega

theorem moves_one {W V : World} {m : Move} (h : W.move m = some V) : W.moves [m] = some V := by simp [World.moves, h]
theorem moves_two {W V V' : World} {m m' : Move} (h : W.move m = some V) (h' : V.move m' = some V') : W.moves [m, m'] = some V' := by
  simp [World.moves, h, h']
theorem moves_head {W V : World} {m : Move} {ms : List Move} (h : W.moves (m :: ms) = some V) : (W.move m).isSome := by
  simp only [World.moves] at h; split at h <;> simp_all

theorem moves_cons {W V : World} {m : Move} {ms : List Move} (h : W.moves (m :: ms) = some V) : ∃ U, W.move m = some U ∧ U.moves ms = some V := by
  simp only [World.moves] at h; split at h
  · rename_i U g; exact ⟨U, g, h⟩
  · simp at h
theorem moves_append {W V V' : World} {ms ms' : List Move} (h : W.moves ms = some V) (h' : V.moves ms' = some V') : W.moves (ms ++ ms') = some V' := by
  induction ms generalizing W with
  | nil => simp only [World.moves, Option.some.injEq] at h; subst h; exact h'
  | cons m ms ih => obtain ⟨U, g1, g2⟩ := moves_cons h; simp only [List.cons_append, World.moves, g1]; exact ih g2

variable {H : Type} {J : actions.Host H} {c : Call} {w : H → Ledger} {early : H → Prop} {live : Prop} {l l1 l2 : Ledger} {L S F T k : Address} {coin : Coin} {x : Nat}

/-! ## Who can be a party -/

/-- Whoever signs is a person. -/
theorem signer_person (N : Solana J c w) (h : c.signed S) : Person c S :=
  ⟨N.signer_known S h, fun K hK => ⟨fun e => (N.quiet K hK).1 (e ▸ h), fun e => (N.quiet K hK).2 (e ▸ h)⟩⟩
theorem treasury_person (N : Solana J c w) : Person c c.treasury := ⟨N.treasury_known, N.treasury_apart⟩

/-! ## New data in L does not matter to the money -/

theorem set_comm {α : Type} (m : Address → α) {i j : Address} (h : i ≠ j) (y z : α) : set (set m i y) j z = set (set m j z) i y := by
  funext k; simp only [set]; split_ifs with h1 h2 <;> first | rfl | exact absurd (h2.symm.trans h1) h
@[simp] theorem set_set {α : Type} (m : Address → α) (i : Address) (y z : α) : set (set m i y) i z = set m i z := by
  funext k; simp only [set]; split <;> rfl
@[simp] theorem write_write (l : Ledger) (L : Address) (s s' : List U8) : (l.write L s).write L s' = l.write L s' := by simp [Ledger.write]
@[simp] theorem write_self (l : Ledger) (L : Address) (s : List U8) : (l.write L s).acc L = .loan s := by simp [Ledger.write]
/-- Writing what is there already. -/
theorem write_same {s : List U8} (h : l.acc L = .loan s) : l.write L s = l := by
  have : set l.acc L (.loan s) = l.acc := by
    funext k; simp only [set]; split
    · rename_i e; rw [e, h]
    · rfl
  simp only [Ledger.write, this]
theorem write_token {s : List U8} (hl : ∀ t, l.acc L ≠ .usdc t) (j : Address) (a : Token) : (l.write L s).acc j = .usdc a ↔ l.acc j = .usdc a := by
  by_cases e : j = L
  · subst e; simp [hl]
  · simp only [Ledger.write, set_ne _ _ e]

theorem write_payUsdc {f t p : Address} {s : List U8} (hl : ∀ t, l.acc L ≠ .usdc t) : (l.write L s).payUsdc f t p x = (l.payUsdc f t p x).write L s := by
  by_cases e : f = t
  · simp [Ledger.payUsdc, e]
  by_cases g : (∃ a, l.acc f = .usdc a) ∧ ∃ b, l.acc t = .usdc b
  · obtain ⟨⟨a, ha⟩, b, hb⟩ := g
    have n1 : f ≠ L := fun g => hl a (g ▸ ha)
    have n2 : t ≠ L := fun g => hl b (g ▸ hb)
    rw [payUsdc_eq e ((write_token hl _ _).mpr ha) ((write_token hl _ _).mpr hb), payUsdc_eq e ha hb]
    simp only [Ledger.write, set_comm _ n1.symm, set_comm _ n2.symm]
  · have no : ∀ m : Ledger, ¬ ((∃ a, m.acc f = .usdc a) ∧ ∃ b, m.acc t = .usdc b) → m.payUsdc f t p x = m := by
      intro m g; unfold Ledger.payUsdc; rw [ite_eq_right e]; split
      · rename_i a b h1 h2; exact absurd ⟨⟨a, h1⟩, b, h2⟩ g
      · rfl
    rw [no l g, no]; simpa only [write_token hl] using g

theorem write_send {s : List U8} (hl : ∀ t, l.acc L ≠ .usdc t) : (l.write L s).send c coin L k x = (l.send c coin L k x).write L s := by
  unfold Ledger.send; split
  · rfl
  · cases coin
    · rfl
    · exact write_payUsdc hl
theorem write_bring {s : List U8} (hl : ∀ t, l.acc L ≠ .usdc t) : (l.write L s).bring c coin L S F x = (l.bring c coin L S F x).write L s := by
  unfold Ledger.bring; split
  · rfl
  · cases coin
    · rfl
    · exact write_payUsdc hl
theorem sends_write {s : List U8} (hl : ∀ t, l.acc L ≠ .usdc t) : Sends c (l.write L s) coin L T k x ↔ Sends c l coin L T k x := by
  unfold Sends; cases coin <;> simp only [write_token hl, write_sol]
/-- The signer is not `L`. -/
theorem brings_write {s : List U8} (hl : ∀ t, l.acc L ≠ .usdc t) (h : S ≠ L) : Brings c (l.write L s) coin L S F x ↔ Brings c l coin L S F x := by
  unfold Brings PaysSol PaysUsdc; cases coin <;> simp only [write_token hl, write_sol]
  simp only [Ledger.write, set_ne _ _ h]

/-! ## Payments, in both worlds at once -/

/-- The payments `ms` lead from the accounts `l` to `l1`, really and in the specification; no other loan is touched. -/
structure Moved (c : Call) (L source : Address) (l : Ledger) (ms : List Move) (l1 : Ledger) : Prop where
  real : settle c L source ms l = l1
  model : (view c l L).moves ms = some (view c l1 L)
  others : ∀ K, c.LoanAddress K → K ≠ L → Untouched c l l1 K
  possible : Possible c l1
  loan : l1.acc L = l.acc L
  flows : Flows c L source l ms l1

theorem flows_bring (N : Solana J c w) (P : Possible c l) (hL : c.LoanAddress L) (hS : S.length = 32) (sg : c.signed S) (h : Brings c l coin L S F x) :
    Flows c L F l [⟨.wallet (le S), .loan, coin, x⟩] (l.bring c coin L S F x) := by
  by_cases g : x = 0
  · subst g
    constructor
    · intro k _ _ _; simp [Ledger.bring, outOf, into, sum]
    · intro j _; cases coin <;> simp [Ledger.bring, drawn, arrives, sum]
  have h := h.resolve_left g
  cases coin with
  | sol =>
    obtain ⟨-, -, h3⟩ := h
    constructor
    · intro k hk n1 n2
      simp only [Ledger.bring, ite_eq_right g, Ledger.paySol, outOf, into, sum]
      by_cases e : k = S
      · subst e; rw [move_from _ _ n1]; simp; omega
      · have : le S ≠ le k := fun q => e (le_inj (hk.trans hS.symm) q.symm)
        rw [move_ne _ _ e n1]; simp [this]
    · intro j _; simp [Ledger.bring, g, drawn, arrives, sum, Ledger.usdc]
  | usdc =>
    obtain ⟨t, b, h1, h2, -, -, -, -, h7⟩ := id h
    have ap := source_apart N P h L hL
    constructor
    · intro k _ _ _; simp [Ledger.bring, g, outOf, into, sum]
    · intro j nj
      simp only [Ledger.bring, ite_eq_right g, usdc_move ap h1 h2, drawn, arrives, sum]
      by_cases e : j = F
      · subst e; rw [move_from _ _ ap]; simp [Ledger.usdc, h1]; omega
      · rw [move_ne _ _ e nj]; simp [e]

theorem flows_send (P : Possible c l) (hL : c.LoanAddress L) (hk : k.length = 32) (pk : Person c k) (h : Sends c l coin L T k x) (source : Address) :
    Flows c L source l [⟨.loan, .wallet (le k), coin, x⟩] (l.send c coin L k x) := by
  by_cases g : x = 0
  · subst g
    constructor
    · intro k _ _ _; simp [Ledger.send, outOf, into, sum]
    · intro j _; cases coin <;> simp [Ledger.send, drawn, arrives, sum]
  have h := h.resolve_left g
  cases coin with
  | sol =>
    constructor
    · intro j hj n1 n2
      simp only [Ledger.send, ite_eq_right g, Ledger.paySol, outOf, into, sum]
      by_cases e : j = k
      · subst e; rw [move_to _ _ n1.symm]; simp
      · have : le k ≠ le j := fun q => e (le_inj (hj.trans hk.symm) q.symm)
        rw [move_ne _ _ n1 e]; simp [this]
    · intro j _; simp [Ledger.send, g, drawn, arrives, sum, Ledger.usdc]
  | usdc =>
    obtain ⟨-, t, b, h1, h2, h3, -, -, h6⟩ := h
    have ap := (target_apart P pk h2 h3 L hL).symm
    constructor
    · intro j _ _ _; simp [Ledger.send, g, outOf, into, sum]
    · intro j nj
      simp only [Ledger.send, ite_eq_right g, usdc_move ap h1 h2, drawn, arrives, sum, addr_le hk]
      by_cases e : j = c.ata k
      · subst e; rw [move_to _ _ ap]; simp
      · rw [move_ne _ _ nj e]; simp [Ne.symm e]

theorem Flows.trans {source : Address} {ms ms' : List Move} (h : Flows c L source l ms l1) (g : Flows c L source l1 ms' l2) :
    Flows c L source l (ms ++ ms') l2 := by
  constructor
  · intro k h1 h2 h3; have a := h.sol k h1 h2 h3; have b := g.sol k h1 h2 h3
    simp only [outOf, into, sum_append] at *; omega
  · intro j h1; have a := h.usdc j h1; have b := g.usdc j h1
    simp only [drawn, arrives, sum_append] at *; omega

/-- New data in L move nothing. -/
theorem Flows.write {source : Address} {ms : List Move} (h : Flows c L source l ms l1) (nl : ∀ t, l1.acc L ≠ .usdc t) (s : List U8) :
    Flows c L source l ms (l1.write L s) := by
  refine ⟨h.sol, fun j h1 => ?_⟩
  rw [← h.usdc j h1]; congr 1
  by_cases e : j = L
  · subst e; have := nl; cases g : l1.acc j <;> simp_all [Ledger.usdc]
  · simp only [Ledger.usdc, Ledger.write, set_ne _ _ e]

theorem Moved.none (P : Possible c l) (source : Address) : Moved c L source l [] l :=
  ⟨rfl, rfl, fun K _ _ => Untouched.rfl' c l K, P, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩
theorem Moved.bring (N : Solana J c w) (P : Possible c l) (hL : c.LoanAddress L) (hS : S.length = 32) (sg : c.signed S) (h : Brings c l coin L S F x) :
    Moved c L F l [⟨.wallet (le S), .loan, coin, x⟩] (l.bring c coin L S F x) :=
  ⟨carry_bring hS, moves_one (move_bring N P hL (P.no_token hL) sg h), fun _ hK e => others_bring N P hL sg h hK e, P.bring h, bring_loan (P.no_token hL), flows_bring N P hL hS sg h⟩
theorem Moved.send (P : Possible c l) (hL : c.LoanAddress L) (hk : k.length = 32) (pk : Person c k) (h : Sends c l coin L T k x) (source : Address) :
    Moved c L source l [⟨.loan, .wallet (le k), coin, x⟩] (l.send c coin L k x) :=
  ⟨carry_send hk, moves_one (move_send P hL (P.no_token hL) hk pk h), fun _ hK e => others_send P hL pk h hK e, P.send h, send_loan (P.no_token hL), flows_send P hL hk pk h source⟩
theorem Moved.trans {source : Address} {ms ms' : List Move} (h : Moved c L source l ms l1) (g : Moved c L source l1 ms' l2) :
    Moved c L source l (ms ++ ms') l2 :=
  ⟨by rw [settle, List.foldl_append]; exact (congrArg _ h.real).trans g.real, moves_append h.model g.model,
    fun K hK e => (h.others K hK e).trans (g.others K hK e), g.possible, g.loan.trans h.loan, h.flows.trans g.flows⟩

/-- **The final statement from its parts**, for every action except the payout of USDC: the program decided `s` and `ms`, the payments were made, and
`s` was written into `L`. -/
theorem Moved.did {source who : Address} {a : Act} {ms : List Move} {s : List U8} (M : Moved c L source l ms l1) (hL : c.LoanAddress L)
    (r : rule (le c.treasury) (view c l L) (le who) a = some (read s, ms)) (ha : a ≠ .payOut .usdc) (S : Stored c L s) :
    Did c l (l1.write L s) L source who a where
  step := by
    refine ⟨_, ms, s, step_of r M.model, ?_, ?_, M.flows.write (M.possible.no_token hL) s⟩
    · rw [view_write _ (M.possible.no_token hL)]; simp only [ha, ite_false]; exact (tidy_view _).symm
    · simp only [after, ha, ite_false, M.real]
  others K hK e := (M.others K hK e).trans (others_write M.possible hL _ e)
  sound := ⟨s, by simp, S⟩
  possible := M.possible.write _

/-! ## Lamports, for the rent rule -/

/-- Only the loan, U and the persons named in the moves can have other lamports after a call. -/
theorem settle_sol {source k : Address} (h1 : k ≠ L) (h2 : k ≠ c.ata L) : ∀ (ms : List Move) (l : Ledger),
    (∀ m ∈ ms, m.coin = .sol → m.src ≠ .wallet (le k) ∧ m.dst ≠ .wallet (le k)) → k.length = 32 →
    (∀ m ∈ ms, ∀ n, m.src = .wallet n ∨ m.dst = .wallet n → n < 256 ^ 32) → (settle c L source ms l).sol k = l.sol k := by
  intro ms; induction ms with
  | nil => intros; rfl
  | cons m ms ih =>
    intro l h3 h4 h5
    have : (carry c L source l m).sol k = l.sol k := by
      obtain ⟨src, dst, coin, x⟩ := m
      have q := h3 _ (List.mem_cons_self ..); have q5 := h5 _ (List.mem_cons_self ..)
      have ne : ∀ n, (src = .wallet n ∨ dst = .wallet n) → coin = .sol → k ≠ addr n := by
        intro n hn hc e
        have : le k = n := by rw [e, le_addr (q5 n hn)]
        subst this; rcases hn with hn | hn
        · exact (q hc).1 hn
        · exact (q hc).2 hn
      unfold carry; split
      · rfl
      · dsimp only; split
        · exact move_ne _ _ (ne _ (.inl rfl) rfl) h1
        · exact move_ne _ _ h1 (ne _ (.inr rfl) rfl)
        · exact move_ne _ _ h2 h1
        · simp
        · simp
        · rfl
    rw [settle, List.foldl]
    exact (ih _ (fun m hm => h3 m (List.mem_cons_of_mem _ hm)) h4 (fun m hm => h5 m (List.mem_cons_of_mem _ hm))).trans this

/-! ## A new loan -/

/-- **create_loan**: only at an unused address; the payer adds what is missing for the rent. (`F` does not matter.) -/
theorem create_loan_exact (N : Solana J c w) (V : live → Live J c w early) (h : H) (st : Array U8 129#usize) (p i : Usize) (F : Address)
    (hp : p.val < c.count) (hi : i.val < c.count) (P : Possible c (w h)) (E : live → early h) (sg : c.Signs st.val (c.keys i.val)) (hL : c.LoanAddress (c.keys i.val)) :
    Exact live (J.create_loan h p i st)
      ((w h).acc (c.keys i.val) = .wallet ∧ Brings c (w h) .sol (c.keys i.val) (c.keys p.val) F (c.rent - (w h).sol (c.keys i.val)))
      (fun h' => w h' = ((w h).bring c .sol (c.keys i.val) (c.keys p.val) F (c.rent - (w h).sol (c.keys i.val))).write (c.keys i.val) (List.replicate 129 0#u8) ∧
        (live → early h')) := by
  constructor
  · intro h' e
    obtain ⟨h1, -, h3, h4⟩ := N.create_loan h p i st h' e
    refine ⟨⟨h1, h3.imp id fun q => ⟨q.1, q.2.1, q.2.2.1⟩⟩, ?_, fun lv => (V lv).keeps h h' (E lv) (.inl ⟨p, i, st, e⟩)⟩
    rw [h4, Ledger.bring]; split
    · rename_i g; rw [g, paySol_zero]
    · rfl
  · rintro lv ⟨h1, h2⟩
    exact (V lv).create_loan h p i st hp hi (E lv) P.fits h1 sg
      (h2.imp id fun q => ⟨q.1, q.2.1, q.2.2, fun e => (N.quiet _ hL).1 (e ▸ q.2.1)⟩)

end Code
