import Rules
/-!
# Money: in, out, and the same moves in the specification

`Brings` and `Sends` are the exact conditions, `Ledger.bring` and `Ledger.send` the exact effects of the functions `bring`, `send`,
`send_sol` and `send_usdc` of `actions.rs`. `move_bring` and `move_send` say that they are the moves of the specification.
-/
open Aeneas Aeneas.Std Result loan_core SoloLoan

namespace Code

/-! ## What they need and what they do -/

/-- The signer `S` can pay `x` SOL from his wallet. -/
def PaysSol (c : Call) (l : Ledger) (S : Address) (x : Nat) : Prop := l.acc S = .wallet ∧ c.signed S ∧ x ≤ l.sol S
/-- The signer `S` can pay `x` USDC from the account `F` into `U`, as its holder or as a delegate. -/
def PaysUsdc (c : Call) (l : Ledger) (S F U : Address) (x : Nat) : Prop :=
  ∃ a b, l.acc F = .usdc a ∧ l.acc U = .usdc b ∧ a.frozen = false ∧ b.frozen = false ∧ c.signed S ∧ a.mayTake S x ∧ x ≤ a.amount
/-- `S` can bring `x` of the coin into the loan `L`; for USDC from the listed account `F`. Nothing is needed for zero. -/
def Brings (c : Call) (l : Ledger) (coin : Coin) (L S F : Address) (x : Nat) : Prop :=
  x = 0 ∨ match coin with | .sol => PaysSol c l S x | .usdc => PaysUsdc c l S F (c.ata L) x

/-- The same as `Brings`, but only about the signer and his accounts, not about U. This is what a payer must take care of. A signer who pays USDC is a
wallet here: a multisig account of the Token program needs more signatures than this program passes on. -/
def CanPay (c : Call) (l : Ledger) (coin : Coin) (S F : Address) (x : Nat) : Prop :=
  x = 0 ∨ match coin with
    | .sol => PaysSol c l S x
    | .usdc => l.acc S = .wallet ∧ ∃ a, l.acc F = .usdc a ∧ a.frozen = false ∧ c.signed S ∧ a.mayTake S x ∧ x ≤ a.amount

/-- Where the person `k` receives a coin: at the own address, or at the USDC account. -/
def Call.place (c : Call) (coin : Coin) (k : Address) : Address := match coin with | .sol => k | .usdc => c.ata k

/-- `L` can send `x` of the coin to the person `k`, and `T` is the listed account: `k` itself for SOL, the USDC account of `k` for USDC,
which must still belong to `k`. Neither it nor U may be frozen. Nothing is needed for zero. -/
def Sends (c : Call) (l : Ledger) (coin : Coin) (L T k : Address) (x : Nat) : Prop :=
  x = 0 ∨ match coin with
    | .sol => T = k ∧ x ≤ l.sol L
    | .usdc => T = c.ata k ∧ ∃ a b, l.acc (c.ata L) = .usdc a ∧ l.acc (c.ata k) = .usdc b ∧ b.holder = k ∧ a.frozen = false ∧
        b.frozen = false ∧ x ≤ a.amount

/-- `x` goes from the signer `S` into the loan `L`. -/
noncomputable def Ledger.bring (l : Ledger) (c : Call) (coin : Coin) (L S F : Address) (x : Nat) : Ledger :=
  if x = 0 then l else match coin with | .sol => l.paySol S L x | .usdc => l.payUsdc F (c.ata L) S x
/-- `x` goes from the loan `L` to the person `k`. -/
noncomputable def Ledger.send (l : Ledger) (c : Call) (coin : Coin) (L k : Address) (x : Nat) : Ledger :=
  if x = 0 then l else match coin with | .sol => l.paySol L k x | .usdc => l.payUsdc (c.ata L) (c.ata k) L x

/-! ## The Rust does exactly this -/

theorem move_eq (m : Address → Nat) (f t : Address) (x : Nat) (hx : x ≤ m f) :
    set (set m f (m f - x)) t (set m f (m f - x) t + x) = move m f t x := by
  classical
  funext k
  unfold set move
  split_ifs <;> simp_all

theorem Ledger.Fits.pair {l : Ledger} (h : l.Fits) {a b : Address} (e : a ≠ b) : l.sol a + l.sol b < 2 ^ 64 := by
  classical
  have := h.1 {a, b}; rwa [Finset.sum_pair e] at this

variable {H : Type} {J : actions.Host H} {c : Call} {w : H → Ledger} {early : H → Prop} {live : Prop}

/-- **SOL out**: exactly `x` from `l` to `k` itself. -/
theorem send_sol_exact (N : Solana J c w) (V : live → Live J c w early) (h : H) (l t : Usize) (hl : l.val < c.count) (ht : t.val < c.count)
    (k : Array U8 32#usize) (x : U64) {s : List U8} (hs : (w h).acc (c.keys l.val) = .loan s) (F : live → (w h).Fits) :
    Exact live (actions.send_sol J h l t k x) (x.val = 0 ∨ c.keys t.val = k.val ∧ x.val ≤ (w h).sol (c.keys l.val))
      (fun h' => w h' = (w h).paySol (c.keys l.val) k.val x.val) := by
  unfold actions.send_sol
  split
  · rename_i g; subst g; exact Exact.done (.inl (by simp)) (by simp)
  rename_i g
  have g : x.val ≠ 0 := fun e => g (UScalar.eq_of_val_eq (by simpa using e))
  check is_reads N V h t ht k
  · intro hc; exact (hc.resolve_left g).1
  rintro - hk -
  refine Exact.read (Q := fun v => v.val = (w h).sol (c.keys l.val)) (fun v => N.lamports h l v) (fun lv => (V lv).lamports h l hl) ?_
  intro a ha
  refine Exact.pure (sub_spec a x) ?_
  rintro r (⟨h1, z, rfl, hz⟩ | ⟨h1, rfl⟩)
  swap
  · simp only [branch_err, residual_err, ok_bind]
    exact Exact.no fun _ hc => by have := (hc.resolve_left g).2; omega
  simp only [branch_ok, ok_bind]
  refine Exact.read (fun v => N.set_lamports h l z v) (fun lv => (V lv).set_lamports h l z hl (.inl ⟨s, hs⟩)) ?_
  intro h2 e2
  refine Exact.read (Q := fun v => v.val = (w h2).sol (c.keys t.val)) (fun v => N.lamports h2 t v) (fun lv => (V lv).lamports h2 t ht) ?_
  intro b hb
  refine Exact.pure (add_spec b x) ?_
  rintro r (⟨h3, y, rfl, hy⟩ | ⟨h3, rfl⟩)
  swap
  · simp only [branch_err, residual_err, ok_bind]
    refine Exact.no fun lv _ => ?_
    rw [hb, e2] at h3; simp only at h3
    by_cases e : c.keys t.val = c.keys l.val
    · rw [e, set_self] at h3; have := a.hBounds; have : a.val < 2 ^ 64 := by scalar_tac
      omega
    · rw [set_ne _ _ e] at h3; have := (F lv).pair e; omega
  simp only [branch_ok, ok_bind]
  refine Exact.read (fun v => N.set_lamports h2 t y v) (fun lv => (V lv).set_lamports h2 t y ht (.inr (by omega))) ?_
  intro h4 e4
  refine Exact.done (.inr ⟨hk, by omega⟩) ?_
  rw [e4, hy, hb, e2, hz, ha]
  simp only [move_eq _ _ _ _ (ha ▸ h1), Ledger.paySol, hk]

/-- What `usdc_out` and `close` need to be possible: the seeds in `st` give `L`, and no lamports were written directly before. -/
structure CanSign (c : Call) (w : H → Ledger) (early : H → Prop) (h : H) (st : List U8) (L : Address) : Prop where
  signs : c.Signs st L
  early : early h
  fits : (w h).Fits

/-- **USDC out**: exactly `x` from the loan's account to the USDC account of `k`, which still belongs to `k`. -/
theorem send_usdc_exact (N : Solana J c w) (V : live → Live J c w early) (h : H) (st : Array U8 129#usize) (l u t : Usize)
    (hl : l.val < c.count) (hu : u.val < c.count) (ht : t.val < c.count) (k : Array U8 32#usize) (x : U64) {s : List U8}
    (hs : (w h).acc (c.keys l.val) = .loan s) (hU : c.keys u.val = c.ata (c.keys l.val)) (P : Possible c (w h))
    (hL : c.LoanAddress (c.keys l.val)) (hh : c.known k.val) (G : live → CanSign c w early h st.val (c.keys l.val)) :
    Exact live (actions.send_usdc J h st l u t k x) (Sends c (w h) .usdc (c.keys l.val) (c.keys t.val) k.val x.val)
      (fun h' => w h' = (w h).send c .usdc (c.keys l.val) k.val x.val ∧ (live → early h → early h')) := by
  unfold actions.send_usdc
  split
  · rename_i g; subst g; exact Exact.done (.inl (by simp)) ⟨by simp [Ledger.send], fun _ => id⟩
  rename_i g
  have g : x.val ≠ 0 := fun e => g (UScalar.eq_of_val_eq (by simpa using e))
  refine Exact.read (fun v => N.ata h k v) (fun lv => (V lv).ata h k (.inl hh)) ?_
  intro a ha
  check is_reads N V h t ht a
  · intro hc; rw [ha]; exact (hc.resolve_left g).1
  rintro - hk -
  rw [ha] at hk
  check token_reads N V h t ht (.inl hh) hk
  · intro hc; obtain ⟨-, a, b, -, h2, -⟩ := hc.resolve_left g; exact ⟨b, by rw [hk]; exact h2⟩
  rintro ⟨o, y⟩ ⟨b, hb⟩ hv
  obtain ⟨ho, -⟩ := hv b hb
  simp only at ho
  rw [hk] at hb
  refine Exact.pure (ne_spec o k) ?_
  intro r hr
  cases r
  swap
  · simp only [ite_true]
    refine Exact.no fun _ hc => ?_
    obtain ⟨-, a', b', -, h2, h3, -⟩ := hc.resolve_left g
    rw [hb] at h2; cases h2
    have := hr.mpr ((Array.eq_iff o k).mpr (ho.trans h3)); simp at this
  have hr : o.val = k.val := congrArg _ (hr.mp rfl)
  simp only [Bool.false_eq_true, ite_false]
  constructor
  · intro h' e
    obtain ⟨a', b', h1, h2, h3, h4, -, -, h7, h8⟩ := N.usdc_out h u t l x st h' _ g (.inr hL) hU e
    rw [hU] at h1 h8; rw [hk] at h2 h8
    rw [hb] at h2; cases h2
    exact ⟨.inr ⟨hk, a', b, h1, hb, ho.symm.trans hr, h3, h4, h7⟩, by rw [h8, Ledger.send, ite_eq_right g],
      fun lv ea => (V lv).keeps h h' ea (.inr (.inr (.inr (.inl ⟨u, t, l, x, st, e⟩))))⟩
  · intro lv hc
    obtain ⟨-, a', b', h1, h2, h3, h4, h5, h6⟩ := hc.resolve_left g
    rw [hb] at h2; cases h2
    obtain ⟨o1, o2, -⟩ := P.own _ a' hL h1
    exact (V lv).usdc_out h u t l x st a' b s hu ht hl (G lv).early (G lv).fits (by rw [hU]; exact h1) (by rw [hk]; exact hb) h4 h5 hs
      (G lv).signs (by simp [Token.mayTake, o2, o1]) h6

/-- **With wrong seeds nothing leaves and nothing is created.** If the maker, id and bump in `st` do not give the loan address itself, Solana refuses
all three calls that `l` must sign. -/
theorem wrong_seeds (N : Solana J c w) (h h' : H) (st : Array U8 129#usize) (l : Usize) (hL : c.LoanAddress (c.keys l.val))
    (no : ¬ c.Signs st.val (c.keys l.val)) :
    (∀ p, J.create_loan h p l st ≠ ok (.Ok (), h')) ∧
    (∀ u t x o, x.val ≠ 0 → c.Holder o → c.keys u.val = c.ata o → J.usdc_out h u t l x st ≠ ok (.Ok (), h')) ∧
    (∀ u t s, (w h).acc (c.keys u.val) = .usdc t → (w h).acc (c.keys l.val) = .loan s → t.holder = c.keys l.val →
      J.close h u l st ≠ ok (.Ok (), h')) := by
  have q := (N.quiet _ hL).1
  refine ⟨fun p e => ?_, fun u t x o h1 hh h2 e => ?_, fun u t s h1 h2 h3 e => ?_⟩
  · exact ((N.create_loan h p l st h' e).2.1).elim no q
  · obtain ⟨-, -, -, -, -, -, g, -⟩ := N.usdc_out h u t l x st h' o h1 hh h2 e; exact g.elim no q
  · exact (N.close h u l st h' t s h1 h2 h3 e).2.2.1.elim no q

theorem coinOf_sol {b : U8} : b = logic.SOL ↔ coinOf b.val = .sol := by
  simp only [logic.SOL, coinOf]
  constructor
  · intro h; simp [h]
  · intro h; split at h
    · rename_i g; exact UScalar.eq_of_val_eq (by simpa using g)
    · simp at h

/-- **Out**, in the coin that is borrowed: the principal and the fee. Afterwards `early` is still true only for USDC. -/
theorem send_exact (N : Solana J c w) (V : live → Live J c w early) (h : H) (st : Array U8 129#usize) (l u t : Usize)
    (hl : l.val < c.count) (hu : u.val < c.count) (ht : t.val < c.count) (k : Array U8 32#usize) (x : U64) {s : List U8}
    (hs : (w h).acc (c.keys l.val) = .loan s) (hU : c.keys u.val = c.ata (c.keys l.val)) (P : Possible c (w h))
    (hL : c.LoanAddress (c.keys l.val)) (hh : c.known k.val) (S : live → c.Signs st.val (c.keys l.val)) (E : live → coinOf (number st.val 2 1) = .usdc → early h) :
    Exact live (actions.send J h st l u t k x) (Sends c (w h) (coinOf (number st.val 2 1)) (c.keys l.val) (c.keys t.val) k.val x.val)
      (fun h' => w h' = (w h).send c (coinOf (number st.val 2 1)) (c.keys l.val) k.val x.val ∧
        (live → coinOf (number st.val 2 1) = .usdc → early h')) := by
  unfold actions.send
  refine Exact.pure (index_spec st logic.KIND (by simp)) ?_
  intro b hb
  rw [KIND_val] at hb; rw [← hb] at E ⊢
  split
  · rename_i g; rw [coinOf_sol.mp g]
    refine Exact.last (send_sol_exact N V h l t hl ht k x hs (fun _ => P.fits)) (fun hc => hc) ?_
    intro h' hc e
    refine ⟨hc, ?_, fun _ e => by simp at e⟩
    rw [e, Ledger.send]; split
    · rename_i g; rw [g, paySol_zero]
    · rfl
  · rename_i g
    have g : coinOf b.val = .usdc := by cases e : coinOf b.val with
      | sol => exact absurd (coinOf_sol.mpr e) g
      | usdc => rfl
    rw [g] at E ⊢
    refine Exact.last (send_usdc_exact N V h st l u t hl hu ht k x hs hU P hL hh (fun lv => ⟨S lv, E lv rfl, P.fits⟩)) (fun hc => hc) ?_
    intro h' hc e
    exact ⟨hc, e.1, fun lv _ => e.2 lv (E lv rfl)⟩

/-- **In**: exactly `x` from the signer into the loan. -/
theorem bring_exact (N : Solana J c w) (V : live → Live J c w early) (h : H) (p : logic.Payment) (s f l u : Usize)
    (hs : s.val < c.count) (hf : f.val < c.count) (hl : l.val < c.count) (hu : u.val < c.count)
    (hh : c.Holder (c.keys l.val)) (hU : c.keys u.val = c.ata (c.keys l.val)) (F : (w h).Fits) (E : live → early h) (W : live → coinOf p.coin.val = .usdc → p.amount.val ≠ 0 → (w h).acc (c.keys s.val) = .wallet) :
    Exact live (actions.bring J h p s f l u) (Brings c (w h) (coinOf p.coin.val) (c.keys l.val) (c.keys s.val) (c.keys f.val) p.amount.val)
      (fun h' => w h' = (w h).bring c (coinOf p.coin.val) (c.keys l.val) (c.keys s.val) (c.keys f.val) p.amount.val ∧ (live → early h')) := by
  unfold actions.bring
  split
  · rename_i g; exact Exact.done (.inl (by simp [g])) ⟨by simp [Ledger.bring, g], E⟩
  rename_i g
  have g : p.amount.val ≠ 0 := fun e => g (UScalar.eq_of_val_eq (by simpa using e))
  split
  · rename_i g2; rw [coinOf_sol.mp g2]
    constructor
    · intro h' e
      obtain ⟨h1, h2, h3, h4⟩ := N.sol_in h s l p.amount h' g e
      exact ⟨.inr ⟨h1, h2, h3⟩, by rw [h4, Ledger.bring, ite_eq_right g], fun lv => (V lv).keeps h h' (E lv) (.inr (.inl ⟨s, l, _, e⟩))⟩
    · intro lv hc
      obtain ⟨h1, h2, h3⟩ := hc.resolve_left g
      exact (V lv).sol_in h s l p.amount hs hl (E lv) F h1 h2 h3
  · rename_i g2
    have g2 : coinOf p.coin.val = .usdc := by cases e : coinOf p.coin.val with
      | sol => exact absurd (coinOf_sol.mpr e) g2
      | usdc => rfl
    rw [g2]
    constructor
    · intro h' e
      obtain ⟨a, b, h1, h2, h3, h4, h5, h6, h7, h8⟩ := N.usdc_in h f u s p.amount h' _ g hh hU e
      rw [hU] at h2 h8
      exact ⟨.inr ⟨a, b, h1, h2, h3, h4, h5, h6, h7⟩, by rw [h8, Ledger.bring, ite_eq_right g],
        fun lv => (V lv).keeps h h' (E lv) (.inr (.inr (.inl ⟨f, u, s, _, e⟩)))⟩
    · intro lv hc
      obtain ⟨a, b, h1, h2, h3, h4, h5, h6, h7⟩ := hc.resolve_left g
      exact (V lv).usdc_in h f u s p.amount a b hf hu hs (E lv) F h1 (by rw [hU]; exact h2) h3 h4 (W lv g2 g) h5 h6 h7

/-- **Closing U**: only when it is empty; its lamports go to `L`. -/
theorem close_exact (N : Solana J c w) (V : live → Live J c w early) (h : H) (st : Array U8 129#usize) (l u : Usize)
    (hl : l.val < c.count) (hu : u.val < c.count) {s : List U8} {a : Token}
    (hs : (w h).acc (c.keys l.val) = .loan s) (hU : c.keys u.val = c.ata (c.keys l.val)) (P : Possible c (w h))
    (hL : c.LoanAddress (c.keys l.val)) (ha : (w h).acc (c.ata (c.keys l.val)) = .usdc a) (G : live → CanSign c w early h st.val (c.keys l.val)) :
    Exact live (J.close h u l st) (a.amount = 0) (fun h' => w h' = (w h).close (c.ata (c.keys l.val)) (c.keys l.val) ∧ (live → early h')) := by
  obtain ⟨o1, -, o3⟩ := P.own _ a hL ha
  constructor
  · intro h' e
    obtain ⟨h1, -, -, h4⟩ := N.close h u l st h' a s (by rw [hU]; exact ha) hs o1 e
    exact ⟨h1, by rw [h4, hU], fun lv => (V lv).keeps h h' (G lv).early (.inr (.inr (.inr (.inr (.inl ⟨u, l, st, e⟩)))))⟩
  · intro lv h0
    exact (V lv).close h u l st a s hu hl (G lv).early (G lv).fits (by rw [hU]; exact ha) hs h0 o3 (G lv).signs

/-! ## The same moves in the specification -/

variable {l : Ledger} {L S F T k : Address} {coin : Coin} {x : Nat}

/-- The two moves are the ones that `settle` carries out. -/
theorem carry_bring (hS : S.length = 32) : carry c L F l ⟨.wallet (le S), .loan, coin, x⟩ = l.bring c coin L S F x := by
  unfold carry Ledger.bring; cases coin <;> simp only [addr_le hS]
theorem carry_send (hk : k.length = 32) : carry c L F l ⟨.loan, .wallet (le k), coin, x⟩ = l.send c coin L k x := by
  unfold carry Ledger.send; cases coin <;> simp only [addr_le hk]

/-- `L` and its USDC account are two accounts, because `L` is no token account. -/
theorem apart (hl : ∀ t, l.acc L ≠ .usdc t) {a : Token} (hu : l.acc (c.ata L) = .usdc a) : c.ata L ≠ L := fun e => hl a (e ▸ hu)

/-- The USDC account that a signer pays from is never U. -/
theorem source_apart (N : Solana J c w) (P : Possible c l) (hp : PaysUsdc c l S F (c.ata L) x) :
    ∀ K, c.LoanAddress K → F ≠ c.ata K := by
  rintro K hK rfl
  obtain ⟨a, b, h1, -, -, -, h5, h6, -⟩ := hp
  obtain ⟨o1, o2, -⟩ := P.own K a hK h1
  simp only [Token.mayTake, o2, o1] at h6; subst h6
  exact (N.quiet K hK).1 h5

/-- The USDC account of a person is never U. -/
theorem target_apart (P : Possible c l) (hk : Person c k) {b : Token} (h : l.acc (c.ata k) = .usdc b) (hb : b.holder = k) :
    ∀ K, c.LoanAddress K → c.ata k ≠ c.ata K := by
  intro K hK e; rw [e] at h
  exact (hk.2 K hK).1 (hb.symm.trans (P.own K b hK h).1)

/-- **In** is the move of the specification. `S` signed. -/
theorem move_bring (N : Solana J c w) (P : Possible c l) (hL : c.LoanAddress L) (hl : ∀ t, l.acc L ≠ .usdc t) (sg : c.signed S) (h : Brings c l coin L S F x) :
    (view c l L).move ⟨.wallet (le S), .loan, coin, x⟩ = some (view c (l.bring c coin L S F x) L) := by
  unfold Ledger.bring World.move
  by_cases g : x = 0
  · simp [g]
  have q := N.quiet L hL
  have h := h.resolve_left g
  simp only [g, ite_false]
  cases coin with
  | sol =>
    rw [view_sol_in x (fun e : S = L => q.1 (e ▸ sg)) fun a hu => ⟨fun e : c.ata L = S => q.2 (e ▸ sg), apart hl hu⟩]
    rfl
  | usdc =>
    obtain ⟨b, b', h1, hu, h3, h4, -⟩ := id h
    rw [view_usdc_in x (source_apart N P h L hL) h1 hu hl]
    simp [World.debit, World.credit, view, hu, h4]

/-- **Out** is the move of the specification. -/
theorem move_send (P : Possible c l) (hL : c.LoanAddress L) (hl : ∀ t, l.acc L ≠ .usdc t) (hk : k.length = 32) (pk : Person c k) (h : Sends c l coin L T k x) :
    (view c l L).move ⟨.loan, .wallet (le k), coin, x⟩ = some (view c (l.send c coin L k x) L) := by
  unfold Ledger.send World.move
  by_cases g : x = 0
  · simp [g]
  have h := h.resolve_left g
  simp only [g, ite_false]
  cases coin with
  | sol =>
    rw [view_sol_out x (pk.2 L hL).1 fun a hu => ⟨(pk.2 L hL).2.symm, apart hl hu⟩]
    have h2 : x ≤ (view c l L).sol := h.2
    simp only [World.debit, h2, ite_true, World.credit]; rfl
  | usdc =>
    obtain ⟨-, b, b', hu, h2, h3, h4, h5, h6⟩ := h
    rw [view_usdc_out x (target_apart P pk h2 h3 L hL) hu h2 hl]
    simp only [World.debit, view, hu, h6, h4, World.credit]
    simp only [and_self, ite_true, ite_eq_left_iff, reduceCtorEq, imp_false, not_not, decide_eq_true_eq, addr_le hk]
    exact ⟨(pk.2 L hL).1, b', h2, h3, h5⟩

/-- The lamports of U go to L: the move of the specification. -/
theorem move_deposit (hl : ∀ t, l.acc L ≠ .usdc t) {a : Token} (hu : l.acc (c.ata L) = .usdc a) :
    (view c l L).move ⟨.deposit, .loan, .sol, l.sol (c.ata L)⟩ = some (view c (l.paySol (c.ata L) L (l.sol (c.ata L))) L) := by
  have h := apart hl hu
  unfold World.move
  by_cases g : l.sol (c.ata L) = 0
  · simp [g]
  simp only [g, ite_false, World.debit, World.credit, view, Ledger.paySol, hu, le_refl, ite_true, move_from _ _ h, move_to _ _ h]
  rfl

/-- After its whole balance went to a person, U is empty and still there. -/
theorem send_empties (P : Possible c l) (hL : c.LoanAddress L) (pk : Person c k) {a : Token} (hu : l.acc (c.ata L) = .usdc a)
    (h : Sends c l .usdc L T k a.amount) :
    ∃ b, (l.send c .usdc L k a.amount).acc (c.ata L) = .usdc b ∧ b.amount = 0 := by
  unfold Ledger.send; split
  · rename_i g; exact ⟨a, hu, g⟩
  · rename_i g
    obtain ⟨-, a', b, -, h2, h3, -⟩ := h.resolve_left g
    have ap := target_apart P pk h2 h3 L hL
    exact ⟨a.take L a.amount, by simp only [payUsdc_eq ap.symm hu h2, set_ne _ _ ap.symm, set_self], by simp [Token.take]⟩

/-- If the specification allows the payment in, it works for a signer who has the money. -/
theorem brings_of_move (hs : ((view c l L).move ⟨.wallet (le S), .loan, coin, x⟩).isSome) (hm : CanPay c l coin S F x) :
    Brings c l coin L S F x := by
  by_cases g : x = 0
  · exact .inl g
  have hm := hm.resolve_left g
  refine .inr ?_
  cases coin with
  | sol => exact hm
  | usdc =>
    obtain ⟨-, a, h1, h2, h3, h4, h5⟩ := hm
    simp only [World.move, g, ite_false, World.debit, World.credit, view] at hs
    cases hu : l.acc (c.ata L) with
    | usdc b =>
      simp only [hu] at hs
      cases hf : b.frozen
      · exact ⟨a, b, h1, hu, h2, hf, h3, h4, h5⟩
      · simp [hf] at hs
    | _ => simp [hu] at hs

/-- If the specification allows the payment out, it works when the right account is listed. -/
theorem sends_of_move (hs : ((view c l L).move ⟨.loan, .wallet (le k), coin, x⟩).isSome) (hk : k.length = 32)
    (ht : x = 0 ∨ T = c.place coin k) : Sends c l coin L T k x := by
  by_cases g : x = 0
  · exact .inl g
  have ht := ht.resolve_left g
  refine .inr ?_
  simp only [World.move, g, ite_false] at hs
  cases coin with
  | sol =>
    refine ⟨ht, ?_⟩
    simp only [World.debit] at hs
    by_cases h : x ≤ (view c l L).sol
    · exact h
    · simp [h] at hs
  | usdc =>
    refine ⟨ht, ?_⟩
    simp only [World.debit, view] at hs
    cases hu : l.acc (c.ata L) with
    | usdc a =>
      simp only [hu] at hs
      by_cases h : x ≤ a.amount ∧ a.frozen = false
      · simp only [h, and_self, ite_true, World.credit, addr_le hk] at hs
        split at hs
        · rename_i h2
          simp only [decide_eq_true_eq, addr_le hk] at h2
          obtain ⟨-, b, h3, h4, h5⟩ := h2
          exact ⟨a, b, rfl, h3, h4, h.2, h5, h.1⟩
        · simp at hs
      · simp [h] at hs
    | _ => simp [hu] at hs

/-! ## What the moves leave alone -/

@[simp] theorem send_usdc_sol : (l.send c .usdc L k x).sol = l.sol := by unfold Ledger.send; split <;> simp

@[simp] theorem bring_loan (hl : ∀ t, l.acc L ≠ .usdc t) : (l.bring c coin L S F x).acc L = l.acc L := by
  unfold Ledger.bring; split
  · rfl
  · cases coin
    · rfl
    · exact (payUsdc_kind _ _ _ _ _ _).2 hl
@[simp] theorem send_loan (hl : ∀ t, l.acc L ≠ .usdc t) : (l.send c coin L k x).acc L = l.acc L := by
  unfold Ledger.send; split
  · rfl
  · cases coin
    · rfl
    · exact (payUsdc_kind _ _ _ _ _ _).2 hl

/-- U stays a token account, whatever is moved. -/
theorem bring_u {a : Token} (hu : l.acc (c.ata L) = .usdc a) : ∃ b, (l.bring c coin L S F x).acc (c.ata L) = .usdc b := by
  unfold Ledger.bring; split
  · exact ⟨a, hu⟩
  · cases coin
    · exact ⟨a, hu⟩
    · obtain ⟨b, h, -⟩ := (payUsdc_kind l F (c.ata L) S (c.ata L) x).1 a hu; exact ⟨b, h⟩
theorem send_u {a : Token} (hu : l.acc (c.ata L) = .usdc a) : ∃ b, (l.send c coin L k x).acc (c.ata L) = .usdc b := by
  unfold Ledger.send; split
  · exact ⟨a, hu⟩
  · cases coin
    · exact ⟨a, hu⟩
    · obtain ⟨b, h, -⟩ := (payUsdc_kind l (c.ata L) (c.ata k) L (c.ata L) x).1 a hu; exact ⟨b, h⟩

theorem Possible.bring (P : Possible c l) (h : Brings c l coin L S F x) : Possible c (l.bring c coin L S F x) := by
  unfold Ledger.bring; split
  · exact P
  · rename_i g; have h := h.resolve_left g
    cases coin
    · exact P.paySol h.2.2
    · obtain ⟨a, b, h1, h2, -, -, -, -, h7⟩ := h; exact P.payUsdc h1 h2 h7
theorem Possible.send (P : Possible c l) (h : Sends c l coin L T k x) : Possible c (l.send c coin L k x) := by
  unfold Ledger.send; split
  · exact P
  · rename_i g; have h := h.resolve_left g
    cases coin
    · exact P.paySol h.2
    · obtain ⟨-, a, b, h1, h2, -, -, -, h7⟩ := h; exact P.payUsdc h1 h2 h7

/-- A loan address is no token account. -/
theorem Possible.no_token (P : Possible c l) {K : Address} (hK : c.LoanAddress K) (a : Token) : l.acc K ≠ .usdc a := by
  intro e; have := P.kind K hK; rw [e] at this; simp at this

/-- The USDC account of another loan `K` is neither `L` nor U. -/
theorem ata_apart (P : Possible c l) {K : Address} (hL : c.LoanAddress L) (hK : c.LoanAddress K) (e : K ≠ L)
    (b : Token) (hb : l.acc (c.ata K) = .usdc b) : c.ata K ≠ L ∧ c.ata K ≠ c.ata L :=
  ⟨fun g => P.no_token hL b (g ▸ hb), fun g => e ((P.own K b hK hb).1.symm.trans (P.own L b hL (g ▸ hb)).1)⟩

variable {K : Address} {a : Token}

theorem others_bring (N : Solana J c w) (P : Possible c l) (hL : c.LoanAddress L) (sg : c.signed S)
    (h : Brings c l coin L S F x) (hK : c.LoanAddress K) (e : K ≠ L) : Untouched c l (l.bring c coin L S F x) K := by
  have q := N.quiet K hK
  have ap := ata_apart P hL hK e
  unfold Ledger.bring; split
  · exact Untouched.rfl' c l K
  · rename_i g; have h := h.resolve_left g
    cases coin
    · exact other_sol x (fun g : K = S => q.1 (g ▸ sg)) e fun b hb => ⟨fun g : c.ata K = S => q.2 (g ▸ sg), (ap b hb).1⟩
    · obtain ⟨f, a, hf, hu, -⟩ := id h
      exact other_usdc x (fun g => P.no_token hK f (g ▸ hf)) (fun g => P.no_token hK a (g ▸ hu))
        fun b hb => ⟨(source_apart N P h K hK).symm, (ap b hb).2⟩

theorem others_send (P : Possible c l) (hL : c.LoanAddress L) (pk : Person c k)
    (h : Sends c l coin L T k x) (hK : c.LoanAddress K) (e : K ≠ L) : Untouched c l (l.send c coin L k x) K := by
  have ap := ata_apart P hL hK e
  unfold Ledger.send; split
  · exact Untouched.rfl' c l K
  · rename_i g; have h := h.resolve_left g
    cases coin
    · exact other_sol x e (pk.2 K hK).1.symm fun b hb => ⟨(ap b hb).1, (pk.2 K hK).2.symm⟩
    · obtain ⟨-, a, b, hu, h2, h3, -⟩ := h
      exact other_usdc x (fun g => P.no_token hK a (g ▸ hu)) (fun g => P.no_token hK b (g ▸ h2))
        fun d hd => ⟨(ap d hd).2, (target_apart P pk h2 h3 K hK).symm⟩

theorem others_write (P : Possible c l) (hL : c.LoanAddress L) (s : List U8) (e : K ≠ L) : Untouched c l (l.write L s) K :=
  other_set (by simp) e fun b hb g => P.no_token hL b (g ▸ hb)

theorem others_close (P : Possible c l) (hL : c.LoanAddress L) (hu : l.acc (c.ata L) = .usdc a) (hK : c.LoanAddress K) (e : K ≠ L) :
    Untouched c l (l.close (c.ata L) L) K := by
  have ap := ata_apart P hL hK e
  have h1 : K ≠ c.ata L := fun g => P.no_token hK a (g ▸ hu)
  rw [close_eq]
  exact (other_sol _ h1 e fun b hb => ⟨(ap b hb).2, (ap b hb).1⟩).trans (other_set (by simp) h1 fun b hb => (ap b hb).2)

end Code
