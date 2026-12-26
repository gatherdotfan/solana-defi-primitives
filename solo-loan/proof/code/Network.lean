import View
/-!
# The assumptions hold together

For every sensible call `c` there is a network on which all clauses of `Solana` and all of `Live` are true at once: `machine c`. It keeps
a `Ledger`, does what the clauses say, and refuses everything else. So the assumptions contain no contradiction, and no theorem of this folder is
true only because its assumptions can never be met. `Examples.lean` runs real loans on it.
-/
open Aeneas Aeneas.Std Result loan_core SoloLoan

namespace Code

/-- What every real call satisfies: addresses have 32 bytes, numbers fit their types, the canonical bump gives the canonical address, no loan
address signs from outside, and the treasury is no loan. -/
structure Sane (c : Call) : Prop where
  count : ∃ n : Usize, n.val = c.count
  keys : ∀ i, (c.keys i).length = 32
  ata : ∀ k, k.length = 32 → (c.ata k).length = 32
  canonical : ∀ m id, c.known m → (c.canonical m id).1.length = 32 ∧ (∃ b : U8, b.val = (c.canonical m id).2) ∧
    c.derive m id (c.canonical m id).2 = some (c.canonical m id).1
  treasury : c.treasury.length = 32
  now : ∃ t : I64, t.val = c.now
  rent : ∃ x : U64, x.val = c.rent
  signer_known : ∀ k, c.signed k → c.known k
  treasury_known : c.known c.treasury
  quiet : ∀ k, c.LoanAddress k → ¬ c.signed k ∧ ¬ c.signed (c.ata k)
  treasury_apart : ∀ k, c.LoanAddress k → c.treasury ≠ k ∧ c.treasury ≠ c.ata k

/-- Every balance fits a u64, every holder has 32 bytes, no account is longer than the network allows. -/
structure Holds (l : Ledger) : Prop where
  sol : ∀ k, l.sol k < 2 ^ 64
  usdc : ∀ k t, l.acc k = .usdc t → t.amount < 2 ^ 64 ∧ t.holder.length = 32
  loan : ∀ k s, l.acc k = .loan s → s.length < 2 ^ 32

/-- One moment of a call. `early` goes off when lamports are written directly. -/
structure Machine where
  ledger : Ledger
  early : Bool
  holds : Holds ledger

def num64 (x : Nat) (h : x < 2 ^ 64) : U64 := UScalar.ofNatCore x h
@[simp] theorem num64_val (x : Nat) (h : x < 2 ^ 64) : (num64 x h).val = x := by simp [num64]
def key32 (k : Address) (h : k.length = 32) : Array U8 32#usize := Array.make 32#usize k (by simpa using h)
@[simp] theorem key32_val (k : Address) (h : k.length = 32) : (key32 k h).val = k := by simp [key32, Array.make]
theorem usize_of (n : Nat) (h : n < 2 ^ 32) : ∃ x : Usize, x.val = n :=
  ⟨UScalar.ofNatCore n (lt_of_lt_of_le h (by cases System.Platform.numBits_eq with | inl e => simp [UScalarTy.numBits, e] | inr e => simp [UScalarTy.numBits, e])), by simp⟩

open Classical in
/-- Goes on with the accounts `l` if `p` is true and everything still fits; else refuses. -/
noncomputable def go (h : Machine) (p : Prop) (l : Ledger) : Result (core.result.Result Unit logic.Error × Machine) :=
  if g : p ∧ Holds l then ok (.Ok (), ⟨l, h.early, g.2⟩) else ok (.Err logic.Error.AMOUNT, h)

theorem go_inv {h h' : Machine} {p : Prop} {l : Ledger} (e : go h p l = ok (.Ok (), h')) : p ∧ h'.ledger = l ∧ h'.early = h.early := by
  unfold go at e
  split at e
  · rename_i g; simp at e; subst e; exact ⟨g.1, rfl, rfl⟩
  · simp at e
theorem go_ok {h : Machine} {p : Prop} {l : Ledger} (hp : p) (hl : Holds l) : ∃ h', go h p l = ok (.Ok (), h') :=
  ⟨⟨l, h.early, hl⟩, by unfold go; rw [dite_eq_left ⟨hp, hl⟩]⟩

theorem Machine.write_holds {l : Ledger} (h : Holds l) (k : Address) (x : U64) : Holds { l with sol := set l.sol k x.val } :=
  ⟨fun j => by simp only [set]; split <;> [exact x.hBounds; exact h.sol j], h.usdc, h.loan⟩

variable (c : Call) (S : Sane c)

open Classical in
/-- **The network.** Each method does what `lib.rs` and Solana do, and refuses otherwise. -/
noncomputable def machine : actions.Host Machine where
  count _ := ok S.count.choose
  key _ i := ok (key32 (c.keys i.val) (S.keys _))
  is_signer _ i := ok (decide (c.signed (c.keys i.val)))
  is_ours h i := ok (decide (∃ s, h.ledger.acc (c.keys i.val) = .loan s))
  data_len h i := if g : ∃ s, h.ledger.acc (c.keys i.val) = .loan s then ok (usize_of _ (h.holds.loan _ _ g.choose_spec)).choose else ok 0#usize
  data h i := if g : ∃ s, h.ledger.acc (c.keys i.val) = .loan s ∧ s.length = 129
    then ok (.Ok (Array.make 129#usize g.choose (by simpa using g.choose_spec.2))) else fail .panic
  token h i := if g : ∃ t, h.ledger.acc (c.keys i.val) = .usdc t
    then ok (some (key32 g.choose.holder (h.holds.usdc _ _ g.choose_spec).2, num64 g.choose.amount (h.holds.usdc _ _ g.choose_spec).1)) else ok none
  lamports h i := ok (num64 (h.ledger.sol (c.keys i.val)) (h.holds.sol _))
  loan_address _ m id := if g : c.known m.val then ok (key32 (c.canonical m.val id.val).1 (S.canonical _ _ g).1, (S.canonical m.val id.val g).2.1.choose)
    else fail .panic
  ata _ o := ok (key32 (c.ata o.val) (S.ata _ (by simp)))
  treasury _ := ok (key32 c.treasury S.treasury)
  now _ := ok (.Ok S.now.choose)
  rent _ := ok (.Ok S.rent.choose)
  create_loan h p l st :=
    let P := c.keys p.val; let L := c.keys l.val; let x := c.rent - h.ledger.sol L
    go h (h.early = true ∧ h.ledger.acc L = .wallet ∧ (c.Signs st.val L ∨ c.signed L) ∧
      (x = 0 ∨ h.ledger.acc P = .wallet ∧ c.signed P ∧ x ≤ h.ledger.sol P ∧ P ≠ L)) ((h.ledger.paySol P L x).write L (List.replicate 129 0#u8))
  sol_in h f l x :=
    let F := c.keys f.val
    go h (h.early = true ∧ h.ledger.acc F = .wallet ∧ c.signed F ∧ x.val ≤ h.ledger.sol F) (h.ledger.paySol F (c.keys l.val) x.val)
  usdc_in h f u s x :=
    let F := c.keys f.val; let U := c.keys u.val; let S := c.keys s.val
    go h (h.early = true ∧ ∃ a b, h.ledger.acc F = .usdc a ∧ h.ledger.acc U = .usdc b ∧ a.frozen = false ∧ b.frozen = false ∧ c.signed S ∧
      a.mayTake S x.val ∧ x.val ≤ a.amount) (h.ledger.payUsdc F U S x.val)
  usdc_out h u t l x st :=
    let U := c.keys u.val; let T := c.keys t.val; let L := c.keys l.val
    go h (h.early = true ∧ ∃ a b, h.ledger.acc U = .usdc a ∧ h.ledger.acc T = .usdc b ∧ a.frozen = false ∧ b.frozen = false ∧
      (c.Signs st.val L ∨ c.signed L) ∧ a.mayTake L x.val ∧ x.val ≤ a.amount) (h.ledger.payUsdc U T L x.val)
  close h u l st :=
    let U := c.keys u.val; let L := c.keys l.val
    go h (h.early = true ∧ ∃ t, h.ledger.acc U = .usdc t ∧ t.amount = 0 ∧ t.closer = L ∧ (c.Signs st.val L ∨ c.signed L)) (h.ledger.close U L)
  save h l st := go h (∃ s, h.ledger.acc (c.keys l.val) = .loan s ∧ s.length = 129) (h.ledger.write (c.keys l.val) st.val)
  set_lamports h i x := ok ⟨{ h.ledger with sol := set h.ledger.sol (c.keys i.val) x.val }, false, Machine.write_holds h.holds _ x⟩

/-- **Every clause about success holds on it.** -/
theorem machine_solana : Solana (machine c S) c Machine.ledger where
  count h x e := by simp only [machine, ok.injEq] at e; subst e; exact S.count.choose_spec
  key h i k e := by simp only [machine, ok.injEq] at e; subst e; simp
  address i _ := S.keys i
  is_signer h i b e := by simp only [machine, ok.injEq] at e; subst e; simp
  is_ours h i b e := by simp only [machine, ok.injEq] at e; subst e; simp
  data_len h i x s hs e := by
    have g : ∃ s, h.ledger.acc (c.keys i.val) = .loan s := ⟨s, hs⟩
    simp only [machine, dite_eq_left g, ok.injEq] at e; subst e
    rw [(usize_of _ (h.holds.loan _ _ g.choose_spec)).choose_spec]
    exact congrArg _ (Account.loan.inj (hs.symm.trans g.choose_spec)).symm
  data h i st s hs e := by
    simp only [machine] at e; split at e
    · rename_i g; simp only [ok.injEq, core.result.Result.Ok.injEq] at e; subst e
      exact Eq.trans (b := g.choose) (by simp [Array.make]) (Account.loan.inj (hs.symm.trans g.choose_spec.1)).symm
    · simp at e
  token h i o r _ _ e := by
    simp only [machine] at e; split at e
    · rename_i g; simp only [ok.injEq] at e; subst e; exact ⟨g.choose, g.choose_spec, by simp, by simp⟩
    · rename_i g; simp only [ok.injEq] at e; subst e; intro t ht; exact g ⟨t, ht⟩
  lamports h i x e := by simp only [machine, ok.injEq] at e; subst e; simp
  loan_address h m id k b e := by
    simp only [machine] at e; split at e
    swap
    · simp at e
    rename_i g
    simp only [ok.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
    have q := S.canonical m.val id.val g
    rw [q.2.1.choose_spec, key32_val]; exact ⟨rfl, q.2.2⟩
  ata h o k e := by simp only [machine, ok.injEq] at e; subst e; simp
  treasury h k e := by simp only [machine, ok.injEq] at e; subst e; simp
  now h t e := by simp only [machine, ok.injEq, core.result.Result.Ok.injEq] at e; subst e; exact S.now.choose_spec
  rent h x e := by simp only [machine, ok.injEq, core.result.Result.Ok.injEq] at e; subst e; exact S.rent.choose_spec
  create_loan h p l st h' e := by obtain ⟨⟨-, a, b, d⟩, e, -⟩ := go_inv e; exact ⟨a, b, d, e⟩
  sol_in h f l x h' _ e := by obtain ⟨⟨-, a, b, d⟩, e, -⟩ := go_inv e; exact ⟨a, b, d, e⟩
  usdc_in h f u s x h' o _ _ _ e := by
    obtain ⟨⟨-, a, b, h1, h2, h3, h4, h5, h6, h7⟩, e, -⟩ := go_inv e; exact ⟨a, b, h1, h2, h3, h4, h5, h6, h7, e⟩
  usdc_out h u t l x st h' o _ _ _ e := by
    obtain ⟨⟨-, a, b, h1, h2, h3, h4, h5, h6, h7⟩, e, -⟩ := go_inv e; exact ⟨a, b, h1, h2, h3, h4, h5, h6, h7, e⟩
  close h u l st h' t s ht _ _ e := by
    obtain ⟨⟨-, a, h1, h2, h3, h4⟩, e, -⟩ := go_inv e; rw [ht] at h1; cases h1; exact ⟨h2, h3, h4, e⟩
  save h l st h' s _ e := (go_inv e).2.1
  set_lamports h i x h' e := by simp only [machine, ok.injEq] at e; subst e; rfl
  signer_known := S.signer_known
  treasury_known := S.treasury_known
  quiet := S.quiet
  treasury_apart := S.treasury_apart

/-! ## And it does succeed -/

theorem Holds.paySol {l : Ledger} (h : Holds l) (F : l.Fits) {f t : Address} {x : Nat} (hx : x ≤ l.sol f) : Holds (l.paySol f t x) :=
  ⟨fun k => by have := sum_move (t := t) F.1 hx {k}; rw [Finset.sum_singleton] at this; exact this, h.usdc, h.loan⟩

theorem Holds.set {l : Ledger} (h : Holds l) (k : Address) {y : Account} (hy : y = .wallet ∨ ∃ s, y = .loan s ∧ s.length < 2 ^ 32) :
    Holds { l with acc := set l.acc k y } := by
  refine ⟨h.sol, fun j t e => ?_, fun j s e => ?_⟩ <;> by_cases g : j = k
  · simp only [g, set_self] at e; rcases hy with rfl | ⟨s, rfl, -⟩ <;> cases e
  · simp only [set_ne _ _ g] at e; exact h.usdc j t e
  · simp only [g, set_self] at e; rcases hy with rfl | ⟨s', rfl, h1⟩ <;> cases e; exact h1
  · simp only [set_ne _ _ g] at e; exact h.loan j s e

theorem Holds.payUsdc {l : Ledger} (h : Holds l) (F : l.Fits) {f t p : Address} {x : Nat} {a b : Token} (h1 : l.acc f = .usdc a) (h2 : l.acc t = .usdc b)
    (hx : x ≤ a.amount) : Holds (l.payUsdc f t p x) := by
  by_cases e : f = t
  · have : l.payUsdc f t p x = l := by simp [Ledger.payUsdc, e]
    rw [this]; exact h
  refine ⟨by simpa using h.sol, fun k y hy => ?_, fun k s hs => ?_⟩
  · obtain ⟨g1, g2⟩ := payUsdc_kind l f t p k x
    have big : (l.payUsdc f t p x).usdc k < 2 ^ 64 := by
      rw [usdc_move e h1 h2]
      have := sum_move (f := f) (t := t) (x := x) F.2 (by simpa [Ledger.usdc, h1] using hx) {k}; simpa using this
    simp only [Ledger.usdc, hy] at big
    refine ⟨big, ?_⟩
    by_cases q : ∃ a', l.acc k = .usdc a'
    · obtain ⟨a', q⟩ := q
      obtain ⟨b', i1, i2, -⟩ := g1 a' q
      rw [hy] at i1; cases i1; rw [i2]; exact (h.usdc k a' q).2
    · push Not at q; rw [g2 q] at hy; exact absurd hy (q y)
  · obtain ⟨g1, g2⟩ := payUsdc_kind l f t p k x
    by_cases q : ∃ a', l.acc k = .usdc a'
    · obtain ⟨a', q⟩ := q; obtain ⟨b', i1, -⟩ := g1 a' q; rw [hs] at i1; cases i1
    · push Not at q; rw [g2 q] at hs; exact h.loan k s hs

/-- **Every clause about when a method succeeds holds on it too.** -/
theorem machine_live : Live (machine c S) c Machine.ledger (fun h => h.early = true) where
  count _ := ⟨_, rfl⟩
  key _ _ _ := ⟨_, rfl⟩
  is_signer _ _ _ := ⟨_, rfl⟩
  is_ours _ _ _ := ⟨_, rfl⟩
  data_len h i _ := by simp only [machine]; split <;> exact ⟨_, rfl⟩
  data h i s _ hs h9 := by
    have g : ∃ s, h.ledger.acc (c.keys i.val) = .loan s ∧ s.length = 129 := ⟨s, hs, h9⟩
    simp only [machine, dite_eq_left g]; exact ⟨_, rfl⟩
  token h i _ := by simp only [machine]; split <;> exact ⟨_, rfl⟩
  lamports _ _ _ := ⟨_, rfl⟩
  loan_address _ m id g := by simp only [machine, dite_eq_left g]; exact ⟨_, rfl⟩
  ata _ _ _ := ⟨_, rfl⟩
  treasury _ := ⟨_, rfl⟩
  now _ := ⟨_, rfl⟩
  rent _ := ⟨_, rfl⟩
  create_loan h p l st _ _ E F := by
    intro P L x h1 h2 h3
    refine go_ok ⟨E, h1, .inl h2, h3⟩ (Holds.set ?_ L (.inr ⟨_, rfl, by simp⟩))
    rcases h3 with h3 | h3
    · show Holds (h.ledger.paySol P L x); rw [h3, paySol_zero]; exact h.holds
    · exact h.holds.paySol F h3.2.2.1
  sol_in h f l x _ _ E F := by intro A h1 h2 h3; exact go_ok ⟨E, h1, h2, h3⟩ (h.holds.paySol F h3)
  usdc_in h f u s x a b _ _ _ E F := by
    intro A h1 h2 h3 h4 _ h5 h6 h7; exact go_ok ⟨E, a, b, h1, h2, h3, h4, h5, h6, h7⟩ (h.holds.payUsdc F h1 h2 h7)
  usdc_out h u t l x st a b s _ _ _ E F := by
    intro A h1 h2 h3 h4 _ h5 h6 h7; exact go_ok ⟨E, a, b, h1, h2, h3, h4, .inl h5, h6, h7⟩ (h.holds.payUsdc F h1 h2 h7)
  close h u l st t s _ _ E F := by
    intro A h1 _ h3 h4 h5
    exact go_ok ⟨E, t, h1, h3, h4, .inl h5⟩ ((h.holds.paySol F (le_refl _)).set _ (.inl rfl))
  save h l st s _ hs h9 := go_ok ⟨s, hs, h9⟩ (h.holds.set _ (.inr ⟨_, rfl, by simp⟩))
  set_lamports _ _ _ _ _ := ⟨_, rfl⟩
  keeps h h' E := by
    rintro (⟨p, l, st, e⟩ | ⟨f, l, x, e⟩ | ⟨f, u, s, x, e⟩ | ⟨u, t, l, x, st, e⟩ | ⟨u, l, st, e⟩ | ⟨l, st, e⟩) <;> exact (go_inv e).2.2.trans E

end Code
