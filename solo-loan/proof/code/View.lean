import Bytes
import Model
/-!
# The real bytes and balances as the specification sees them

`read` turns the 129 bytes into the `Loan` of the specification (../spec/Model.lean), `view` turns the accounts around one loan into its
`World`. `settle` carries out the money moves of the specification on the real accounts. `Did` puts it together: what a successful
call must have done. The lemmas at the end say what each change of the accounts does to a `view`.
-/
open Aeneas Aeneas.Std Result loan_core SoloLoan

namespace Code

/-! ## The bytes -/

def coinOf (b : Nat) : Coin := if b = 0 then .sol else .usdc
def sideOf (b : Nat) : Side := if b = 0 then .borrower else .lender
def phaseOf : Nat → Phase
  | 1 => .opened
  | 2 => .active
  | 3 => .repaid
  | 4 => .defaulted
  | _ => .cancelled
/-- An i64 from its 8 bytes. -/
def signed (n : Nat) : Int := if n < 2 ^ 63 then n else n - 2 ^ 64

/-- The 30 bytes of the terms, from place `i`. -/
def terms (s : List U8) (i : Nat) : Terms where
  side := sideOf (number s i 1)
  lent := coinOf (number s (i + 1) 1)
  P := number s (i + 2) 8
  C := number s (i + 10) 8
  R := number s (i + 18) 8
  T := number s (i + 26) 4

/-- The 129 bytes, as in the table of the design. -/
def read (s : List U8) : Loan where
  phase := phaseOf (number s 0 1)
  terms := terms s 1
  deadline := signed (number s 31 8)
  endedAt := signed (number s 39 8)
  borrower := number s 47 32
  lender := number s 79 32
  id := number s 111 8
  bump := number s 119 1
  solOwed := number s 120 8
  usdcPaid := number s 128 1 ≠ 0

/-- The specification names a person by a number; this is the address again. -/
def addr (n : Key) : Address := toBytes 32 n

/-- A person or program that can be a party: a known address, but no loan address and no USDC account of one. -/
def Person (c : Call) (k : Address) : Prop := c.known k ∧ ∀ K, c.LoanAddress K → k ≠ K ∧ k ≠ c.ata K

/-- **A loan as this program stores it.** The length; a valid phase, side and kind; the fee fits; the saved maker, id and bump give the
address `L` itself, so L can sign for its USDC; no party is a loan; before accept and after cancel both parties are the maker. -/
structure Stored (c : Call) (L : Address) (s : List U8) : Prop where
  len : s.length = 129
  phase : 1 ≤ number s 0 1 ∧ number s 0 1 ≤ 5
  side : number s 1 1 ≤ 1
  kind : number s 2 1 ≤ 1
  fee : (terms s 1).P + SoloLoan.fee (terms s 1).P < 2 ^ 64
  signs : c.Signs s L
  address : c.LoanAddress L
  borrower : Person c (bytes s 47 32)
  lender : Person c (bytes s 79 32)
  maker : number s 0 1 = 1 ∨ number s 0 1 = 5 → bytes s 47 32 = bytes s 79 32

/-- **At `L` there is a loan of this program**, as `create` writes it or a later action leaves it. -/
def Sound (c : Call) (l : Ledger) (L : Address) : Prop := ∃ s, l.acc L = .loan s ∧ Stored c L s

/-! ## The accounts -/

open Classical in
/-- The accounts around the address `L`, as the `World` of the specification. -/
noncomputable def view (c : Call) (l : Ledger) (L : Address) : World where
  loan := match l.acc L with | .loan s => some (read s) | _ => none
  sol := l.sol L
  u := match l.acc (c.ata L) with | .usdc t => some ⟨t.amount, l.sol (c.ata L)⟩ | _ => none
  rent := c.rent
  now := c.now
  works := fun k => decide (addr k ≠ L ∧ ∃ t, l.acc (c.ata (addr k)) = .usdc t ∧ t.holder = addr k ∧ t.frozen = false)
  frozen := match l.acc (c.ata L) with | .usdc t => t.frozen | _ => false

/-- When U is gone, nobody asks any more whether it was frozen. (An empty frozen U can be closed.) -/
def tidy (v : World) : World := if v.u = none then { v with frozen := false } else v

/-- One money move of the specification, on the real accounts. `source` is the USDC account that the signer listed. -/
noncomputable def carry (c : Call) (L source : Address) (l : Ledger) (m : Move) : Ledger :=
  if m.amount = 0 then l else
  match m.src, m.dst, m.coin with
  | .wallet k, .loan, .sol => l.paySol (addr k) L m.amount
  | .loan, .wallet k, .sol => l.paySol L (addr k) m.amount
  | .deposit, .loan, .sol => l.paySol (c.ata L) L m.amount
  | .wallet k, .loan, .usdc => l.payUsdc source (c.ata L) (addr k) m.amount
  | .loan, .wallet k, .usdc => l.payUsdc (c.ata L) (c.ata (addr k)) L m.amount
  | _, _, _ => l

/-- All moves, one after the other. -/
noncomputable def settle (c : Call) (L source : Address) (ms : List Move) (l : Ledger) : Ledger := ms.foldl (carry c L source) l

/-- The token account `u` is gone. -/
noncomputable def Ledger.gone (l : Ledger) (u : Address) : Ledger := { l with acc := set l.acc u .wallet }

/-- The accounts after a call: the moves `ms` are carried out, L has the new data `s`, and after a USDC payout U is gone.
**Every account that is not named here is exactly as before.** -/
noncomputable def after (c : Call) (L source : Address) (a : Act) (ms : List Move) (s : List U8) (l : Ledger) : Ledger :=
  (if a = .payOut .usdc then (settle c L source ms l).gone (c.ata L) else settle c L source ms l).write L s

/-- Nothing about the loan `K` changed: not its data, not its lamports, not its USDC account. (If it has no USDC account, it still has none.) -/
def Untouched (c : Call) (l l' : Ledger) (K : Address) : Prop :=
  l'.acc K = l.acc K ∧ l'.sol K = l.sol K ∧
  (∀ t, l.acc (c.ata K) = .usdc t → l'.acc (c.ata K) = .usdc t ∧ l'.sol (c.ata K) = l.sol (c.ata K)) ∧
  ((∀ t, l.acc (c.ata K) ≠ .usdc t) → ∀ t, l'.acc (c.ata K) ≠ .usdc t)

/-- The USDC that the moves bring to the token account `j`, and the USDC that they take from it. The signer pays from `source`. -/
def arrives (c : Call) (j : Address) (ms : List Move) : Nat :=
  sum (fun m => match m.dst, m.coin with | .wallet n, .usdc => if c.ata (addr n) = j then m.amount else 0 | _, _ => 0) ms
open Classical in
noncomputable def drawn (source j : Address) (ms : List Move) : Nat :=
  sum (fun m => match m.src, m.coin with | .wallet _, .usdc => if j = source then m.amount else 0 | _, _ => 0) ms

/-- **Everybody's real balance changed by exactly the moves `ms`**: the lamports of every address, and the USDC of every token account. (L and U are in `view`.) -/
structure Flows (c : Call) (L source : Address) (l : Ledger) (ms : List Move) (l' : Ledger) : Prop where
  sol : ∀ k, k.length = 32 → k ≠ L → k ≠ c.ata L → l'.sol k + outOf (.wallet (le k)) .sol ms = l.sol k + into (.wallet (le k)) .sol ms
  usdc : ∀ j, j ≠ c.ata L → l'.usdc j + drawn source j ms = l.usdc j + arrives c j ms

/-- **What a successful call did.** `l` and `l'` are the accounts before and after; `who` signed. -/
structure Did (c : Call) (l l' : Ledger) (L source who : Address) (a : Act) : Prop where
  /-- It was exactly one step of the specification on the real balances, and nothing else changed. -/
  step : ∃ v ms s, step (le c.treasury) (view c l L) (le who) a = some (v, ms) ∧ view c l' L = tidy v ∧
    l' = after c L source a ms s l ∧ Flows c L source l ms l'
  /-- No other loan was touched. -/
  others : ∀ K, c.LoanAddress K → K ≠ L → Untouched c l l' K
  sound : Sound c l' L
  possible : Possible c l'

/-! ## The call data -/

/-- What the call data say. `none`: nothing that the design knows. -/
def said (c : Call) (d : List U8) : Option Act :=
  match number d 0 1, d.length with
  | 0, 39 => if number d 9 1 ≤ 1 ∧ number d 10 1 ≤ 1 then
      some (.create (number d 1 8) (c.canonical (c.keys 0) (number d 1 8)).2 (terms d 9)) else none
  | 1, 1 => some .cancel
  | 2, 31 => if number d 1 1 ≤ 1 ∧ number d 2 1 ≤ 1 then some (.accept (terms d 1)) else none
  | 3, 63 => if number d 1 1 ≤ 1 ∧ number d 2 1 ≤ 1 then some (.repay (terms d 1) (number d 31 32)) else none
  | 4, 1 => some .claim
  | 5, 2 => if number d 1 1 ≤ 1 then some (.payOut (coinOf (number d 1 1))) else none
  | 6, 1 => some .refund
  | _, _ => none

/-! ## Lemmas: names, reads and writes of bytes -/

theorem addr_le {k : Address} (h : k.length = 32) : addr (le k) = k := by rw [addr, ← h, toBytes_le]
theorem le_addr {n : Key} (h : n < 256 ^ 32) : le (addr n) = n := le_toBytes 32 n h
theorem addr_number {s : List U8} {i : Nat} (h : i + 32 ≤ s.length) : addr (number s i 32) = bytes s i 32 :=
  addr_le (bytes_len h)

theorem number_out {s b : List U8} {i j n : Nat} (h : j + b.length ≤ s.length) (hi : i + n ≤ s.length)
    (ho : i + n ≤ j ∨ j + b.length ≤ i) : number (splice s j b) i n = number s i n := by rw [number, bytes_out h hi ho, number]
theorem number_in {s b : List U8} {i j n : Nat} (h : j + b.length ≤ s.length) (h1 : j ≤ i) (h2 : i + n ≤ j + b.length) :
    number (splice s j b) i n = number b (i - j) n := by rw [number, bytes_in h h1 h2, number]
theorem number_bytes {s : List U8} {i j n m : Nat} (h : j + m ≤ n) : number (bytes s i n) j m = number s (i + j) m := by
  rw [number, bytes_bytes h, number]
/-- A `put` is read back. -/
theorem number_put {s : List U8} {i x : Nat} (h : i + 8 ≤ s.length) (hx : x < 2 ^ 64) :
    number (splice s i (toBytes 8 x)) i 8 = x := by
  rw [number_in (by simpa using h) (le_refl _) (by simp), Nat.sub_self, number, bytes]
  simp only [List.drop_zero]
  rw [List.take_of_length_le (by simp), le_toBytes 8 x (by simpa using hx)]
/-- A single written byte is read back. -/
theorem number_set {s : List U8} {i : Nat} (b : U8) (h : i < s.length) : number (splice s i [b]) i 1 = b.val := by
  rw [number_in (by simpa using h) (le_refl _) (by simp), Nat.sub_self]; simp [number, bytes, le]

/-- Terms are equal exactly when their 30 bytes are, if side and kind are 0 or 1. -/
theorem terms_eq {s d : List U8} {i j : Nat} (hs : i + 30 ≤ s.length) (hd : j + 30 ≤ d.length)
    (s1 : number s i 1 ≤ 1) (s2 : number s (i + 1) 1 ≤ 1) (d1 : number d j 1 ≤ 1) (d2 : number d (j + 1) 1 ≤ 1) :
    terms s i = terms d j ↔ bytes s i 30 = bytes d j 30 := by
  constructor
  · intro h
    simp only [terms, Terms.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    have e1 : number s i 1 = number d j 1 := by unfold sideOf at h1; split at h1 <;> split at h1 <;> simp at h1 <;> omega
    have e2 : number s (i + 1) 1 = number d (j + 1) 1 := by unfold coinOf at h2; split at h2 <;> split at h2 <;> simp at h2 <;> omega
    have part : ∀ a n, a + n ≤ 30 → number s (i + a) n = number d (j + a) n →
        ∀ t, a ≤ t → t < a + n → (bytes s i 30)[t]! = (bytes d j 30)[t]! := by
      intro a n h7 h8 t h9 h10
      have h8 := le_inj (by rw [bytes_len (by omega), bytes_len (by omega)]) h8
      have := congrArg (fun l => l[t - a]!) h8
      rw [bytes_get (by omega), bytes_get (by omega)] at this
      rw [bytes_get (by omega), bytes_get (by omega)]
      convert this using 2 <;> omega
    apply ext_get
    · rw [bytes_len hs, bytes_len hd]
    · intro t ht; rw [bytes_len hs] at ht
      rcases (by omega : (0 ≤ t ∧ t < 1) ∨ (1 ≤ t ∧ t < 2) ∨ (2 ≤ t ∧ t < 10) ∨ (10 ≤ t ∧ t < 18) ∨ (18 ≤ t ∧ t < 26) ∨
        (26 ≤ t ∧ t < 30)) with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
      · exact part 0 1 (by omega) e1 t a b
      · exact part 1 1 (by omega) e2 t a b
      · exact part 2 8 (by omega) h3 t a b
      · exact part 10 8 (by omega) h4 t a b
      · exact part 18 8 (by omega) h5 t a b
      · exact part 26 4 (by omega) h6 t a b
  · intro h
    have part : ∀ a n, a + n ≤ 30 → number s (i + a) n = number d (j + a) n := by
      intro a n h1; rw [← number_bytes h1, h, number_bytes h1]
    simp only [terms, part 1 1 (by omega), part 2 8 (by omega), part 10 8 (by omega), part 18 8 (by omega), part 26 4 (by omega)]
    have := part 0 1 (by omega); simp only [Nat.add_zero] at this; rw [this]

/-! ## Lemmas: changes of the accounts -/

@[simp] theorem set_self {α : Type} (m : Address → α) (k : Address) (x : α) : set m k x k = x := by simp [set]
theorem set_ne {α : Type} (m : Address → α) {k j : Address} (x : α) (h : j ≠ k) : set m k x j = m j := by simp [set, h]
@[simp] theorem move_zero (m : Address → Nat) (f t : Address) : move m f t 0 = m := by funext k; simp [move]
theorem move_ne (m : Address → Nat) {f t k : Address} (x : Nat) (h1 : k ≠ f) (h2 : k ≠ t) : move m f t x k = m k := by simp [move, h1, h2]
theorem move_to (m : Address → Nat) {f t : Address} (x : Nat) (h : f ≠ t) : move m f t x t = m t + x := by simp [move, h.symm]
theorem move_from (m : Address → Nat) {f t : Address} (x : Nat) (h : f ≠ t) : move m f t x f = m f - x := by simp [move, h]

@[simp] theorem paySol_zero (l : Ledger) (f t : Address) : l.paySol f t 0 = l := by simp [Ledger.paySol]
@[simp] theorem paySol_acc (l : Ledger) (f t : Address) (x : Nat) : (l.paySol f t x).acc = l.acc := rfl
@[simp] theorem payUsdc_sol (l : Ledger) (f t p : Address) (x : Nat) : (l.payUsdc f t p x).sol = l.sol := by
  unfold Ledger.payUsdc; split
  · rfl
  · split <;> rfl
@[simp] theorem write_sol (l : Ledger) (k : Address) (s : List U8) : (l.write k s).sol = l.sol := rfl

/-- A USDC transfer between two different accounts, in full. -/
theorem payUsdc_eq {l : Ledger} {f t p : Address} {x : Nat} {a b : Token} (h : f ≠ t) (h1 : l.acc f = .usdc a) (h2 : l.acc t = .usdc b) :
    l.payUsdc f t p x = { l with acc := set (set l.acc f (.usdc (a.take p x))) t (.usdc { b with amount := b.amount + x }) } := by
  unfold Ledger.payUsdc; rw [ite_eq_right h, h1, h2]

theorem payUsdc_ne {l : Ledger} {f t p k : Address} {x : Nat} (h1 : k ≠ f) (h2 : k ≠ t) : (l.payUsdc f t p x).acc k = l.acc k := by
  unfold Ledger.payUsdc; split
  · rfl
  · split
    · simp only [set_ne _ _ h2, set_ne _ _ h1]
    · rfl

/-- A USDC transfer keeps the owner, the freeze and the closer of every token account; other accounts stay as they are. -/
theorem payUsdc_kind (l : Ledger) (f t p k : Address) (x : Nat) :
    (∀ a, l.acc k = .usdc a → ∃ b, (l.payUsdc f t p x).acc k = .usdc b ∧ b.holder = a.holder ∧ b.frozen = a.frozen ∧ b.closer = a.closer ∧
      (a.delegate = none → b.delegate = none)) ∧
    ((∀ a, l.acc k ≠ .usdc a) → (l.payUsdc f t p x).acc k = l.acc k) := by
  unfold Ledger.payUsdc; split
  · exact ⟨fun a h => ⟨a, h, rfl, rfl, rfl, id⟩, fun _ => rfl⟩
  · split
    · rename_i a b h1 h2
      by_cases e2 : k = t
      · subst e2
        refine ⟨fun a' h => ?_, fun h => absurd h2 (h b)⟩
        rw [h2] at h; cases h
        exact ⟨{ b with amount := b.amount + x }, set_self _ _ _, rfl, rfl, rfl, id⟩
      · simp only [set_ne _ _ e2]
        by_cases e1 : k = f
        · subst e1
          refine ⟨fun a' h => ?_, fun h => absurd h1 (h a)⟩
          rw [h1] at h; cases h
          refine ⟨a.take p x, set_self _ _ _, rfl, rfl, rfl, fun g => ?_⟩
          simp [Token.take, g]
        · simp only [set_ne _ _ e1]
          exact ⟨fun a' h => ⟨a', h, rfl, rfl, rfl, id⟩, fun _ => trivial⟩
    · exact ⟨fun a h => ⟨a, h, rfl, rfl, rfl, id⟩, fun _ => rfl⟩

variable {c : Call} {l : Ledger} {L : Address}

/-- Which accounts of persons work does not change with their amounts. -/
theorem works_congr {l' : Ledger} (h : ∀ k, k ≠ L →
    ((∃ t, l'.acc (c.ata k) = .usdc t ∧ t.holder = k ∧ t.frozen = false) ↔ ∃ t, l.acc (c.ata k) = .usdc t ∧ t.holder = k ∧ t.frozen = false)) :
    (view c l' L).works = (view c l L).works := by
  funext k; simp only [view]
  by_cases e : addr k = L
  · simp [e]
  · exact decide_eq_decide.mpr (and_congr_right fun _ => h _ e)

theorem works_payUsdc (f t p : Address) (x : Nat) : (view c (l.payUsdc f t p x) L).works = (view c l L).works := by
  apply works_congr; intro k _
  obtain ⟨h1, h2⟩ := payUsdc_kind l f t p (c.ata k) x
  constructor
  · rintro ⟨b, h3, h4, h5⟩
    by_cases e : ∃ a, l.acc (c.ata k) = .usdc a
    · obtain ⟨a, e⟩ := e
      obtain ⟨b', g1, g2, g3, -⟩ := h1 a e
      rw [h3] at g1; cases g1
      exact ⟨a, e, g2 ▸ h4, g3 ▸ h5⟩
    · push Not at e; rw [h2 e] at h3; exact absurd h3 (e b)
  · rintro ⟨a, h3, h4, h5⟩
    obtain ⟨b, g1, g2, g3, -⟩ := h1 a h3
    exact ⟨b, g1, g2.trans h4, g3.trans h5⟩

/-- The lamports of L and of U decide what a SOL payment does to the view. If U does not exist its lamports do not count. -/
theorem view_sol {m : Address → Nat} (h : ∀ a, l.acc (c.ata L) = .usdc a → m (c.ata L) = l.sol (c.ata L)) :
    view c { l with sol := m } L = { view c l L with sol := m L } := by
  cases e : l.acc (c.ata L) with
  | usdc a => simp only [view, e, h a e]
  | _ => simp only [view, e]

/-- SOL into L. -/
theorem view_sol_in {f : Address} (x : Nat) (h1 : f ≠ L) (h2 : ∀ a, l.acc (c.ata L) = .usdc a → c.ata L ≠ f ∧ c.ata L ≠ L) :
    view c (l.paySol f L x) L = { view c l L with sol := l.sol L + x } := by
  rw [Ledger.paySol, view_sol fun a e => move_ne _ _ (h2 a e).1 (h2 a e).2, move_to _ _ h1]

/-- SOL out of L. -/
theorem view_sol_out {t : Address} (x : Nat) (h1 : t ≠ L) (h2 : ∀ a, l.acc (c.ata L) = .usdc a → c.ata L ≠ t ∧ c.ata L ≠ L) :
    view c (l.paySol L t x) L = { view c l L with sol := l.sol L - x } := by
  rw [Ledger.paySol, view_sol fun a e => move_ne _ _ (h2 a e).2 (h2 a e).1, move_from _ _ h1.symm]

/-- USDC into U. -/
theorem view_usdc_in {f p : Address} {a b : Token} (x : Nat) (h : f ≠ c.ata L) (hf : l.acc f = .usdc a) (hu : l.acc (c.ata L) = .usdc b)
    (hl : ∀ t, l.acc L ≠ .usdc t) :
    view c (l.payUsdc f (c.ata L) p x) L = { view c l L with u := some ⟨b.amount + x, l.sol (c.ata L)⟩ } := by
  have hw := works_payUsdc (c := c) (l := l) (L := L) f (c.ata L) p x
  have e : (l.payUsdc f (c.ata L) p x).acc L = l.acc L := (payUsdc_kind l f (c.ata L) p L x).2 hl
  have e2 : (l.payUsdc f (c.ata L) p x).acc (c.ata L) = .usdc { b with amount := b.amount + x } := by
    rw [payUsdc_eq h hf hu]; simp
  simp only [view, World.mk.injEq] at hw ⊢
  rw [e, e2, hu]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | exact hw | trivial | simp

/-- USDC out of U. -/
theorem view_usdc_out {t p : Address} {a b : Token} (x : Nat) (h : t ≠ c.ata L) (hu : l.acc (c.ata L) = .usdc a) (ht : l.acc t = .usdc b)
    (hl : ∀ t, l.acc L ≠ .usdc t) :
    view c (l.payUsdc (c.ata L) t p x) L = { view c l L with u := some ⟨a.amount - x, l.sol (c.ata L)⟩ } := by
  have hw := works_payUsdc (c := c) (l := l) (L := L) (c.ata L) t p x
  have e : (l.payUsdc (c.ata L) t p x).acc L = l.acc L := (payUsdc_kind l (c.ata L) t p L x).2 hl
  have e2 : (l.payUsdc (c.ata L) t p x).acc (c.ata L) = .usdc (a.take p x) := by
    rw [payUsdc_eq h.symm hu ht]; simp [set_ne _ _ h.symm]
  simp only [view, World.mk.injEq] at hw ⊢
  rw [e, e2, hu]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | exact hw | trivial | simp [Token.take]

/-- New data in L. L was a wallet or a loan before. -/
theorem view_write (s : List U8) (hl : ∀ t, l.acc L ≠ .usdc t) : view c (l.write L s) L = { view c l L with loan := some (read s) } := by
  have hw : (view c (l.write L s) L).works = (view c l L).works := by
    apply works_congr; intro k _
    by_cases e : c.ata k = L
    · rw [e]; simp [Ledger.write, hl]
    · simp only [Ledger.write, set_ne _ _ e]
  simp only [view, World.mk.injEq] at hw ⊢
  by_cases h : c.ata L = L
  · simp only [Ledger.write, h, set_self] at hw ⊢
    cases e : l.acc L with
    | usdc t => exact absurd e (hl t)
    | _ => refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | exact hw | trivial
  simp only [Ledger.write, set_self, set_ne _ _ h] at hw ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | exact hw | trivial

/-- U is gone. It belonged to L. -/
theorem view_gone {t : Token} (h : c.ata L ≠ L) (hu : l.acc (c.ata L) = .usdc t) (ho : t.holder = L) :
    view c (l.gone (c.ata L)) L = { view c l L with u := none, frozen := false } := by
  have hw : (view c (l.gone (c.ata L)) L).works = (view c l L).works := by
    apply works_congr; intro k hk
    by_cases e : c.ata k = c.ata L
    · rw [e, hu]; simp only [Ledger.gone, set_self]
      constructor
      · rintro ⟨b, g, -⟩; simp at g
      · rintro ⟨b, g, g2, -⟩; cases g; exact absurd (g2.symm.trans ho) hk
    · simp only [Ledger.gone, set_ne _ _ e]
  simp only [view, World.mk.injEq] at hw ⊢
  simp only [Ledger.gone, set_self, set_ne _ _ h.symm] at hw ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | exact hw | trivial

/-- In a view a U that does not exist is never frozen; so `tidy` changes nothing. -/
theorem tidy_view (x : Option Loan) : tidy { view c l L with loan := x } = { view c l L with loan := x } := by
  unfold tidy; split
  · rename_i h; revert h; simp only [view]; cases l.acc (c.ata L) <;> simp
  · rfl

/-! ## Lemmas: other loans -/

theorem Untouched.rfl' (c : Call) (l : Ledger) (K : Address) : Untouched c l l K := ⟨rfl, rfl, fun _ h => ⟨h, rfl⟩, id⟩
theorem Untouched.trans {l1 l2 l3 : Ledger} {K : Address} (h : Untouched c l1 l2 K) (g : Untouched c l2 l3 K) : Untouched c l1 l3 K := by
  refine ⟨g.1.trans h.1, g.2.1.trans h.2.1, fun t e => ?_, fun e => g.2.2.2 (h.2.2.2 e)⟩
  obtain ⟨h1, h2⟩ := h.2.2.1 t e; obtain ⟨g1, g2⟩ := g.2.2.1 t h1; exact ⟨g1, g2.trans h2⟩

theorem other_sol {f t K : Address} (x : Nat) (h1 : K ≠ f) (h2 : K ≠ t) (h : ∀ a, l.acc (c.ata K) = .usdc a → c.ata K ≠ f ∧ c.ata K ≠ t) :
    Untouched c l (l.paySol f t x) K := ⟨rfl, move_ne _ _ h1 h2, fun a e => ⟨e, move_ne _ _ (h a e).1 (h a e).2⟩, id⟩
theorem other_usdc {f t p K : Address} (x : Nat) (h1 : K ≠ f) (h2 : K ≠ t) (h : ∀ a, l.acc (c.ata K) = .usdc a → c.ata K ≠ f ∧ c.ata K ≠ t) :
    Untouched c l (l.payUsdc f t p x) K :=
  ⟨payUsdc_ne h1 h2, by simp, fun a e => ⟨by rw [payUsdc_ne (h a e).1 (h a e).2]; exact e, by simp⟩,
    fun e => by rw [(payUsdc_kind l f t p (c.ata K) x).2 e]; exact e⟩
/-- An account is overwritten by one that is no token account: L gets new data, or U is gone. -/
theorem other_set {k K : Address} {y : Account} (hy : ∀ t, y ≠ .usdc t) (h1 : K ≠ k) (h : ∀ a, l.acc (c.ata K) = .usdc a → c.ata K ≠ k) :
    Untouched c l { l with acc := set l.acc k y } K := by
  refine ⟨set_ne _ _ h1, rfl, fun a e => ⟨by rw [← e]; exact set_ne _ _ (h a e), rfl⟩, fun e t => ?_⟩
  by_cases g : c.ata K = k
  · simp only [g, set_self]; exact hy t
  · simp only [set_ne _ _ g]; exact e t

theorem close_eq (l : Ledger) (u k : Address) : l.close u k = (l.paySol u k (l.sol u)).gone u := rfl

/-! ## Lemmas: the accounts stay possible -/

theorem sum_move {m : Address → Nat} {f t : Address} {x : Nat} (h : ∀ s : Finset Address, ∑ k ∈ s, m k < 2 ^ 64) (hx : x ≤ m f)
    (s : Finset Address) : ∑ k ∈ s, move m f t x k < 2 ^ 64 := by
  classical
  by_cases e : f = t
  · subst e; have : move m f f x = m := by funext k; simp only [move]; split_ifs with g <;> [(subst g; omega); simp]
    rw [this]; exact h s
  refine lt_of_le_of_lt (Finset.sum_le_sum_of_subset (Finset.subset_union_left (s₂ := {f, t}))) ?_
  refine lt_of_le_of_lt (le_of_eq ?_) (h (s ∪ {f, t}))
  set r := s ∪ {f, t}
  have hf : f ∈ r := by simp [r]
  have ht : t ∈ r.erase f := by simp [r, Ne.symm e]
  rw [← Finset.add_sum_erase r _ hf, ← Finset.add_sum_erase _ _ ht, ← Finset.add_sum_erase r m hf, ← Finset.add_sum_erase _ m ht,
    move_from _ _ e, move_to _ _ e]
  have : ∑ k ∈ (r.erase f).erase t, move m f t x k = ∑ k ∈ (r.erase f).erase t, m k := by
    apply Finset.sum_congr rfl; intro k hk; simp only [Finset.mem_erase] at hk; exact move_ne _ _ hk.2.1 hk.1
  rw [this]; omega

theorem Possible.paySol {f t : Address} {x : Nat} (P : Possible c l) (h : x ≤ l.sol f) : Possible c (l.paySol f t x) :=
  ⟨⟨sum_move P.fits.1 h, P.fits.2⟩, P.kind, P.own⟩

theorem usdc_move {f t p : Address} {x : Nat} {a b : Token} (h : f ≠ t) (h1 : l.acc f = .usdc a) (h2 : l.acc t = .usdc b) :
    (l.payUsdc f t p x).usdc = move l.usdc f t x := by
  funext k; rw [payUsdc_eq h h1 h2]
  by_cases e2 : k = t
  · subst e2; rw [move_to _ _ h]; simp [Ledger.usdc, h2]
  · by_cases e1 : k = f
    · subst e1; rw [move_from _ _ h]; simp [Ledger.usdc, set_ne _ _ e2, h1, Token.take]
    · rw [move_ne _ _ e1 e2]; simp only [Ledger.usdc, set_ne _ _ e1, set_ne _ _ e2]

theorem Possible.payUsdc {f t p : Address} {x : Nat} {a b : Token} (P : Possible c l) (h1 : l.acc f = .usdc a) (h2 : l.acc t = .usdc b)
    (hx : x ≤ a.amount) : Possible c (l.payUsdc f t p x) := by
  refine ⟨⟨by simpa using P.fits.1, ?_⟩, fun k hk => ?_, ?_⟩
  · by_cases e : f = t
    · have : l.payUsdc f t p x = l := by simp [Ledger.payUsdc, e]
      rw [this]; exact P.fits.2
    · rw [usdc_move e h1 h2]; exact sum_move P.fits.2 (by simpa [Ledger.usdc, h1] using hx)
  · have := P.kind k hk
    rw [(payUsdc_kind l f t p k x).2 (by intro a e; rw [e] at this; simp at this)]; exact this
  · intro k b' hk hb
    obtain ⟨g1, g2⟩ := payUsdc_kind l f t p (c.ata k) x
    by_cases e : ∃ a', l.acc (c.ata k) = .usdc a'
    · obtain ⟨a', e⟩ := e
      obtain ⟨b2, i1, i2, -, i3, i4⟩ := g1 a' e
      rw [hb] at i1; cases i1
      obtain ⟨o1, o2, o3⟩ := P.own k a' hk e
      exact ⟨i2.trans o1, i4 o2, i3.trans o3⟩
    · push Not at e; rw [g2 e] at hb; exact absurd hb (e b')

/-- An account that is not a token account is overwritten by one that is none. -/
theorem Possible.other {k : Address} {x : Account} (P : Possible c l) (hx : x = .wallet ∨ ∃ s, x = .loan s) : Possible c { l with acc := set l.acc k x } := by
  refine ⟨⟨P.fits.1, fun s => lt_of_le_of_lt (Finset.sum_le_sum fun j _ => ?_) (P.fits.2 s)⟩, fun j hj => ?_, fun j t hj h => ?_⟩
  · simp only [Ledger.usdc]
    by_cases e : j = k
    · subst e; simp only [set_self]; rcases hx with rfl | ⟨s, rfl⟩ <;> simp
    · simp only [set_ne _ _ e]; exact le_refl _
  · by_cases e : j = k
    · subst e; simp only [set_self]; exact hx
    · simp only [set_ne _ _ e]; exact P.kind j hj
  · by_cases e : c.ata j = k
    · simp only [e, set_self] at h; rcases hx with rfl | ⟨s, rfl⟩ <;> cases h
    · simp only [set_ne _ _ e] at h; exact P.own j t hj h

theorem Possible.write {k : Address} (P : Possible c l) (s : List U8) : Possible c (l.write k s) := P.other (.inr ⟨s, rfl⟩)
theorem Possible.gone {u : Address} (P : Possible c l) : Possible c (l.gone u) := P.other (.inl rfl)

end Code
