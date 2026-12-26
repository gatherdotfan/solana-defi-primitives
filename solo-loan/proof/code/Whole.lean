import Theorems
import PayOut
import Cancel
import Claim
import Repay
import Refund
import Accept
import Create
/-!
# All eight paths in one: every successful call is one step, and every allowed step can be called

* `run_is_step`: a call that succeeds, whatever its data, accounts and signers, was exactly one step of the specification for the loan it names, and
  touched no other loan.
* `step_runs`: a step that the specification allows succeeds, if the caller did his part (`Proper`).
* `not_a_loan`: an account of this program that no `create` made never passes.
-/
open Aeneas Aeneas.Std Result loan_core SoloLoan

namespace Code

variable {H : Type} {J : actions.Host H} {c : Call} {w : H → Ledger} {early : H → Prop}
  {h h' : H} {d : Slice U8} {s : List U8} {l l' : Ledger} {L source who : Address} {a : Act}

/-- Every account of this program is a proper loan, or useless: another length, or phase 0. (Anybody can give this program an account full of zeros.) -/
def Clean (c : Call) (l : Ledger) : Prop := ∀ k s, l.acc k = .loan s → Stored c k s ∨ s.length ≠ 129 ∨ number s 0 1 = 0

/-- Which account a call names as the loan. -/
def loanOf (c : Call) : Act → Address
  | .payOut _ | .refund => c.keys 0
  | _ => c.keys 1

/-- Both payouts and the refund need no signature. -/
def _root_.SoloLoan.Act.free : Act → Prop
  | .payOut _ | .refund => True
  | _ => False

/-! ## A call touches no data of other accounts of this program -/

theorem carry_data {m : Move} {k : Address} {x : List U8} : (carry c L source l m).acc k = .loan x ↔ l.acc k = .loan x := by
  have u : ∀ f t p y, (l.payUsdc f t p y).acc k = .loan x ↔ l.acc k = .loan x := by
    intro f t p y
    obtain ⟨g1, g2⟩ := payUsdc_kind l f t p k y
    by_cases e : ∃ b, l.acc k = .usdc b
    · obtain ⟨b, e⟩ := e; obtain ⟨b', e', -⟩ := g1 b e; simp [e, e']
    · push Not at e; rw [g2 e]
  unfold carry; split
  · rfl
  · split <;> first | rfl | exact u _ _ _ _

theorem settle_data {k : Address} {x : List U8} : ∀ (ms : List Move) (l : Ledger), (settle c L source ms l).acc k = .loan x ↔ l.acc k = .loan x := by
  intro ms; induction ms with
  | nil => intro l; rfl
  | cons m ms ih => intro l; rw [settle, List.foldl]; exact (ih _).trans carry_data

/-- **Another account of this program keeps its data**, whatever was called; and no other account becomes one of this program. -/
theorem Did.data (D : Did c l l' L source who a) {k : Address} (e : k ≠ L) {x : List U8} (h : l'.acc k = .loan x) : l.acc k = .loan x := by
  obtain ⟨v, ms, s, -, -, rfl, -⟩ := D.step
  simp only [after, Ledger.write, set_ne _ _ e] at h
  split at h
  · simp only [Ledger.gone] at h
    by_cases g : k = c.ata L
    · rw [g, set_self] at h; cases h
    · rw [set_ne _ _ g] at h; exact (settle_data ms l).mp h
  · exact (settle_data ms l).mp h

theorem Did.clean (D : Did c l l' L source who a) (Q : Clean c l) : Clean c l' := by
  intro k x h
  by_cases e : k = L
  · obtain ⟨y, h1, S⟩ := D.sound
    subst e; rw [h1] at h; cases h; exact .inl S
  · exact Q k x (D.data e h)

/-! ## From the code to the specification -/

theorem Clean.sound (Q : Clean c l) {k : Address} (h : ∃ s, l.acc k = .loan s ∧ s.length = 129 ∧ number s 0 1 ≠ 0) : Sound c l k := by
  obtain ⟨s, h1, h2, h3⟩ := h
  rcases Q k s h1 with S | g | g
  · exact ⟨s, h1, S⟩
  · exact absurd h2 g
  · exact absurd g h3

theorem ended_ne {s : List U8} (h : Ended s) : number s 0 1 ≠ 0 := by rcases h with h | h | h <;> omega

/-- The seven first bytes that `decode` knows. -/
theorem action_cases (D : Decodes d.val) : number d.val 0 1 = 0 ∨ number d.val 0 1 = 1 ∨ number d.val 0 1 = 2 ∨ number d.val 0 1 = 3 ∨
    number d.val 0 1 = 4 ∨ number d.val 0 1 = 5 ∨ number d.val 0 1 = 6 := by
  by_contra g
  have h1 := D.1; have h2 := D.2.1
  have : lengthOf (number d.val 0 1) = 0 := by unfold lengthOf; split <;> omega
  omega

/-- **Every successful call, whatever its data, its accounts and its signers**, was exactly one step of the specification for the loan it names, on the
real balances. No other loan was touched and nothing else changed (`Did`). Everything but a payout or a refund was signed by the first account. -/
theorem run_is_step (N : Solana J c w) (P : Possible c (w h)) (Q : Clean c (w h)) (e : actions.run J h d = ok (.Ok (), h')) :
    ∃ a, said c d.val = some a ∧ Did c (w h) (w h') (loanOf c a) (c.keys 3) (c.keys 0) a ∧ (¬ a.free → c.signed (c.keys 0)) ∧ Clean c (w h') := by
  have D := run_decodes e
  have T := said_of (c := c) D
  suffices g : ∃ a, said c d.val = some a ∧ Did c (w h) (w h') (loanOf c a) (c.keys 3) (c.keys 0) a ∧ (¬ a.free → c.signed (c.keys 0)) by
    obtain ⟨a, g1, g2, g3⟩ := g; exact ⟨a, g1, g2, g3, g2.clean Q⟩
  rcases action_cases D with g | g | g | g | g | g | g
  · have q := create N P (T.1 g) e
    exact ⟨_, T.1 g, q.2.2.2.2.2, fun _ => q.2.1⟩
  · have hd := T.2.1 g
    obtain ⟨s, h1, h2, h3⟩ := cancel_phase N hd e
    have q := cancel N P (Q.sound ⟨s, h1, h2, by omega⟩) hd e
    exact ⟨_, hd, q.2.2 _, fun _ => q.2.1⟩
  · obtain ⟨s, h1, h2, h3⟩ := accept_phase N g e
    obtain ⟨-, q, -, t, hd, D⟩ := accept N P (Q.sound ⟨s, h1, h2, by omega⟩) g e
    exact ⟨_, hd, D, fun _ => q⟩
  · obtain ⟨s, h1, h2, h3⟩ := repay_phase N g e
    obtain ⟨-, q, -, t, b, hd, D⟩ := repay N P (Q.sound ⟨s, h1, h2, by omega⟩) g e
    exact ⟨_, hd, D, fun _ => q⟩
  · have hd := T.2.2.2.2.1 g
    obtain ⟨s, h1, h2, h3⟩ := claim_phase N hd e
    have q := claim N P (Q.sound ⟨s, h1, h2, by omega⟩) hd e
    exact ⟨_, hd, q.2.2 _, fun _ => q.2.1⟩
  · have hd := T.2.2.2.2.2.1 g
    obtain ⟨s, h1, h2, h3⟩ := pay_out_ended N hd e
    have S := Q.sound ⟨s, h1, h2, ended_ne h3⟩
    refine ⟨_, hd, ?_, fun x => (x trivial).elim⟩
    cases coin : coinOf (number d.val 1 1) with
    | sol => rw [coin] at hd; exact (pay_out_sol N P S hd e).2 _ _
    | usdc => rw [coin] at hd; exact (pay_out_usdc N P S hd e).2 _ _
  · have hd := T.2.2.2.2.2.2 g
    obtain ⟨s, h1, h2, h3⟩ := refund_ended N hd e
    exact ⟨_, hd, (refund N P (Q.sound ⟨s, h1, h2, ended_ne h3⟩) hd e).2 _ _, fun x => (x trivial).elim⟩

/-- **Accounts that `create` did not make never pass.** Every action except create refuses an account that this program does not own, that has another
length than 129 bytes, or whose first byte is 0. Accounts given to this program from outside are full of zeros. -/
theorem not_a_loan (N : Solana J c w) (hd : said c d.val = some a) (ha : ∀ id b t, a ≠ .create id b t)
    (no : ∀ s, (w h).acc (loanOf c a) = .loan s → s.length ≠ 129 ∨ number s 0 1 = 0) : actions.run J h d ≠ ok (.Ok (), h') := by
  intro e
  have key : (∃ s, (w h).acc (loanOf c a) = .loan s ∧ s.length = 129 ∧ number s 0 1 ≠ 0) → False := by
    rintro ⟨s, h1, h2, h3⟩; exact (no s h1).elim (fun g => g h2) h3
  obtain ⟨-, b⟩ := said_inv hd
  apply key
  cases a with
  | create id b' t => exact absurd rfl (ha id b' t)
  | cancel => obtain ⟨s, h1, h2, h3⟩ := cancel_phase N hd e; exact ⟨s, h1, h2, by omega⟩
  | accept t => obtain ⟨s, h1, h2, h3⟩ := accept_phase N b.1 e; exact ⟨s, h1, h2, by omega⟩
  | repay t b' => obtain ⟨s, h1, h2, h3⟩ := repay_phase N b.1 e; exact ⟨s, h1, h2, by omega⟩
  | claim => obtain ⟨s, h1, h2, h3⟩ := claim_phase N hd e; exact ⟨s, h1, h2, by omega⟩
  | payOut coin => obtain ⟨s, h1, h2, h3⟩ := pay_out_ended N hd e; exact ⟨s, h1, h2, ended_ne h3⟩
  | refund => obtain ⟨s, h1, h2, h3⟩ := refund_ended N hd e; exact ⟨s, h1, h2, ended_ne h3⟩

/-! ## From the specification to the code -/

/-- **The part of the caller**, besides a properly made call (`Live`): the right number of accounts at the right places, the signature, the money. `s` are
the bytes of the loan. Accounts that a case does not use may be anything. -/
def Proper (c : Call) (l : Ledger) (s : List U8) : Act → Prop
  | .create id _ t => c.count = 6 ∧ c.signed (c.keys 0) ∧ c.keys 1 = (c.canonical (c.keys 0) id).1 ∧ c.keys 2 = c.ata (c.keys 1) ∧ l.acc (c.keys 0) = .wallet ∧
      c.rent - l.sol (c.keys 1) + (if t.coinOf t.side = .sol then t.stake t.side else 0) ≤ l.sol (c.keys 0) ∧
      (t.coinOf t.side = .usdc → CanPay c l .usdc (c.keys 0) (c.keys 3) (t.stake t.side))
  | .cancel | .claim => c.count = 2 ∧ c.signed (c.keys 0)
  | .accept t => c.count = 8 ∧ c.signed (c.keys 0) ∧ c.keys 2 = c.ata (c.keys 1) ∧
      CanPay c l (t.coinOf t.side.other) (c.keys 0) (c.keys 3) (t.stake t.side.other) ∧
      (t.P = 0 ∨ c.keys 4 = c.place t.lent (borrowerOf c s t) ∧ c.keys 5 = c.place t.lent c.treasury)
  | .repay t _ => c.count = 6 ∧ c.signed (c.keys 0) ∧ c.keys 2 = c.ata (c.keys 1) ∧ CanPay c l t.lent (c.keys 0) (c.keys 3) t.R
  | .payOut .sol => c.count = 2 ∧ ((read s).solOwed = 0 ∨ c.keys 1 = addr ((read s).receiver .sol))
  | .payOut .usdc => c.count = 4 ∧ c.keys 2 = c.ata (c.keys 0) ∧ (l.usdc (c.ata (c.keys 0)) = 0 ∨ c.keys 1 = c.ata (addr ((read s).receiver .usdc)))
  | .refund => c.count = 2 ∧ (l.sol (c.keys 0) ≤ c.rent ∨ c.keys 1 = addr (read s).maker)

/-- **Every step that the specification allows can be made**: if the caller does his part, the call succeeds. For an existing loan `s` are its bytes; for a
create the address is still unused. -/
theorem step_runs (N : Solana J c w) (V : Live J c w early) (P : Possible c (w h)) (E : early h) (hd : said c d.val = some a)
    (hs : (w h).acc (loanOf c a) = .loan s ∧ Stored c (loanOf c a) s ∨ (w h).acc (loanOf c a) = .wallet)
    (spec : (step (le c.treasury) (view c (w h) (loanOf c a)) (le (c.keys 0)) a).isSome) (p : Proper c (w h) s a) :
    ∃ h', actions.run J h d = ok (.Ok (), h') := by
  cases a with
  | create id b t =>
    obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := p
    rcases hs with ⟨hs, -⟩ | hs
    · simp only [loanOf] at hs spec; simp [step, rule, view, hs, Loan.act] at spec
    · exact create_works N V P E hd p3 hs spec p1 p2 p4 p5 p6 p7
  | cancel =>
    rcases hs with ⟨hs, S⟩ | hs
    · exact cancel_works N V P hs S hd spec p.1 p.2
    · simp only [loanOf] at hs spec; simp [step, rule, view, hs] at spec
  | claim =>
    rcases hs with ⟨hs, S⟩ | hs
    · exact claim_works N V P hs S hd spec p.1 p.2
    · simp only [loanOf] at hs spec; simp [step, rule, view, hs] at spec
  | accept t =>
    rcases hs with ⟨hs, S⟩ | hs
    · obtain ⟨p1, p2, p3, p4, p5⟩ := p
      exact accept_works N V P E hs S hd spec p1 p2 p3 p4 (p5.imp id And.left) (p5.imp id And.right)
    · simp only [loanOf] at hs spec; simp [step, rule, view, hs] at spec
  | repay t b =>
    rcases hs with ⟨hs, S⟩ | hs
    · exact repay_works N V P E hs S hd spec p.1 p.2.1 p.2.2.1 p.2.2.2
    · simp only [loanOf] at hs spec; simp [step, rule, view, hs] at spec
  | payOut coin =>
    rcases hs with ⟨hs, S⟩ | hs
    · cases coin with
      | sol => exact pay_out_sol_works N V P hs S hd spec p.1 p.2
      | usdc => exact pay_out_usdc_works N V P E hs S hd spec p.1 p.2.1 p.2.2
    · simp only [loanOf] at hs spec; simp [step, rule, view, hs] at spec
  | refund =>
    rcases hs with ⟨hs, S⟩ | hs
    · exact refund_works N V P hs S hd spec p.1 p.2
    · simp only [loanOf] at hs spec; simp [step, rule, view, hs] at spec

end Code
