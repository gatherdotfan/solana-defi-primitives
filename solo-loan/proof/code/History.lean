import Whole
/-!
# The history of the network, and the life of each loan in it

`History c l es`: from the day of the deployment on, the accounts became `l` by any number of successful calls of this program (the translated Rust, with any
data, accounts and signers, on any loans) and by anything that other people and programs did in between (`Others`). `es` is the list of all of it.

`history_life` is the bridge to the specification: in every history every address that was ever used for a loan has a `Life` of `../spec/Model.lean`, on the
real balances. So all theorems of `../spec/Theorems.lean` hold for it. `Tells` says that this life is the real one: who gained and lost what, who signed what.

A call that ends with an error or a panic is not in the list: the network undoes everything it did. The same is true for a transaction that fails later.
-/
open Aeneas Aeneas.Std Result loan_core SoloLoan

namespace Code

/-! ## What others can do -/

/-- Two moments on the same network: only the listed accounts, the signers, the time and the rent can differ. -/
structure Same (c c' : Call) : Prop where
  ata : c'.ata = c.ata
  derive : c'.derive = c.derive
  canonical : c'.canonical = c.canonical
  treasury : c'.treasury = c.treasury
  known : c'.known = c.known

/-- **Everything that other people and programs can do between two calls**, for all loans at once: send SOL and USDC, create U, freeze and unfreeze it, open and
close and give away their own accounts; the time and the rent go on. What they cannot do is a rule of Solana:
only this program changes the data of its accounts or takes lamports from them; a new account of this program is full of zeros; and only the loan
address itself, for which nobody else signs, could change its own account or let anything out of U. -/
structure Others (c c' : Call) (l l' : Ledger) : Prop where
  same : Same c c'
  time : c.now ≤ c'.now
  rent : 0 < c'.rent
  /-- An account without lamports is deleted at the end of its transaction, so this is asked only for the others. A loan always has some (`Life.lean`). -/
  data : ∀ k s, l.acc k = .loan s → l.sol k ≠ 0 → l'.acc k = .loan s
  fresh : ∀ k s, l'.acc k = .loan s → l.acc k = .loan s ∨ ∃ n, s = List.replicate n 0#u8
  unused : ∀ L, c.LoanAddress L → l.acc L = .wallet → l'.acc L = .wallet
  sol : ∀ L, c.LoanAddress L → l.sol L ≤ l'.sol L
  usdc : ∀ L t, c.LoanAddress L → l.acc (c.ata L) = .usdc t → l.sol (c.ata L) ≤ l'.sol (c.ata L) ∧ ∃ t', l'.acc (c.ata L) = .usdc t' ∧ t.amount ≤ t'.amount
  possible : Possible c' l'

/-! ## The history -/

/-- One line of the history: a call of this program and what it asked for, or (`none`) something that others did; and all accounts before and after. -/
structure Entry where
  call : Call
  act : Option Act
  before : Ledger
  after : Ledger

/-- **Everything that can ever happen.** -/
inductive History : Call → Ledger → List Entry → Prop
  /-- The program was just deployed: every account that belongs to it is full of zeros, and no loan address is in use. -/
  | start {c : Call} {l : Ledger} : Possible c l → 0 < c.rent → (∀ k, c.known k → k.length = 32) → (∀ k s, l.acc k = .loan s → ∃ n, s = List.replicate n 0#u8) →
      (∀ L, c.LoanAddress L → l.acc L = .wallet) → History c l []
  /-- The program ran and answered Ok. Nothing is assumed about the data, the accounts or the signers. -/
  | call {c : Call} {l : Ledger} {es : List Entry} {H : Type} {J : actions.Host H} {w : H → Ledger} {h h' : H} {d : Slice U8} :
      History c l es → Solana J c w → w h = l → actions.run J h d = ok (.Ok (), h') → History c (w h') (es ++ [⟨c, said c d.val, l, w h'⟩])
  /-- Somebody else did something; after that a new call with any accounts and signers can come. -/
  | others {c c' : Call} {l l' : Ledger} {es : List Entry} : History c l es → Others c c' l l' → History c' l' (es ++ [⟨c, none, l, l'⟩])

/-! ## What is counted -/

/-- The entry is a call about the loan `L`. -/
def Entry.about (L : Address) (e : Entry) : Prop := ∃ a, e.act = some a ∧ loanOf e.call a = L

open Classical in
/-- **How many lamports the address `k` gained** in all calls about `L` together (negative: lost), read from the real accounts before and after each call. -/
noncomputable def solGain (L k : Address) (es : List Entry) : Int :=
  (es.map fun e => if e.about L then (e.after.sol k : Int) - e.before.sol k else 0).sum

open Classical in
/-- **How many USDC the token account `j` gained** in all calls about `L` together. -/
noncomputable def usdcGain (L j : Address) (es : List Entry) : Int :=
  (es.map fun e => if e.about L then (e.after.usdc j : Int) - e.before.usdc j else 0).sum

/-- What the loan holds of a coin: the lamports of L, the USDC in U. -/
def inside (c : Call) (L : Address) (l : Ledger) : Coin → Nat
  | .sol => l.sol L
  | .usdc => l.usdc (c.ata L)

open Classical in
/-- **What came into the loan without a payment to the program**: what lay there when the offer was made, what others sent later, and, for SOL, the deposit
of U when it is closed. -/
noncomputable def strays (L : Address) (coin : Coin) (es : List Entry) : Nat :=
  es.foldl (fun n e => match e.act with
    | none => n + (inside e.call L e.after coin - inside e.call L e.before coin)
    | some a => if loanOf e.call a = L then (match a with
        | .create .. => inside e.call L e.before coin
        | .payOut .usdc => (match coin with | .sol => n + e.before.sol (e.call.ata L) | .usdc => n)
        | _ => n) else n) 0

/-- The coin that the signer pays with, if the action takes a payment besides the rent. -/
def paidCoin : Act → Option Coin
  | .create _ _ t => some (t.coinOf t.side)
  | .accept t => some (t.coinOf t.side.other)
  | .repay t _ => some t.lent
  | _ => none

/-- In all calls about `L`, whoever paid USDC paid from his own USDC account, not as the delegate of somebody else or from a second account. -/
def OwnMoney (L : Address) (es : List Entry) : Prop :=
  ∀ e ∈ es, e.about L → (∃ a, e.act = some a ∧ paidCoin a = some .usdc) → e.call.keys 3 = e.call.ata (e.call.keys 0)

/-- **Among the parties, the treasury and the loans nobody else has the same USDC account as `k`.** Two such addresses would be a collision of SHA-256. -/
def OwnAccount (c : Call) (k : Address) : Prop := ∀ k', c.Holder k' → c.ata k' = c.ata k → k' = k

/-- The call that an event of the specification is. -/
def callIn : Event × List Move → Option (Key × Act)
  | (.call who a, _) => some (who, a)
  | _ => none
open Classical in
/-- The call about `L` that a line of the history is: who was the first account, and what was asked for. -/
noncomputable def callAbout (L : Address) (e : Entry) : Option (Key × Act) := if e.about L then e.act.map (le (e.call.keys 0), ·) else none

/-- **The life `tr` of the specification is the real one**, as the history `es` tells it. -/
structure Tells (c : Call) (L : Address) (es : List Entry) (w0 : World) (o : Offer) (tr : Trace) : Prop where
  /-- It began with a real call of create, on the accounts as they were then. -/
  born : ∃ e ∈ es, e.about L ∧ e.act = some (.create o.id o.bump o.terms) ∧ o.maker = le (e.call.keys 0) ∧ w0 = view e.call e.before L
  /-- The calls in it are exactly the calls about `L`, in the same order. -/
  calls : tr.filterMap callIn = es.filterMap (callAbout L)
  /-- The SOL of every person is the real SOL. -/
  sol : ∀ k, Person c k → solGain L k es = net (le k) .sol tr.all
  /-- The USDC of every person is the real USDC in his account. -/
  usdc : OwnMoney L es → ∀ k, Person c k → OwnAccount c k → usdcGain L (c.ata k) es = net (le k) .usdc tr.all
  /-- What came in from outside is what really did. -/
  strays : ∀ coin, strays L coin es = w0.has .loan coin + stray coin tr.all

/-! ## Any two moments of the specification -/

section
variable {tre : Key}

theorem gift_sol (w : World) (x : Nat) : next tre w (.gift .sol x) = some ({ w with sol := w.sol + x }, [⟨.outside, .loan, .sol, x⟩]) := by
  by_cases h : x = 0 <;> simp [next, World.receive, World.move, World.debit, World.credit, h]
theorem gift_usdc (w : World) (x : Nat) {b : Usdc} (hu : w.u = some b) (hf : w.frozen = false) :
    next tre w (.gift .usdc x) = some ({ w with u := some ⟨b.amount + x, b.deposit⟩ }, [⟨.outside, .loan, .usdc, x⟩]) := by
  obtain ⟨loan, sol, u, rent, now, works, frozen⟩ := w; simp only at hu hf; subst hu hf
  by_cases h : x = 0 <;> simp [next, World.receive, World.move, World.debit, World.credit, h]
theorem gift_u (w : World) (x : Nat) {b : Usdc} (hu : w.u = some b) :
    next tre w (.giftU x) = some ({ w with u := some ⟨b.amount, b.deposit + x⟩ }, [⟨.outside, .deposit, .sol, x⟩]) := by
  obtain ⟨loan, sol, u, rent, now, works, frozen⟩ := w; simp only at hu; subst hu
  by_cases h : x = 0 <;> simp [next, World.receive, World.move, World.debit, World.credit, h]

theorem run_append {es es' : List Event} {w v z : World} {tr tr' : Trace} (h : run tre w es = some (v, tr)) (g : run tre v es' = some (z, tr')) :
    run tre w (es ++ es') = some (z, tr ++ tr') := by
  induction es generalizing w tr with
  | nil => simp only [run, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simpa using g
  | cons e es ih =>
    simp only [List.cons_append, run] at h ⊢
    split at h
    · cases h
    · rename_i y ms hy; split at h
      · cases h
      · rename_i z' t' hz
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        rw [ih hz]; rfl

/-- No event of the trace is a call. -/
def Quiet (tr : Trace) : Prop := ∀ x ∈ tr, ∀ who a, x.1 ≠ .call who a

/-- From `w` to every world `v` with the same loan, a later time and nothing taken out there is a way without any call; it brings exactly the difference. -/
theorem outside_way {w v : World} (h1 : v.loan = w.loan) (h2 : w.sol ≤ v.sol) (h3 : w.now ≤ v.now) (h4 : 0 < v.rent)
    (h5 : ∀ b, w.u = some b → ∃ b', v.u = some b' ∧ b.amount ≤ b'.amount ∧ b.deposit ≤ b'.deposit) :
    ∃ es tr, run tre w es = some (v, tr) ∧ Quiet tr ∧ stray .sol tr.all = v.sol - w.sol ∧ stray .usdc tr.all = v.has .loan .usdc - w.has .loan .usdc := by
  obtain ⟨loan, sol, u, rent, now, works, frozen⟩ := w
  obtain ⟨loan', sol', u', rent', now', works', frozen'⟩ := v
  simp only at h1 h2 h3 h4 h5; subst h1
  -- the end is the same in every case
  have tail : ∀ (fr : Bool) (wo : Key → Bool), run tre ⟨loan', sol, u', rent, now, wo, fr⟩ [.gift .sol (sol' - sol), .wait (now' - now).toNat, .setRent rent', .accounts works' frozen'] =
      some (⟨loan', sol', u', rent', now', works', frozen'⟩, [(.gift .sol (sol' - sol), [⟨.outside, .loan, .sol, sol' - sol⟩]), (.wait (now' - now).toNat, []), (.setRent rent', []),
        (.accounts works' frozen', [])]) := by
    intro fr wo
    have e1 : sol + (sol' - sol) = sol' := by omega
    have e2 : now + ((now' - now).toNat : Int) = now' := by omega
    simp only [run, gift_sol]; simp only [next, h4, ite_true, e1, e2]
  cases u with
  | none =>
    cases u' with
    | none =>
      exact ⟨_, _, tail _ _, by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> simp, by simp [Trace.all, stray, sum], by simp [Trace.all, stray, sum, World.has]⟩
    | some b =>
      have start : run tre ⟨loan', sol, none, rent, now, works, frozen⟩ [.makeU b.deposit, .gift .usdc b.amount] =
          some (⟨loan', sol, some b, rent, now, works, false⟩, [(.makeU b.deposit, [⟨.outside, .deposit, .sol, b.deposit⟩]), (.gift .usdc b.amount, [⟨.outside, .loan, .usdc, b.amount⟩])]) := by
        have q := gift_usdc (tre := tre) ⟨loan', sol, some ⟨0, b.deposit⟩, rent, now, works, false⟩ b.amount rfl rfl
        simp only [Nat.zero_add] at q
        simp only [run]; simp only [next, ite_true] at q ⊢; rw [q]
      exact ⟨_, _, run_append start (tail _ _), by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp,
        by simp [Trace.all, stray, sum], by simp [Trace.all, stray, sum, World.has]⟩
  | some b =>
    obtain ⟨b', rfl, g1, g2⟩ := h5 b rfl
    have start : run tre ⟨loan', sol, some b, rent, now, works, frozen⟩ [.accounts works false, .gift .usdc (b'.amount - b.amount), .giftU (b'.deposit - b.deposit)] =
        some (⟨loan', sol, some b', rent, now, works, false⟩, [(.accounts works false, []), (.gift .usdc (b'.amount - b.amount), [⟨.outside, .loan, .usdc, b'.amount - b.amount⟩]),
          (.giftU (b'.deposit - b.deposit), [⟨.outside, .deposit, .sol, b'.deposit - b.deposit⟩])]) := by
      have q := gift_usdc (tre := tre) ⟨loan', sol, some b, rent, now, works, false⟩ (b'.amount - b.amount) rfl rfl
      have r := gift_u (tre := tre) ⟨loan', sol, some ⟨b.amount + (b'.amount - b.amount), b.deposit⟩, rent, now, works, false⟩ (b'.deposit - b.deposit) rfl
      have e1 : b.amount + (b'.amount - b.amount) = b'.amount := by omega
      have e2 : b.deposit + (b'.deposit - b.deposit) = b'.deposit := by omega
      simp only [e1, e2] at q r
      simp only [run]; rw [show next tre ⟨loan', sol, some b, rent, now, works, frozen⟩ (.accounts works false) = some (⟨loan', sol, some b, rent, now, works, false⟩, []) from rfl]
      simp only [q, r]
    exact ⟨_, _, run_append start (tail _ _), by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp,
      by simp [Trace.all, stray, sum], by simp [Trace.all, stray, sum, World.has]⟩
end

end Code
