import Theorems
/-!
# Examples

Twelve complete lives (4 kinds of loan x 3 endings), computed by Lean with the real `run`. They show that the
conditions of the theorems can be true. All of them: P = 1000, fee 10, C = 50, R = 1100, T = 100 seconds,
rent minimum 5, deposit of U 2 (paid by somebody else).
-/
namespace SoloLoan.Examples

def B : Key := 1                        -- the borrower
def D : Key := 2                        -- the lender
def treasury : Key := 9

def start : World :=
  { loan := none, sol := 0, u := some ⟨0, 2⟩, rent := 5, now := 0, works := fun _ => true, frozen := false }
def terms (side : Side) (lent : Coin) : Terms := ⟨side, lent, 1000, 50, 1100, 100⟩

inductive Ending | repay | default | cancel

def offer (side : Side) (lent : Coin) : Offer :=
  ⟨match side with | .borrower => B | .lender => D, 7, 255, terms side lent⟩
/-- What happens after create. -/
def rest (side : Side) (lent : Coin) (e : Ending) : List Event :=
  let t := terms side lent
  let maker := (offer side lent).maker
  let taker := match side with | .borrower => D | .lender => B
  (match e with
    | .repay => [.call taker (.accept t), .wait 60, .call B (.repay t B)]
    | .default => [.call taker (.accept t), .wait 100, .call D .claim]
    | .cancel => [.call maker .cancel]) ++
  [.call 0 (.payOut .usdc), .call 0 (.payOut .sol), .call 0 .refund]
def life (side : Side) (lent : Coin) (e : Ending) : Option (World × Trace) :=
  let o := offer side lent
  run treasury start (.call o.maker (.create o.id o.bump o.terms) :: rest side lent e)

/-- Gain or loss of each person as (SOL, USDC); then the SOL left in L. `none` if anything is not finished. -/
structure Result where
  borrower : Int × Int
  lender : Int × Int
  treasury : Int × Int
  left : Nat
  deriving DecidableEq
def result (r : Option (World × Trace)) : Option Result :=
  match r with
  | some (w, tr) =>
    match w.loan, w.u with
    | some s, none =>
      if s.phase.final ∧ s.solOwed = 0 ∧ s.usdcPaid then
        let n k := (net k .sol tr.all, net k .usdc tr.all)
        some ⟨n B, n D, n Examples.treasury, w.sol⟩
      else none
    | _, _ => none
  | none => none

/-! The maker also pays 5 SOL for the receipt and gets the 2 SOL of U: -3 SOL in all. -/

-- SOL borrowed, the borrower made the offer: repaid, defaulted, cancelled
example : result (life .borrower .sol .repay)   = some ⟨(-103, 0), (90, 0), (10, 0), 5⟩ := by decide
example : result (life .borrower .sol .default) = some ⟨(997, -50), (-1010, 50), (10, 0), 5⟩ := by decide
example : result (life .borrower .sol .cancel)  = some ⟨(-3, 0), (0, 0), (0, 0), 5⟩ := by decide
-- SOL borrowed, the lender made the offer
example : result (life .lender .sol .repay)     = some ⟨(-100, 0), (87, 0), (10, 0), 5⟩ := by decide
example : result (life .lender .sol .default)   = some ⟨(1000, -50), (-1013, 50), (10, 0), 5⟩ := by decide
example : result (life .lender .sol .cancel)    = some ⟨(0, 0), (-3, 0), (0, 0), 5⟩ := by decide
-- USDC borrowed, the borrower made the offer
example : result (life .borrower .usdc .repay)   = some ⟨(-3, -100), (0, 90), (0, 10), 5⟩ := by decide
example : result (life .borrower .usdc .default) = some ⟨(-53, 1000), (50, -1010), (0, 10), 5⟩ := by decide
example : result (life .borrower .usdc .cancel)  = some ⟨(-3, 0), (0, 0), (0, 0), 5⟩ := by decide
-- USDC borrowed, the lender made the offer
example : result (life .lender .usdc .repay)     = some ⟨(0, -100), (-3, 90), (0, 10), 5⟩ := by decide
example : result (life .lender .usdc .default)   = some ⟨(-50, 1000), (47, -1010), (0, 10), 5⟩ := by decide
example : result (life .lender .usdc .cancel)    = some ⟨(0, 0), (-3, 0), (0, 0), 5⟩ := by decide

def Ending.phase : Ending → Phase | .repay => .repaid | .default => .defaulted | .cancel => .cancelled

/-- Every one of them is a `Life` that ends paid, so all theorems about lives and endings speak about them. -/
theorem all_twelve : ∀ side lent (e : Ending), ∃ w tr s, life side lent e = some (w, tr) ∧
    Life treasury start (offer side lent) w tr ∧ w.loan = some s ∧ s.phase = e.phase ∧ s.phase.final ∧ s.paid := by
  intro side lent e
  have : ∃ w tr s, life side lent e = some (w, tr) ∧ w.loan = some s ∧ s.phase = e.phase ∧ s.phase.final ∧ s.paid := by
    cases side <;> cases lent <;> cases e <;> exact ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨w, tr, s, h, h'⟩ := this
  exact ⟨w, tr, s, h, ⟨rfl, by decide, _, h⟩, h'⟩

/-! ## A troubled life

A SOL loan made by the borrower. Strays before and after create, the rent rises from 5 to 8, the borrower breaks its
USDC account, U is made again. Each condition of the theorems about the way out is met or missed here on purpose. -/

def t1 : Terms := terms .borrower .sol
def start1 : World := { start with sol := 1, u := some ⟨3, 2⟩ }
def active1 : List Event :=
  [.gift .usdc 4, .gift .sol 6, .giftU 1, .call D (.accept t1), .setRent 20,
   .accounts (fun k => k ≠ B) false]
def after (es : List Event) : Option (World × Trace) :=
  run treasury start1 (.call B (.create 7 255 t1) :: (active1 ++ es))
def after2 (es : List Event) : Option World := (after es).map (·.1)

-- The maker paid only 4 for the rent: 1 was there. L holds 11, less than the new minimum.
example : (after2 []).map (fun w => (w.sol, w.has .loan .usdc, w.rent)) = some (11, 57, 20) := by decide

-- The lender claims and is paid, although the borrower's account is broken; strays (3 + 4) go with the USDC.
example : (after [.wait 100, .call D .claim, .call 0 (.payOut .usdc)]).map
    (fun r => (net D .usdc r.2.all, r.1.sol)) = some (57, 14) := by decide

-- The borrower can repay, but his own payout waits for his own account. The lender's does not.
def repaid1 : List Event := [.call B (.repay t1 B)]
example : after2 (repaid1 ++ [.call 0 (.payOut .usdc)]) |>.isNone := by decide
example : after2 (repaid1 ++ [.call 0 (.payOut .sol)]) |>.isSome := by decide
-- The refund waits too, until both sides are paid.
example : after2 (repaid1 ++ [.call 0 (.payOut .sol), .call 0 .refund]) |>.isNone := by decide

-- With 1100 owed and 11 + 1100 inside, the network refuses the SOL payout: L would end at 11, under 20.
-- With the missing 9 it passes, with 8 it does not. Never more than 20 - 5 is missing (`nothing_is_missing`).
example : (after2 repaid1).bind (fun w => w.loan.map w.missing) = some 9 := by decide
example : (after2 repaid1).bind (fun w => pass treasury (w.later 0 8) [(0, .payOut .sol)]) |>.isNone := by decide
example : (after2 repaid1).bind (fun w => pass treasury w [(0, .payOut .sol)]) |>.isNone := by decide
example : (after2 repaid1).bind (fun w => pass treasury (w.later 0 9) [(0, .payOut .sol)]) |>.isSome := by decide

-- A second USDC payout without U fails. After U is made again it pays only the new stray, to the same person.
def twice : List Event := [.wait 100, .call D .claim, .call 0 (.payOut .usdc), .call 0 (.payOut .sol)]
example : after2 (twice ++ [.call 0 (.payOut .usdc)]) |>.isNone := by decide
example : (after (twice ++ [.makeU 2, .gift .usdc 9, .call 0 (.payOut .usdc)])).map
    (fun r => (net D .usdc r.2.all, r.2.paidOut .usdc)) = some (66, 66) := by decide
-- The refund leaves exactly the present minimum; with less inside it succeeds and moves nothing.
example : (after2 (twice ++ [.call 0 .refund])).map (·.sol) = some 14 := by decide
example : (after2 (twice ++ [.setRent 3, .call 0 .refund])).map (·.sol) = some 3 := by decide

-- A frozen U: a SOL loan can still be repaid, a USDC loan cannot, and its lender can still claim and be paid.
def frozenUsdc (es : List Event) : Option (World × Trace) := run treasury start
  ([.call D (.create 7 255 (terms .lender .usdc)), .call B (.accept (terms .lender .usdc)), .accounts (fun _ => true) true] ++ es)
example : after2 (.accounts (fun _ => true) true :: repaid1) |>.isSome := by decide
example : frozenUsdc [.call B (.repay (terms .lender .usdc) B)] |>.isNone := by decide
example : (frozenUsdc [.wait 100, .call D .claim, .call 0 (.payOut .sol)]).map (fun r => net D .sol r.2.all)
    = some 45 := by decide

-- Refused: before the deadline, by the wrong person, with other terms, a second create, a payout before the end.
example : after2 [.wait 99, .call D .claim] |>.isNone := by decide
example : after2 [.wait 100, .call B .claim] |>.isNone := by decide
example : after2 [.call B (.repay { t1 with R := 1 } B)] |>.isNone := by decide
example : after2 [.call B (.create 7 255 t1)] |>.isNone := by decide
example : after2 [.call 0 (.payOut .sol)] |>.isNone := by decide

/-! ## Zeros and one person as everybody -/

def zero : Terms := ⟨.lender, .usdc, 0, 0, 0, 0⟩
example : (run treasury { start with works := fun _ => false, frozen := true }
    [.call D (.create 7 255 zero), .call D (.accept zero), .call 0 (.repay zero D), .call 0 (.payOut .usdc),
     .call 0 (.payOut .sol), .call 0 .refund]).map (fun r => (r.1.sol, net D .sol r.2.all)) = some (5, -3) := by decide
-- Borrower, lender, payer and treasury are one key: only the receipt costs something.
example : (run D start
    [.call D (.create 7 255 (terms .lender .sol)), .call D (.accept (terms .lender .sol)),
     .call D (.repay (terms .lender .sol) D), .call 0 (.payOut .usdc), .call 0 (.payOut .sol), .call 0 .refund]).map
    (fun r => (net D .sol r.2.all, net D .usdc r.2.all)) = some (-3, 0) := by decide

/-! ## The conditions of the way-out theorems can be true

An active loan of each coin, and an open offer, all after a rise of the rent. -/

def short (lent : Coin) (accepted : Bool) : Option (World × Trace) := run treasury start
  (.call B (.create 7 255 (terms .borrower lent)) ::
    ((if accepted then [.call D (.accept (terms .borrower lent))] else []) ++ [.setRent 8]))

theorem way_out_applies : ∀ (lent : Coin) (accepted : Bool), ∃ w tr s, Life treasury start (offer .borrower lent) w tr ∧ w.loan = some s ∧
    s.phase = (if accepted then .active else .opened) ∧ w.works s.borrower ∧ w.works s.lender ∧ w.frozen = false ∧
    ∃ calls u tr', (∀ c ∈ calls, OwnCall s c) ∧
      pass treasury (w.later (w.wait s) (w.missing s)) calls = some u ∧
      Life treasury start (offer .borrower lent) u (tr ++ tr') ∧ AllOut u := by
  intro lent accepted
  have : ∃ w tr s, short lent accepted = some (w, tr) ∧ w.loan = some s ∧
      s.phase = (if accepted then .active else .opened) ∧ w.works s.borrower ∧ w.works s.lender ∧ w.frozen = false := by
    cases lent <;> cases accepted <;> exact ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨w, tr, s, h, h1, h2, h3, h4, h5⟩ := this
  have L : Life treasury start (offer .borrower lent) w tr := ⟨rfl, by decide, _, h⟩
  exact ⟨w, tr, s, L, h1, h2, h3, h4, h5, way_out L h1 0 h3 h4 h5⟩

/-- The lender (or the borrower) gets the collateral although the account of the other one is broken. -/
def alone (lent : Coin) (broken : Key) : Option (World × Trace) := run treasury start
  [.call B (.create 7 255 (terms .borrower lent)), .call D (.accept (terms .borrower lent)), .setRent 8,
   .accounts (fun k => k ≠ broken) false]

theorem alone_applies : ∀ lent : Coin, ∀ broken, broken = B ∨ broken = D → ∃ w tr s,
    Life treasury start (offer .borrower lent) w tr ∧ w.loan = some s ∧ s.phase = .active ∧ ¬ w.works broken ∧
    w.frozen = false ∧ (if broken = B then w.works s.lender else w.works s.borrower) := by
  intro lent broken hb
  have : ∃ w tr s, alone lent broken = some (w, tr) ∧ w.loan = some s ∧ s.phase = .active ∧ ¬ w.works broken ∧
      w.frozen = false ∧ (if broken = B then w.works s.lender else w.works s.borrower) := by
    rcases hb with rfl | rfl <;> cases lent <;> exact ⟨_, _, _, rfl, rfl, rfl, by decide, rfl, by decide⟩
  obtain ⟨w, tr, s, h, h'⟩ := this
  exact ⟨w, tr, s, ⟨rfl, by decide, _, h⟩, h'⟩

/-- After a repayment, with the account of one side broken, the other side is still paid at once. -/
theorem each_payout_applies : ∀ lent : Coin, ∀ broken, broken = B ∨ broken = D → ∃ w tr s c,
    Life treasury start (offer .borrower lent) w tr ∧ w.loan = some s ∧ s.phase = .repaid ∧ ¬ w.works broken ∧
    ¬ s.settled c ∧ s.receiver c ≠ broken ∧ s.holds c ≠ 0 ∧ (c = .usdc → w.works (s.receiver .usdc) ∧ w.frozen = false) := by
  intro lent broken hb
  have key : ∀ c w tr s, run treasury start (.call B (.create 7 255 (terms .borrower lent)) ::
      [.call D (.accept (terms .borrower lent)), .call B (.repay (terms .borrower lent) B), .setRent 8,
       .accounts (fun k => k ≠ broken) false]) = some (w, tr) → w.loan = some s → s.phase = .repaid ∧ ¬ w.works broken ∧
      ¬ s.settled c ∧ s.receiver c ≠ broken ∧ s.holds c ≠ 0 ∧ (c = .usdc → w.works (s.receiver .usdc) ∧ w.frozen = false) →
      ∃ w tr s c, Life treasury start (offer .borrower lent) w tr ∧ w.loan = some s ∧ s.phase = .repaid ∧ ¬ w.works broken ∧
      ¬ s.settled c ∧ s.receiver c ≠ broken ∧ s.holds c ≠ 0 ∧ (c = .usdc → w.works (s.receiver .usdc) ∧ w.frozen = false) :=
    fun c w tr s h hl h' => ⟨w, tr, s, c, ⟨rfl, by decide, _, h⟩, hl, h'⟩
  rcases hb with rfl | rfl <;> cases lent
  · exact key .sol _ _ _ rfl rfl (by unfold Loan.settled; decide)
  · exact key .usdc _ _ _ rfl rfl (by unfold Loan.settled; decide)
  · exact key .usdc _ _ _ rfl rfl (by unfold Loan.settled; decide)
  · exact key .sol _ _ _ rfl rfl (by unfold Loan.settled; decide)

end SoloLoan.Examples
