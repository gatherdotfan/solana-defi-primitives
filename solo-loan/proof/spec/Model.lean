/-!
# Solo Loan v2: the model

One loan address L and its USDC account U, exactly as DESIGN-V2.md describes them.

* `Loan.act` and `rule`: what the PROGRAM decides (new state, list of money moves).
* `World.move`: what the NETWORK does with a money move, and when it refuses.
* `step`: one call of the program. `none` means refused; a refused call changes nothing.
* `next`, `run`: calls, and everything outsiders can do between them, in any order.

Not in the model, so conditions of every statement:
* The signer who pays has the money, in an account that he may spend from.
* L never signs from outside, so no person in a loan is L itself.
* Numbers in the call data are u64 (T is u32). Sums inside L and U never pass u64, because the
  whole supply of SOL and of USDC does not.
* A SOL credit reaches any wallet. The network can refuse a tiny credit to an empty wallet, or, through
  another program, a credit to an executable account. (See the design, "Rules for apps".)
-/
namespace SoloLoan

abbrev Key := Nat                       -- the 32 bytes of an address, read as a number

inductive Coin  | sol | usdc                                       deriving DecidableEq, Repr
inductive Side  | borrower | lender                                deriving DecidableEq, Repr
inductive Phase | opened | active | repaid | defaulted | cancelled deriving DecidableEq, Repr

def Coin.other : Coin → Coin
  | .sol => .usdc
  | .usdc => .sol

/-- The loan or the offer has ended. -/
def Phase.final : Phase → Bool
  | .opened | .active => false
  | .repaid | .defaulted | .cancelled => true

/-- 1% of the principal, rounded up. -/
def fee (p : Nat) : Nat := p / 100 + if p % 100 = 0 then 0 else 1

/-! ## The state of a loan -/

structure Terms where
  side : Side                           -- who made the offer
  lent : Coin                           -- the coin that is borrowed ("kind")
  P : Nat                               -- principal
  C : Nat                               -- collateral, in the other coin
  R : Nat                               -- repayment, in the lent coin
  T : Nat                               -- seconds
  deriving DecidableEq, Repr

/-- The coin and the amount that a side brings in. -/
def Terms.coinOf (t : Terms) : Side → Coin
  | .borrower => t.lent.other
  | .lender => t.lent
def Terms.stake (t : Terms) : Side → Nat
  | .borrower => t.C
  | .lender => t.P + fee t.P

def Side.other : Side → Side
  | .borrower => .lender
  | .lender => .borrower

/-- The 129 bytes. -/
structure Loan where
  phase : Phase
  terms : Terms
  deadline : Int
  endedAt : Int
  borrower : Key
  lender : Key
  id : Nat
  bump : Nat
  solOwed : Nat
  usdcPaid : Bool
  deriving DecidableEq, Repr

def Loan.maker (s : Loan) : Key :=
  match s.terms.side with
  | .borrower => s.borrower
  | .lender => s.lender

/-- Who receives coin `c` at the end: the lender the lent coin, the borrower the other one, swapped
after a default. After a cancel both keys are the maker. -/
def Loan.receiver (s : Loan) (c : Coin) : Key :=
  if (if s.phase = .defaulted then c.other else c) = s.terms.lent then s.lender else s.borrower

/-- What is locked inside for a party, before any payout (the table of the design). -/
def Loan.holds (s : Loan) (c : Coin) : Nat :=
  match s.phase with
  | .opened | .cancelled => if c = s.terms.coinOf s.terms.side then s.terms.stake s.terms.side else 0
  | .active | .defaulted => if c = s.terms.lent then 0 else s.terms.C
  | .repaid              => if c = s.terms.lent then s.terms.R else s.terms.C

/-- That coin is marked as paid. (`settled_means_paid`: then it really is.) -/
def Loan.settled (s : Loan) : Coin → Prop
  | .sol => s.solOwed = 0
  | .usdc => s.usdcPaid = true
/-- Both sides are paid. -/
def Loan.paid (s : Loan) : Prop := s.solOwed = 0 ∧ s.usdcPaid = true

/-! ## The world around it -/

/-- The loan's USDC account U: its USDC and its own SOL deposit. -/
structure Usdc where
  amount : Nat
  deposit : Nat
  deriving DecidableEq, Repr

structure World where
  loan : Option Loan                    -- `none`: nothing was ever created at L
  sol : Nat                             -- lamports of L
  u : Option Usdc                       -- `none`: U does not exist
  rent : Nat                            -- the present rent minimum of L
  now : Int
  works : Key → Bool                    -- the key's USDC account exists, is still its own, is not frozen
  frozen : Bool                         -- U is frozen by Circle

inductive Place
  | wallet (k : Key)
  | loan                                -- the SOL of L and the USDC of U
  | deposit                             -- the SOL of U
  | outside                             -- somebody who sends money without calling the program
  deriving DecidableEq, Repr

structure Move where
  src : Place
  dst : Place
  coin : Coin
  amount : Nat
  deriving DecidableEq, Repr

/-- What L and U hold. -/
def World.has (w : World) : Place → Coin → Nat
  | .loan, .sol => w.sol
  | .loan, .usdc => match w.u with | some b => b.amount | none => 0
  | .deposit, .sol => match w.u with | some b => b.deposit | none => 0
  | _, _ => 0

/-- Takes money from its source, or refuses. -/
def World.debit (w : World) : Place → Coin → Nat → Option World
  | .loan, .sol, x => if x ≤ w.sol then some { w with sol := w.sol - x } else none
  | .loan, .usdc, x =>
      match w.u with
      | some b => if x ≤ b.amount ∧ w.frozen = false
                  then some { w with u := some { b with amount := b.amount - x } } else none
      | none => none
  | .deposit, .sol, x =>
      match w.u with
      | some b => if x ≤ b.deposit then some { w with u := some { b with deposit := b.deposit - x } } else none
      | none => none
  | .deposit, .usdc, _ => none
  | .wallet _, _, _ | .outside, _, _ => some w

/-- Gives money to its target, or refuses. -/
def World.credit (w : World) : Place → Coin → Nat → Option World
  | .loan, .sol, x => some { w with sol := w.sol + x }
  | .loan, .usdc, x =>
      match w.u with
      | some b => if w.frozen = false then some { w with u := some { b with amount := b.amount + x } } else none
      | none => none
  | .deposit, .sol, x =>
      match w.u with
      | some b => some { w with u := some { b with deposit := b.deposit + x } }
      | none => none
  | .deposit, .usdc, _ => none
  | .wallet k, .usdc, _ => if w.works k then some w else none
  | .wallet _, .sol, _ | .outside, _, _ => some w

/-- A transfer of zero is not made, and nothing is looked at. -/
def World.move (w : World) (m : Move) : Option World :=
  if m.amount = 0 then some w else
  match w.debit m.src m.coin m.amount with
  | some v => v.credit m.dst m.coin m.amount
  | none => none

def World.moves (w : World) : List Move → Option World
  | [] => some w
  | m :: ms => match w.move m with
    | some v => v.moves ms
    | none => none

/-! ## The program -/

inductive Act
  | create (id bump : Nat) (t : Terms)  -- the program finds the bump itself; it is not call data
  | cancel
  | accept (t : Terms)
  | repay (t : Terms) (borrower : Key)
  | claim
  | payOut (c : Coin)
  | refund
  deriving DecidableEq, Repr

/-- What the program decides about an existing loan. `who` signed; `tre` is the treasury. -/
def Loan.act (tre : Key) (w : World) (who : Key) (s : Loan) : Act → Option (Loan × List Move)
  | .create .. => none
  | .cancel =>
      if s.phase = .opened ∧ who = s.maker then
        some ({ s with phase := .cancelled, endedAt := w.now }, [])
      else none
  | .accept t =>
      if s.phase = .opened ∧ t = s.terms ∧ w.now + t.T < 2 ^ 63 then
        let borrower := match t.side with | .borrower => s.borrower | .lender => who
        let lender := match t.side with | .borrower => who | .lender => s.lender
        some ({ s with phase := .active, borrower, lender, deadline := w.now + t.T,
                       solOwed := if t.lent = .sol then 0 else t.C },
          [⟨.wallet who, .loan, t.coinOf t.side.other, t.stake t.side.other⟩,
           ⟨.loan, .wallet borrower, t.lent, t.P⟩,
           ⟨.loan, .wallet tre, t.lent, fee t.P⟩])
      else none
  | .repay t b =>
      if s.phase = .active ∧ t = s.terms ∧ b = s.borrower then
        some ({ s with phase := .repaid, endedAt := w.now,
                       solOwed := if t.lent = .sol then t.R else s.solOwed },
          [⟨.wallet who, .loan, t.lent, t.R⟩])
      else none
  | .claim =>
      if s.phase = .active ∧ who = s.lender ∧ s.deadline ≤ w.now then
        some ({ s with phase := .defaulted, endedAt := w.now }, [])
      else none
  | .payOut .sol =>
      if s.phase.final then
        some ({ s with solOwed := 0 }, [⟨.loan, .wallet (s.receiver .sol), .sol, s.solOwed⟩])
      else none
  | .payOut .usdc =>                    -- the whole balance of U, then U is closed into L
      match w.u with
      | some b =>
          if s.phase.final then
            some ({ s with usdcPaid := true },
              [⟨.loan, .wallet (s.receiver .usdc), .usdc, b.amount⟩, ⟨.deposit, .loan, .sol, b.deposit⟩])
          else none
      | none => none
  | .refund =>
      if s.phase.final ∧ s.solOwed = 0 ∧ s.usdcPaid = true then
        some (s, [⟨.loan, .wallet s.maker, .sol, w.sol - w.rent⟩])   -- 0 if L holds the minimum or less
      else none

/-- What the program decides. Create works only at an address where nothing was ever created. -/
def rule (tre : Key) (w : World) (who : Key) (a : Act) : Option (Loan × List Move) :=
  match w.loan with
  | some s => s.act tre w who a
  | none =>
      match a with
      | .create id bump t =>
          if w.u.isSome ∧ t.P + fee t.P < 2 ^ 64 then
            some ({ phase := .opened, terms := t, deadline := 0, endedAt := 0,
                    borrower := who, lender := who, id, bump, usdcPaid := false,
                    solOwed := if t.coinOf t.side = .sol then t.stake t.side else 0 },
              [⟨.wallet who, .loan, .sol, w.rent - w.sol⟩,           -- only what is missing for the rent
               ⟨.wallet who, .loan, t.coinOf t.side, t.stake t.side⟩])
          else none
      | _ => none

/-- One call: the program decides, the network moves the money, the state is saved. -/
def step (tre : Key) (w : World) (who : Key) (a : Act) : Option (World × List Move) :=
  match rule tre w who a with
  | none => none
  | some (s, ms) =>
    match w.moves ms with
    | none => none
    | some v => some ({ v with loan := some s, u := if a = .payOut .usdc then none else v.u }, ms)

/-! ## What happens between calls -/

inductive Event
  | call (who : Key) (a : Act)
  | gift (c : Coin) (x : Nat)           -- anyone sends SOL to L or USDC to U
  | giftU (x : Nat)                     -- anyone sends SOL to U
  | makeU (d : Nat)                     -- anyone creates U, also again after it was closed
  | wait (t : Nat)
  | setRent (r : Nat)
  | accounts (works : Key → Bool) (frozen : Bool)   -- owners and Circle do what they like

def World.receive (w : World) (m : Move) : Option (World × List Move) := (w.move m).map (·, [m])

def next (tre : Key) (w : World) : Event → Option (World × List Move)
  | .call who a => step tre w who a
  | .gift c x => w.receive ⟨.outside, .loan, c, x⟩
  | .giftU x => w.receive ⟨.outside, .deposit, .sol, x⟩
  | .makeU d => if w.u = none then some ({ w with u := some ⟨0, d⟩, frozen := false },
                                         [⟨.outside, .deposit, .sol, d⟩]) else none
  | .wait t => some ({ w with now := w.now + t }, [])
  | .setRent r => if 0 < r then some ({ w with rent := r }, []) else none
  | .accounts works frozen => some ({ w with works, frozen }, [])

/-- What happened, with the money that each event moved. -/
abbrev Trace := List (Event × List Move)

def run (tre : Key) : World → List Event → Option (World × Trace)
  | w, [] => some (w, [])
  | w, e :: es =>
    match next tre w e with
    | none => none
    | some (v, ms) =>
      match run tre v es with
      | none => none
      | some (z, tr) => some (z, (e, ms) :: tr)

structure Offer where
  maker : Key
  id : Nat
  bump : Nat
  terms : Terms

/-- `w` is reached by some life of the address: a successful create in `w0`, then anything at all.
SOL and USDC may lie there before. Every statement about "every loan" is about every `Life`. -/
def Life (tre : Key) (w0 : World) (o : Offer) (w : World) (tr : Trace) : Prop :=
  w0.loan = none ∧ 0 < w0.rent ∧
  ∃ es, run tre w0 (.call o.maker (.create o.id o.bump o.terms) :: es) = some (w, tr)

/-! ## The network's rent rule, needed only to show that a way out really works -/

/-- Calls one after the other. Besides the program, the network must agree: L ends with at least the
present minimum, or unchanged. This is allowed by the rule of today (SIMD-0392: below the minimum an account may
lose nothing) and by the one before it (below the minimum it may gain nothing). -/
def pass (tre : Key) : World → List (Key × Act) → Option World
  | w, [] => some w
  | w, (who, a) :: l =>
    match step tre w who a with
    | some (v, _) => if w.rent ≤ v.sol ∨ v.sol = w.sol then pass tre v l else none
    | none => none

/-- `t` seconds later, after somebody (it may be the party itself) sent `x` lamports to L. -/
def World.later (w : World) (t x : Nat) : World := { w with now := w.now + t, sol := w.sol + x }

/-- What L lacks for the SOL owed and the present rent minimum. 0 unless the rent rose (`nothing_is_missing`). -/
def World.missing (w : World) (s : Loan) : Nat := s.solOwed + w.rent - w.sol

/-- Seconds until the loan can be ended without a repayment: 0, or until the deadline of an active loan. -/
def World.wait (w : World) (s : Loan) : Nat := if s.phase = .active then (s.deadline - w.now).toNat else 0

/-! ## Counting -/

def sum (f : Move → Nat) : List Move → Nat
  | [] => 0
  | m :: ms => f m + sum f ms

/-- What arrived at a place, and what left it. -/
def into (p : Place) (c : Coin) (ms : List Move) : Nat := sum (fun m => if m.dst = p ∧ m.coin = c then m.amount else 0) ms
def outOf (p : Place) (c : Coin) (ms : List Move) : Nat := sum (fun m => if m.src = p ∧ m.coin = c then m.amount else 0) ms

/-- What a person has more, or less, in coin `c`. -/
def net (k : Key) (c : Coin) (ms : List Move) : Int := (into (.wallet k) c ms : Int) - outOf (.wallet k) c ms

def Trace.all (tr : Trace) : List Move := tr.flatMap (·.2)

/-- Everything that the payouts of coin `c` took out of the loan. -/
def Trace.paidOut (c : Coin) : Trace → Nat
  | [] => 0
  | (e, ms) :: tr => (match e with
      | .call _ (.payOut c') => if c' = c then outOf .loan c ms else 0
      | _ => 0) + Trace.paidOut c tr

/-- What came into the loan without a signature for it: strays, and for SOL also the deposit of U. -/
def stray (c : Coin) (ms : List Move) : Nat :=
  sum (fun m => if m.dst = .loan ∧ m.coin = c ∧ (m.src = .outside ∨ m.src = .deposit) then m.amount else 0) ms

/-- **Who gets what.** The whole life of a loan as money moves, for every ending. `payer` repaid it. -/
def story (tre payer : Key) (s : Loan) : List Move :=
  let t := s.terms
  let borrower := Place.wallet s.borrower
  let lender := Place.wallet s.lender
  let start := [⟨borrower, .loan, t.lent.other, t.C⟩, ⟨lender, .loan, t.lent, t.P + fee t.P⟩,
                ⟨.loan, borrower, t.lent, t.P⟩, ⟨.loan, .wallet tre, t.lent, fee t.P⟩]
  let offer := Move.mk (.wallet s.maker) .loan (t.coinOf t.side) (t.stake t.side)
  match s.phase with
  | .opened => [offer]
  | .cancelled => [offer, ⟨.loan, .wallet s.maker, t.coinOf t.side, t.stake t.side⟩]
  | .active => start
  | .repaid => start ++ [⟨.wallet payer, .loan, t.lent, t.R⟩,
                         ⟨.loan, lender, t.lent, t.R⟩, ⟨.loan, borrower, t.lent.other, t.C⟩]
  | .defaulted => start ++ [⟨.loan, lender, t.lent.other, t.C⟩]

end SoloLoan
