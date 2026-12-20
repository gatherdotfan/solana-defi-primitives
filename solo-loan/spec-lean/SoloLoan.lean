import Std
namespace SoloLoan
abbrev Key := Nat
inductive Asset | sol | usdc deriving DecidableEq
inductive Phase | fresh | posted | active | cancelled | expired | repaid | defaulted deriving DecidableEq
inductive Place | wallet (k : Key) | pledge | pending | rent | recovery | revenue | tokenRent deriving DecidableEq
inductive Op | create | cancel | expire | fund | repay | fallback | seize | sweep | refund | close | deliver deriving DecidableEq
structure Terms where
  b : Key
  sponsor : Key
  only : Option Key
  principal : Nat
  repayment : Nat
  collateral : Nat
  pa : Asset
  ca : Asset
  deadline : Int
  duration : Int
  deriving DecidableEq
structure State where
  terms : Terms
  phase : Phase
  lender : Key
  maturity : Int
  pending : Nat
  refund : Nat
  paid : Nat
  deriving DecidableEq
structure Input where
  now : Int
  actor : Key
  signed : Bool
  sponsorSigned : Bool
  eligible : Bool
  matchesTerms : Bool
  wrongOwner : Bool
  frozen : Bool
  rentCost : Nat
  rentDrop : Nat
  source : Place
  asset : Asset
  balance : Nat
  reserve : Nat
  closeProceeds : Nat
  closeRent : Nat
  deriving DecidableEq
structure Move where
  src : Place
  dst : Place
  asset : Asset
  qty : Nat
  deriving DecidableEq
open Place Asset Phase
def fee (p : Nat) := (p+99)/100
def maxAmount : Nat := 2^64-1
def live (s : State) := s.phase = posted ∨ s.phase = active
def terminal (s : State) := s.phase ≠ fresh ∧ ¬ live s
def due (s : State) (p : Place) (a : Asset) : Nat :=
  match p with
  | pledge => if (s.phase = posted ∨ s.phase = active) ∧ s.terms.ca = a then s.terms.collateral else 0
  | pending => if a = usdc then s.pending else 0
  | rent => if a = sol then s.refund else 0
  | _ => 0
def protectedQty (s : State) (i : Input) : Nat :=
  if i.source = rent then i.reserve + s.refund + due s pledge sol
  else due s i.source i.asset
def finish (s : State) (i : Input) (p : Phase) (owed : Nat := 0) : State :=
  {s with phase := p, pending := owed, refund := min i.rentDrop s.paid}
def release (s : State) (k : Key) : Move :=
  ⟨pledge, wallet k, s.terms.ca, s.terms.collateral⟩
def payment (s : State) (i : Input) (dest : Place) : Move :=
  ⟨wallet i.actor, dest, s.terms.pa, s.terms.repayment⟩
def eligibleParty (_s : State) (i : Input) :=
  i.signed = true ∧ i.eligible = true ∧ i.matchesTerms = true
def canPay (s : State) (i : Input) :=
  s.phase = active ∧ i.now < s.maturity ∧ i.signed = true ∧ i.actor ≠ s.lender ∧ i.frozen = false
def canFund (s : State) (i : Input) :=
  s.phase = posted ∧ i.now < s.terms.deadline ∧ eligibleParty s i ∧ i.actor ≠ s.terms.b ∧
  (s.terms.only = none ∨ s.terms.only = some i.actor) ∧ i.now + s.terms.duration < 2^63
-- Moves are atomic effects. The environment checks account/amount feasibility separately.
inductive Step (s : State) (i : Input) : Op → State → List Move → Prop where
| create (h : s.phase = fresh ∧ eligibleParty s i ∧ i.actor = s.terms.b ∧ i.sponsorSigned = true ∧
    i.now < s.terms.deadline ∧ s.terms.duration > 0 ∧ s.terms.only ≠ some s.terms.b ∧
    s.terms.principal > 0 ∧ s.terms.repayment > 0 ∧ s.terms.collateral > 0 ∧
    s.terms.principal + fee s.terms.principal ≤ maxAmount) :
    Step s i .create {s with phase := posted, paid := i.rentCost, refund := 0, pending := 0, lender := 0, maturity := 0}
      [⟨wallet s.terms.sponsor,rent,sol,i.rentCost⟩,⟨wallet s.terms.b,pledge,s.terms.ca,s.terms.collateral⟩]
| cancel (h : s.phase = posted ∧ i.now < s.terms.deadline ∧ i.actor = s.terms.b ∧ i.signed = true) :
    Step s i .cancel (finish s i cancelled) [release s s.terms.b]
| expire (h : s.phase = posted ∧ i.now ≥ s.terms.deadline) :
    Step s i .expire (finish s i expired) [release s s.terms.b]
| fund (h : canFund s i) :
    Step s i .fund {s with phase := active, lender := i.actor, maturity := i.now + s.terms.duration}
      [⟨wallet i.actor,wallet s.terms.b,s.terms.pa,s.terms.principal⟩,
       ⟨wallet i.actor,revenue,s.terms.pa,fee s.terms.principal⟩]
| repay (h : canPay s i ∧ i.wrongOwner = false) :
    Step s i .repay (finish s i repaid) [payment s i (wallet s.lender),release s s.terms.b]
| fallback (h : canPay s i ∧ i.wrongOwner = true ∧ s.terms.pa = usdc) :
    Step s i .fallback (finish s i repaid s.terms.repayment) [payment s i pending,release s s.terms.b]
| seize (h : s.phase = active ∧ i.now ≥ s.maturity) :
    Step s i .seize (finish s i defaulted) [release s s.lender]
| sweep (h : s.phase ≠ fresh ∧ i.balance > protectedQty s i ∧
    ((i.source = rent ∧ i.asset = sol) ∨ ((i.source = pledge ∨ i.source = pending) ∧ i.asset = usdc))) :
    Step s i .sweep s [⟨i.source,recovery,i.asset,i.balance - protectedQty s i⟩]
| refund (h : terminal s ∧ s.refund > 0) :
    Step s i .refund {s with refund := 0} [⟨rent,wallet s.terms.sponsor,sol,s.refund⟩]
| close (h : s.phase ≠ fresh ∧ (i.source = pledge ∨ i.source = pending) ∧
    i.balance = 0 ∧ due s i.source usdc = 0) :
    Step s i .close s [⟨tokenRent,wallet s.terms.sponsor,sol,min i.closeProceeds i.closeRent⟩,
      ⟨tokenRent,rent,sol,i.closeProceeds - min i.closeProceeds i.closeRent⟩]
| deliver (h : s.phase = repaid ∧ s.pending > 0 ∧ i.wrongOwner = false ∧ i.frozen = false) :
    Step s i .deliver {s with pending := 0} [⟨pending,wallet s.lender,usdc,s.pending⟩]

-- No state update on a rejected instruction or external execution failure.
inductive Attempt (s : State) (i : Input) (op : Op) (ok : Bool) : State → List Move → Prop where
| success {t m} (ready : ok = true) (accepted : Step s i op t m) : Attempt s i op ok t m
| failure (h : ok = false ∨ ¬ ∃ t m, Step s i op t m) : Attempt s i op ok s []
variable {s t u : State} {i : Input} {o : Op} {m : List Move} {ok : Bool}

theorem rejected (h : Attempt s i o ok t m) (x : ok = false ∨ ¬ ∃ t m, Step s i o t m) :
    t = s ∧ m = [] := by
  cases h with
  | success r a => exact (x.elim (fun e => by simp [e] at r) (fun n => n ⟨_,_,a⟩)).elim
  | failure => exact ⟨rfl,rfl⟩

theorem rounding (p : Nat) (h : p > 0) :
    fee p > 0 ∧ 100 * fee p ≥ p ∧ 100 * fee p < p+100 ∧
    fee p = p/100 + (if p%100 = 0 then 0 else 1) := by
  unfold fee
  split <;> omega

theorem immutable (h : Step s i o t m) : t.terms = s.terms := by cases h <;> rfl
theorem funding (h : Step s i .fund t m) : canFund s i ∧ t.lender = i.actor ∧
    t.maturity = i.now + s.terms.duration ∧
    m = [⟨wallet i.actor,wallet s.terms.b,s.terms.pa,s.terms.principal⟩,
      ⟨wallet i.actor,revenue,s.terms.pa,fee s.terms.principal⟩] := by
  cases h with | fund a => exact ⟨a,rfl,rfl,rfl⟩
theorem cancellation (h : Step s i .cancel t m) :
    i.actor = s.terms.b ∧ i.signed = true ∧ i.now < s.terms.deadline := by
  cases h with | cancel a => exact ⟨a.2.2.1,a.2.2.2,a.2.1⟩
theorem repayment (h : Step s i .repay t m) : canPay s i ∧
    m = [payment s i (wallet s.lender), release s s.terms.b] := by
  cases h with | repay a => exact ⟨a.1,rfl⟩
theorem fallback_lock (h : Step s i .fallback t m) : canPay s i ∧ i.wrongOwner = true ∧
    s.terms.pa = usdc ∧ t.pending = s.terms.repayment ∧
    m = [payment s i pending,release s s.terms.b] := by
  cases h with | fallback a => exact ⟨a.1,a.2.1,a.2.2,rfl,rfl⟩
theorem strict_default (h : Step s i .seize t m) : i.now ≥ s.maturity ∧
    m = [release s s.lender] ∧ ¬ canPay s i := by
  cases h with | seize a => exact ⟨a.2,rfl,fun x => (Int.not_lt.mpr a.2) x.2.1⟩
theorem sweep_bound (h : Step s i .sweep t m) : t = s ∧
    ∃ x, m = [⟨i.source,recovery,i.asset,x⟩] ∧ x > 0 ∧ i.balance - x = protectedQty s i := by
  cases h with
  | sweep a => refine ⟨rfl,_,rfl,?_⟩; have := a.2.1; omega
theorem delivery (h : Step s i .deliver t m) : t.pending = 0 ∧
    m = [⟨pending,wallet s.lender,usdc,s.pending⟩] ∧ s.pending > 0 := by
  cases h with | deliver a => exact ⟨rfl,rfl,a.2.1⟩
theorem refund_once (h : Step s i .refund t m) :
    m = [⟨rent,wallet s.terms.sponsor,sol,s.refund⟩] ∧ t.refund = 0 ∧ s.refund > 0 := by
  cases h with | refund a => exact ⟨rfl,rfl,a.2⟩

theorem creation (h : Step s i .create t m) :
    i.actor = s.terms.b ∧ i.signed = true ∧ i.sponsorSigned = true ∧ s.phase = fresh ∧
    t.phase = posted ∧ m = [⟨wallet s.terms.sponsor,rent,sol,i.rentCost⟩,
      ⟨wallet s.terms.b,pledge,s.terms.ca,s.terms.collateral⟩] := by
  cases h with | create a => exact ⟨a.2.2.1,a.2.1.1,a.2.2.2.1,a.1,rfl,rfl⟩

theorem deadline_disjoint (h : Step s i .expire t m) :
    ¬ canFund s i ∧ m = [release s s.terms.b] := by
  cases h with | expire a => exact ⟨fun x => (Int.not_lt.mpr a.2) x.2.1,rfl⟩

theorem close_split (h : Step s i .close t m) :
    i.balance = 0 ∧ due s i.source usdc = 0 ∧
    ∃ x y, m = [⟨tokenRent,wallet s.terms.sponsor,sol,x⟩,⟨tokenRent,rent,sol,y⟩] ∧
      x ≤ i.closeRent ∧ x+y = i.closeProceeds := by
  cases h with
  | close a => refine ⟨a.2.2.1,a.2.2.2,_,_,rfl,?_⟩; omega

theorem terminal_stable (h : Step s i o t m) (a : terminal s) :
    t.phase = s.phase ∧ t.lender = s.lender ∧ t.pending ≤ s.pending ∧ t.refund ≤ s.refund := by
  cases h <;> simp_all [terminal,live,canPay,canFund] <;> grind

theorem stays_funded (h : Step s i o t m) (a : s.phase = active ∨ terminal s) :
    (t.phase = active ∨ terminal t) ∧ t.lender = s.lender := by
  cases h <;> simp_all [terminal,live,canPay,canFund,finish] <;> grind

theorem no_reset (h : Step s i o t m) (a : s.phase ≠ fresh) : t.phase ≠ fresh := by
  cases h <;> simp_all [finish]

theorem pending_valid (h : Step s i o t m)
    (a : s.pending ≠ 0 → s.phase = repaid ∧ s.terms.pa = usdc ∧ s.pending = s.terms.repayment) :
    t.pending ≠ 0 → t.phase = repaid ∧ t.terms.pa = usdc ∧ t.pending = t.terms.repayment := by
  cases h <;> simp_all [finish,canFund] <;> grind

-- Delta on either side of any partition of accounts, e.g. borrower vs all others.
def value (side : Place → Bool) (a : Asset) (k : Place) (x : Asset) (qty : Nat) : Int :=
  if x = a ∧ side k then qty else 0
def net (side : Place → Bool) (a : Asset) : List Move → Int
| [] => 0
| x::xs => value side a x.dst x.asset x.qty - value side a x.src x.asset x.qty + net side a xs

theorem conserved (m : List Move) (side : Place → Bool) (a : Asset) :
    net side a m + net (fun k => !(side k)) a m = 0 := by
  induction m with
  | nil => rfl
  | cons x xs ih =>
    cases h₁ : side x.src <;> cases h₂ : side x.dst <;> by_cases h : x.asset = a <;>
      simp [net,value,h₁,h₂,h] <;> omega

theorem net_append (a : Asset) (side : Place → Bool) (x y : List Move) :
    net side a (x ++ y) = net side a x + net side a y := by
  induction x with
  | nil => simp [net]
  | cons _ _ ih => simp [net,ih,Int.add_assoc]

-- Counts only contractual flows, excluding unsolicited deposits, sweeps and storage.
def contractual (o : Op) (m : List Move) := if o = .sweep ∨ o = .close then [] else m
def pendingSide (p : Place) := decide (p = pending)
def pledgeSide (p : Place) := decide (p = pledge)

theorem pledge_covered (h : Step s i o t m) (a : Asset) :
    (due t pledge a : Int) = due s pledge a + net pledgeSide a (contractual o m) := by
  cases h <;> simp_all [due,finish,contractual,net,value,pledgeSide,release,payment,canPay,canFund] <;>
    grind

theorem pending_covered (h : Step s i o t m)
    (a : s.pending ≠ 0 → s.phase = repaid) :
    (t.pending : Int) = s.pending + net pendingSide usdc (contractual o m) := by
  cases h <;> simp_all [finish,contractual,net,value,pendingSide,release,payment,canPay,canFund] <;> grind

inductive Trace : State → State → List Move → Prop where
| nil {s : State} : Trace s s []
| next {s t u : State} {i : Input} {o : Op} {ok : Bool} {x y : List Move} : Attempt s i o ok t x → Trace t u y → Trace s u (x ++ y)

theorem trace_immutable (h : Trace s t m) : t.terms = s.terms := by
  induction h with
  | nil => rfl
  | next a _ ih => cases a with
    | failure => exact ih
    | success _ b => exact ih.trans (immutable b)

theorem trace_terminal (h : Trace s t m) (z : terminal s) :
    t.phase = s.phase ∧ t.lender = s.lender ∧ t.pending ≤ s.pending ∧ t.refund ≤ s.refund := by
  induction h with
  | nil => simp
  | next a _ ih => cases a with
    | failure => exact ih z
    | success _ b =>
      obtain ⟨e,f,g,j⟩ := terminal_stable b z
      obtain ⟨w,x,y,k⟩ := ih (by unfold terminal live at *; rw [e]; exact z)
      exact ⟨w.trans e,x.trans f,Nat.le_trans y g,Nat.le_trans k j⟩

theorem trace_lender (h : Trace s t m) (z : s.phase = active ∨ terminal s) :
    t.lender = s.lender := by
  induction h with
  | nil => rfl
  | next a _ ih => cases a with
    | failure => exact ih z
    | success _ b => exact (ih (stays_funded b z).1).trans (stays_funded b z).2

theorem trace_no_reinit (h : Trace s t m) (z : s.phase ≠ fresh) : t.phase ≠ fresh := by
  induction h with
  | nil => exact z
  | next a _ ih => cases a with
    | failure => exact ih z
    | success _ b => exact ih (no_reset b z)

def committed (m : List Move) := m.filter (fun x => decide (x.dst ≠ recovery ∧ x.src ≠ tokenRent))
theorem filter_matches (h : Step s i o t m) : committed m = contractual o m := by
  cases h <;> simp [committed,contractual,release,payment]

def sound (s : State) :=
  s.pending ≠ 0 → s.phase = repaid ∧ s.terms.pa = usdc ∧ s.pending = s.terms.repayment

theorem trace_coverage (h : Trace s t m) (a : Asset) (z : sound s) :
    sound t ∧
    (due t pledge a : Int) = due s pledge a + net pledgeSide a (committed m) ∧
    (t.pending : Int) = s.pending + net pendingSide usdc (committed m) := by
  induction h with
  | nil => exact ⟨z,by simp [committed,net],by simp [committed,net]⟩
  | @next s i o ok v w x y step _ ih =>
    cases step with
    | failure => simpa using ih z
    | success _ b =>
      obtain ⟨vld,pc,pend⟩ := ih (pending_valid b z)
      have h₁ := pledge_covered b a
      have h₂ := pending_covered b (fun n => (z n).1)
      have eq : committed (x ++ y) = committed x ++ committed y := by simp [committed]
      rw [eq, filter_matches b, net_append, net_append]
      exact ⟨vld,by omega,by omega⟩

theorem trace_refund_consumed (h : Step s i .refund t m) {ys} (tail : Trace t u ys) :
    u.refund = 0 := by
  cases h with
  | refund a =>
    have hz := (trace_terminal tail a.1).2.2.2
    exact Nat.eq_zero_of_le_zero hz

theorem trace_delivery_consumed (h : Step s i .deliver t m) {ys} (tail : Trace t u ys) :
    u.pending = 0 := by
  cases h with
  | deliver a =>
    have z : terminal {s with pending := 0} := by simp [terminal,live,a.1]
    exact Nat.eq_zero_of_le_zero (trace_terminal tail z).2.2.1

theorem rent_bounds (h : Step s i o t m) (a : live s) (b : terminal t) :
    t.refund ≤ i.rentDrop ∧ t.refund ≤ s.paid := by
  cases h <;> simp_all [terminal,live,finish] <;> grind
end SoloLoan
