import SoloLoan
namespace SoloLoan
open Place Asset Phase
local instance (s : State) (i : Input) : Decidable (eligibleParty s i) := by unfold eligibleParty; infer_instance
local instance (s : State) (i : Input) : Decidable (canPay s i) := by unfold canPay; infer_instance
local instance (s : State) (i : Input) : Decidable (canFund s i) := by unfold canFund; infer_instance
local instance (s : State)  : Decidable (live s) := by unfold live; infer_instance
local instance (s : State)  : Decidable (terminal s) := by unfold terminal; infer_instance

def evaluate (s : State) (i : Input) : Op → Option (State × List Move)
| .create => if s.phase = fresh ∧ eligibleParty s i ∧ i.actor = s.terms.b ∧ i.sponsorSigned = true ∧
    i.now < s.terms.deadline ∧ s.terms.duration > 0 ∧ s.terms.only ≠ some s.terms.b ∧
    s.terms.principal > 0 ∧ s.terms.repayment > 0 ∧ s.terms.collateral > 0 ∧
    s.terms.principal + fee s.terms.principal ≤ maxAmount then
    some ({s with phase := posted, paid := i.rentCost, refund := 0, pending := 0, lender := 0, maturity := 0}, [⟨wallet s.terms.sponsor,rent,sol,i.rentCost⟩,⟨wallet s.terms.b,pledge,s.terms.ca,s.terms.collateral⟩]) else none
| .cancel => if s.phase = posted ∧ i.now < s.terms.deadline ∧ i.actor = s.terms.b ∧ i.signed = true then
    some ((finish s i cancelled), [release s s.terms.b]) else none
| .expire => if s.phase = posted ∧ i.now ≥ s.terms.deadline then
    some ((finish s i expired), [release s s.terms.b]) else none
| .fund => if canFund s i then
    some ({s with phase := active, lender := i.actor, maturity := i.now + s.terms.duration}, [⟨wallet i.actor,wallet s.terms.b,s.terms.pa,s.terms.principal⟩,
       ⟨wallet i.actor,revenue,s.terms.pa,fee s.terms.principal⟩]) else none
| .repay => if canPay s i ∧ i.wrongOwner = false then
    some ((finish s i repaid), [payment s i (wallet s.lender),release s s.terms.b]) else none
| .fallback => if canPay s i ∧ i.wrongOwner = true ∧ s.terms.pa = usdc then
    some ((finish s i repaid s.terms.repayment), [payment s i pending,release s s.terms.b]) else none
| .seize => if s.phase = active ∧ i.now ≥ s.maturity then
    some ((finish s i defaulted), [release s s.lender]) else none
| .sweep => if s.phase ≠ fresh ∧ i.balance > protectedQty s i ∧
    ((i.source = rent ∧ i.asset = sol) ∨ ((i.source = pledge ∨ i.source = pending) ∧ i.asset = usdc)) then
    some (s, [⟨i.source,recovery,i.asset,i.balance - protectedQty s i⟩]) else none
| .refund => if terminal s ∧ s.refund > 0 then
    some ({s with refund := 0}, [⟨rent,wallet s.terms.sponsor,sol,s.refund⟩]) else none
| .close => if s.phase ≠ fresh ∧ (i.source = pledge ∨ i.source = pending) ∧
    i.balance = 0 ∧ due s i.source usdc = 0 then
    some (s, [⟨tokenRent,wallet s.terms.sponsor,sol,min i.closeProceeds i.closeRent⟩,
      ⟨tokenRent,rent,sol,i.closeProceeds - min i.closeProceeds i.closeRent⟩]) else none
| .deliver => if s.phase = repaid ∧ s.pending > 0 ∧ i.wrongOwner = false ∧ i.frozen = false then
    some ({s with pending := 0}, [⟨pending,wallet s.lender,usdc,s.pending⟩]) else none

theorem evaluate_iff (s : State) (i : Input) (o : Op) (t : State) (m : List Move) :
    evaluate s i o = some (t,m) ↔ Step s i o t m := by
  constructor
  · intro h
    cases o <;> simp only [evaluate] at h <;> split at h <;>
      simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
      first | contradiction | (rcases h with ⟨rfl,rfl⟩; constructor; assumption)
  · intro h
    cases h <;> simp only [evaluate] <;> rw [ite_eq_left (by assumption)]

def attemptEval (s : State) (i : Input) (o : Op) (ok : Bool) :=
  if ok then evaluate s i o else none

theorem accept_iff (s : State) (i : Input) (o : Op) (ok : Bool) (t : State) (m : List Move) :
    attemptEval s i o ok = some (t,m) ↔ ok = true ∧ Step s i o t m := by
  cases ok <;> simp [attemptEval,evaluate_iff]

theorem reject_iff (s : State) (i : Input) (o : Op) (ok : Bool) :
    attemptEval s i o ok = none ↔ ok = false ∨ ¬ ∃ t m, Step s i o t m := by
  simp only [← evaluate_iff]
  unfold attemptEval
  cases ok <;> cases evaluate s i o <;> simp
  exact ⟨_,_,rfl⟩

theorem attempt_correct (s : State) (i : Input) (o : Op) (ok : Bool) :
    let r := (attemptEval s i o ok).getD (s, [])
    Attempt s i o ok r.1 r.2 := by
  cases h : attemptEval s i o ok with
  | none => exact .failure ((reject_iff ..).mp h)
  | some p =>
    obtain ⟨t,m⟩ := p
    have a := (accept_iff ..).mp h
    exact .success a.1 a.2
end SoloLoan

-- Line protocol used only by the local differential runner.
open SoloLoan
def placeId : Place → Nat
 | .wallet k => k
 | .pledge => 5
 | .pending => 6
 | .rent => 7
 | .revenue => 8
 | .recovery => 9
 | .tokenRent => 10

def phaseId : Phase → Nat
 | .fresh => 6
 | .posted => 0
 | .active => 1
 | .cancelled => 2
 | .expired => 3
 | .repaid => 4
 | .defaulted => 5

def assetId (a : Asset) := if a = .sol then 0 else 1

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut prev : Option State := none
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let fields := line.trimAscii.toString.splitOn " " |>.toArray
    let n := fun (k : Nat) => fields[k]!.toNat!
    let z := fun (k : Nat) => fields[k]!.toInt!
    let flag := fun k => n k == 1
    let asset := fun k => if flag k then Asset.usdc else Asset.sol
    if fields.size != 25 then throw (IO.userError "bad request")
    let terms : Terms := ⟨1,3,if flag 1 then some 2 else none,n 2,n 3,n 4,asset 5,asset 6,z 7,z 8⟩
    let s : State := if flag 0 then ⟨terms,.fresh,0,0,0,0,0⟩ else prev.getD ⟨terms,.fresh,0,0,0,0,0⟩
    let op := (#[Op.create,.cancel,.expire,.fund,.repay,.seize,.sweep,.refund,.close,.deliver,.fallback] : Array Op)[n 9]?.getD .create
    let source := if n 18 == 0 then Place.rent else if n 18 == 1 then Place.pledge else Place.pending
    let i : Input := ⟨z 10,n 11,flag 12,flag 13,true,flag 14,flag 15,flag 16,n 17,n 19,source,
      if n 18 == 0 then .sol else .usdc,n 20,n 21,n 22,n 23⟩
    let out := attemptEval s i op (flag 24)
    let (t, moves) := out.getD (s, [])
    prev := some t
    let q := t.terms
    let summary := [toString out.isSome.toNat, toString (phaseId t.phase),toString t.lender,
      toString t.maturity,toString t.pending,toString t.refund,toString t.paid,
      toString q.b,toString q.sponsor,toString (q.only.getD 0),toString q.principal,
      toString q.repayment,toString q.collateral,toString (assetId q.pa),toString (assetId q.ca),
      toString q.deadline,toString q.duration,toString moves.length]
    let legs := moves.flatMap fun x => [placeId x.src,placeId x.dst,assetId x.asset,x.qty].map toString
    stdout.putStrLn (String.intercalate " " (summary ++ legs))
    stdout.flush
