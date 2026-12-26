import Network
import PayOut
import Cancel
import Claim
import Refund
import Repay
import Accept
import Create
/-!
# Small networks, and one example of every call that succeeds

The addresses are `a 1 n` for persons, `a 200 n` for loans, `a 100 n` for the USDC account of `a _ n`. Loan 50 is repaid and not paid out, loan 51 is
an open offer. Everything that the theorems assume is true here, so they are not empty. Whole lives of loans are in `Lives.lean`.
-/
open Aeneas Aeneas.Std Result loan_core SoloLoan

namespace Code

/-! ## Accounts, one after the other -/

/-- An address. -/
def a (x y : U8) : Address := x :: y :: List.replicate 30 0#u8
@[simp] theorem a_len (x y : U8) : (a x y).length = 32 := by simp [a]
@[simp] theorem a_eq (x y x' y' : U8) : a x y = a x' y' ↔ x = x' ∧ y = y' := by simp [a]

/-- An empty network, and one more account in it. -/
def nothing : Ledger := ⟨fun _ => 0, fun _ => .wallet⟩
noncomputable def Ledger.put (l : Ledger) (k : Address) (x : Nat) (y : Account) : Ledger := ⟨set l.sol k x, set l.acc k y⟩
def Account.usdc' : Account → Nat | .usdc t => t.amount | _ => 0

/-- All lamports together are at most `x`, all USDC at most `y`. -/
def Ledger.Below (l : Ledger) (x y : Nat) : Prop := (∀ s : Finset Address, ∑ k ∈ s, l.sol k ≤ x) ∧ ∀ s : Finset Address, ∑ k ∈ s, l.usdc k ≤ y

theorem sum_set {m : Address → Nat} {b : Nat} (h : ∀ s : Finset Address, ∑ k ∈ s, m k ≤ b) (k : Address) (x : Nat) (s : Finset Address) :
    ∑ j ∈ s, set m k x j ≤ b + x := by
  classical
  refine le_trans (Finset.sum_le_sum (g := fun j => m j + if j = k then x else 0) fun j _ => ?_) ?_
  · simp only [set]; split <;> omega
  · rw [Finset.sum_add_distrib]
    refine Nat.add_le_add (h s) ?_
    rw [Finset.sum_ite_eq']; split <;> omega

theorem below_nothing : nothing.Below 0 0 := by constructor <;> intro s <;> simp [nothing, Ledger.usdc]
theorem Ledger.Below.put {l : Ledger} {x y : Nat} (h : l.Below x y) (k : Address) (x' : Nat) (z : Account) : (l.put k x' z).Below (x + x') (y + z.usdc') := by
  refine ⟨sum_set h.1 k x', ?_⟩
  have : (l.put k x' z).usdc = set l.usdc k z.usdc' := by
    funext j
    by_cases e : j = k
    · subst e; simp only [Ledger.usdc, Ledger.put, set_self]; rfl
    · simp only [Ledger.usdc, Ledger.put, set_ne _ _ e]
  rw [this]; exact sum_set h.2 k _
theorem Ledger.Below.fits {l : Ledger} {x y : Nat} (h : l.Below x y) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : l.Fits :=
  ⟨fun s => lt_of_le_of_lt (h.1 s) hx, fun s => lt_of_le_of_lt (h.2 s) hy⟩

theorem holds_nothing : Holds nothing := ⟨fun _ => by simp [nothing], fun _ _ h => by simp [nothing] at h, fun _ _ h => by simp [nothing] at h⟩
theorem Holds.put {l : Ledger} (h : Holds l) (k : Address) {x : Nat} (hx : x < 2 ^ 64) {y : Account}
    (hy : match y with | .usdc t => t.amount < 2 ^ 64 ∧ t.holder.length = 32 | .loan s => s.length < 2 ^ 32 | _ => True) : Holds (l.put k x y) := by
  refine ⟨fun j => ?_, fun j t e => ?_, fun j s e => ?_⟩ <;> by_cases g : j = k
  · subst g; simpa [Ledger.put] using hx
  · simp only [Ledger.put, set_ne _ _ g]; exact h.sol j
  · subst g; simp only [Ledger.put, set_self] at e; subst e; exact hy
  · simp only [Ledger.put, set_ne _ _ g] at e; exact h.usdc j t e
  · subst g; simp only [Ledger.put, set_self] at e; subst e; exact hy
  · simp only [Ledger.put, set_ne _ _ g] at e; exact h.loan j s e

/-! ## The calls -/

/-- A call with the accounts `ks`; only the fee payer `a 1 8` and the persons in `sig` sign. The loan with id 7 is `a 200 50`, every other is `a 200 51`. -/
def callOf (ks : List Address) (sig : List Address) : Call where
  count := ks.length
  keys i := ks.getD i (a 1#u8 0#u8)
  signed k := k ∈ a 1#u8 8#u8 :: sig
  ata k := 100#u8 :: k.tail
  derive _ id bump := if bump = 255 then some (if id = 7 then a 200#u8 50#u8 else a 200#u8 51#u8) else none
  canonical _ id := (if id = 7 then a 200#u8 50#u8 else a 200#u8 51#u8, 255)
  treasury := a 1#u8 9#u8
  known k := ∃ y : U8, y.val < 10 ∧ k = a 1#u8 y
  now := 1800000000
  rent := 1788720

@[simp] theorem ata_a (ks sig : List Address) (x y : U8) : (callOf ks sig).ata (a x y) = a 100#u8 y := rfl
theorem loans (ks sig : List Address) (k : Address) (h : (callOf ks sig).LoanAddress k) : k = a 200#u8 50#u8 ∨ k = a 200#u8 51#u8 := by
  obtain ⟨m, i, b, -, e⟩ := h
  simp only [callOf] at e; split at e
  · simp only [Option.some.injEq] at e; subst e; split <;> simp
  · simp at e

theorem sane {ks sig : List Address} (h1 : ks.length ≤ 100) (h2 : ∀ k ∈ ks, k.length = 32) (h3 : ∀ k ∈ sig, ∃ y : U8, y.val < 10 ∧ k = a 1#u8 y) : Sane (callOf ks sig) where
  count := usize_of _ (by simp only [callOf]; omega)
  keys i := by
    simp only [callOf, List.getD_eq_getElem?_getD]
    cases e : ks[i]? with
    | none => simp
    | some k => exact h2 k (List.mem_of_getElem? e)
  ata k h := by simp [callOf, h]
  canonical m id _ := by simp only [callOf]; refine ⟨by split <;> simp, ⟨255#u8, by simp⟩, by simp⟩
  treasury := by simp [callOf]
  now := ⟨1800000000#i64, by simp [callOf]⟩
  rent := ⟨1788720#u64, by simp [callOf]⟩
  signer_known k h := by
    simp only [callOf, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨8#u8, by decide, rfl⟩
    · exact h3 _ h
  treasury_known := ⟨9#u8, by decide, rfl⟩
  quiet k h := by
    have no : ∀ x y : U8, x ≠ 1#u8 → ¬ (callOf ks sig).signed (a x y) := by
      intro x y hx hs
      simp only [callOf, List.mem_cons, a_eq] at hs
      rcases hs with hs | hs
      · exact hx hs.1
      · obtain ⟨z, -, hz⟩ := h3 _ hs; exact hx ((a_eq _ _ _ _).mp hz).1
    rcases loans ks sig k h with rfl | rfl <;> exact ⟨no _ _ (by simp), no _ _ (by simp)⟩
  treasury_apart k h := by rcases loans ks sig k h with rfl | rfl <;> simp [callOf, a]

/-! ## Two loans -/

/-- 129 bytes, field by field as in the table of the design. -/
def stateOf (phase side kind : U8) (P C R T deadline ended : Nat) (borrower lender : Address) (id owed : Nat) (paid : U8) : List U8 :=
  phase :: side :: kind :: (toBytes 8 P ++ toBytes 8 C ++ toBytes 8 R ++ toBytes 4 T ++ toBytes 8 deadline ++ toBytes 8 ended ++ borrower ++ lender ++
    toBytes 8 id ++ 255#u8 :: (toBytes 8 owed ++ [paid]))

/-- Person 1 borrowed 2 SOL from person 2 against 500 USDC, and paid 2.1 SOL back. Nothing is paid out so far. -/
def repaid : List U8 := stateOf 3#u8 0#u8 0#u8 2000000000 500000000 2100000000 604800 1800500000 1799900000 (a 1#u8 1#u8) (a 1#u8 2#u8) 7 2100000000 0#u8
/-- Person 3 offers 100 USDC for 1 SOL. -/
def offered : List U8 := stateOf 1#u8 1#u8 1#u8 100000000 1000000000 105000000 604800 0 0 (a 1#u8 3#u8) (a 1#u8 3#u8) 8 0 0#u8

/-- The USDC account of `k`. -/
def tokens (k : Address) (x : Nat) : Account := .usdc ⟨k, x, false, none, k⟩

noncomputable def small : Ledger :=
  ((((((nothing.put (a 200#u8 50#u8) 2101788720 (.loan repaid)).put (a 100#u8 50#u8) 2039280 (tokens (a 200#u8 50#u8) 500000000)).put (a 200#u8 51#u8) 1788720 (.loan offered)).put
    (a 100#u8 51#u8) 2039280 (tokens (a 200#u8 51#u8) 101000000)).put (a 100#u8 1#u8) 2039280 (tokens (a 1#u8 1#u8) 5)).put (a 1#u8 1#u8) 1000000000 .wallet)

theorem small_holds : Holds small := by
  refine ((((((holds_nothing.put _ ?_ ?_).put _ ?_ ?_).put _ ?_ ?_).put _ ?_ ?_).put _ ?_ ?_).put _ ?_ ?_) <;> simp [tokens, repaid, offered, stateOf]

noncomputable def start : Machine := ⟨small, true, small_holds⟩

theorem small_possible (ks sig : List Address) : Possible (callOf ks sig) small where
  fits := by
    refine Ledger.Below.fits ((((((below_nothing.put _ _ _).put _ _ _).put _ _ _).put _ _ _).put _ _ _).put _ _ _) ?_ ?_ <;> simp [tokens, Account.usdc']
  kind k h := by rcases loans ks sig k h with rfl | rfl <;> simp [small, Ledger.put, set]
  own k t h e := by
    rcases loans ks sig k h with rfl | rfl <;> simp [small, Ledger.put, set, tokens] at e <;> subst e <;> simp

theorem repaid_at : small.acc (a 200#u8 50#u8) = .loan repaid := by simp [small, Ledger.put, set]

theorem persons (ks sig : List Address) (y : U8) (hy : y.val < 10) : Person (callOf ks sig) (a 1#u8 y) := by
  refine ⟨⟨y, hy, rfl⟩, ?_⟩; intro K hK; rcases loans ks sig K hK with rfl | rfl <;> simp

/-- `Stored` for a concrete loan, field by field. -/
macro "stored" s:ident b:term:max l:term:max i:num : tactic => `(tactic| (
  refine ⟨by simp [$s:ident, stateOf], by decide, by decide, by decide, by decide, ?_, ⟨a 1#u8 1#u8, $i, 255, ⟨1#u8, by decide, rfl⟩, by simp [callOf]⟩, ?_, ?_, by decide⟩
  · have h1 : number $s 119 1 = 255 := by decide
    have h2 : number $s 111 8 = $i := by decide
    simp only [Call.Signs, h1, h2, callOf]; simp
  · have : bytes $s 47 32 = $b := by decide
    rw [this]; exact persons _ _ _ (by decide)
  · have : bytes $s 79 32 = $l := by decide
    rw [this]; exact persons _ _ _ (by decide)))
theorem repaid_stored (ks sig : List Address) : Stored (callOf ks sig) (a 200#u8 50#u8) repaid := by stored repaid (a 1#u8 1#u8) (a 1#u8 2#u8) 7

def payOutData (coin : U8) : Slice U8 := (Array.make 2#usize [5#u8, coin]).to_slice

/-- **A payout of SOL succeeds**: the lender gets his 2.1 SOL. Only the fee payer signs. -/
theorem example_sol : ∃ S h', actions.run (machine (callOf [a 200#u8 50#u8, a 1#u8 2#u8] []) S) start (payOutData 0#u8) = ok (.Ok (), h') := by
  have S : Sane (callOf [a 200#u8 50#u8, a 1#u8 2#u8] []) := sane (by simp) (by simp) (by simp)
  have o : (read repaid).solOwed = 2100000000 := by decide
  refine ⟨S, pay_out_sol_works (who := 0) (machine_solana _ S) (machine_live _ S) (small_possible _ _) repaid_at (repaid_stored _ _) (by decide) ?_ rfl
    (.inr (by decide))⟩
  have f : (read repaid).phase.final = true := by decide
  have e : (view (callOf [a 200#u8 50#u8, a 1#u8 2#u8] []) small (a 200#u8 50#u8)).loan = some (read repaid) := by simp only [view, repaid_at]
  have x : (view (callOf [a 200#u8 50#u8, a 1#u8 2#u8] []) small (a 200#u8 50#u8)).sol = 2101788720 := by simp [view, small, Ledger.put, set]
  show (step _ (view (callOf [a 200#u8 50#u8, a 1#u8 2#u8] []) small (a 200#u8 50#u8)) _ _).isSome
  simp [step, rule, e, Loan.act, f, World.moves, World.move, o, World.debit, World.credit, x]

/-- **A payout of USDC succeeds**: the borrower gets his 500 USDC back, U is closed. -/
theorem example_usdc : ∃ S h', actions.run (machine (callOf [a 200#u8 50#u8, a 100#u8 1#u8, a 100#u8 50#u8, a 1#u8 0#u8] []) S) start (payOutData 1#u8) = ok (.Ok (), h') := by
  have S : Sane (callOf [a 200#u8 50#u8, a 100#u8 1#u8, a 100#u8 50#u8, a 1#u8 0#u8] []) := sane (by simp) (by simp) (by simp)
  have r : addr ((read repaid).receiver .usdc) = a 1#u8 1#u8 := by decide
  refine ⟨S, pay_out_usdc_works (who := 0) (machine_solana _ S) (machine_live _ S) (small_possible _ _) rfl repaid_at (repaid_stored _ _) (by decide) ?_ rfl rfl
    (.inr (by rw [r]; rfl))⟩
  have f : (read repaid).phase.final = true := by decide
  have e : (view (callOf [a 200#u8 50#u8, a 100#u8 1#u8, a 100#u8 50#u8, a 1#u8 0#u8] []) small (a 200#u8 50#u8)).loan = some (read repaid) := by simp only [view, repaid_at]
  have x : (view (callOf [a 200#u8 50#u8, a 100#u8 1#u8, a 100#u8 50#u8, a 1#u8 0#u8] []) small (a 200#u8 50#u8)).u = some ⟨500000000, 2039280⟩ := by
    simp [view, small, Ledger.put, set, tokens]
  have y : (view (callOf [a 200#u8 50#u8, a 100#u8 1#u8, a 100#u8 50#u8, a 1#u8 0#u8] []) small (a 200#u8 50#u8)).frozen = false := by
    simp [view, small, Ledger.put, set, tokens]
  have z : (view (callOf [a 200#u8 50#u8, a 100#u8 1#u8, a 100#u8 50#u8, a 1#u8 0#u8] []) small (a 200#u8 50#u8)).works ((read repaid).receiver .usdc) = true := by
    simp [view, r, small, Ledger.put, set, tokens]
  show (step _ (view (callOf [a 200#u8 50#u8, a 100#u8 1#u8, a 100#u8 50#u8, a 1#u8 0#u8] []) small (a 200#u8 50#u8)) _ _).isSome
  simp [step, rule, e, Loan.act, f, World.moves, World.move, World.debit, World.credit, x, y, z]

/-! ## Cancel, claim, refund, repay -/

/-- Person 1 borrowed 2 SOL from person 2 against 500 USDC; the deadline has just passed. -/
def running : List U8 := stateOf 2#u8 0#u8 0#u8 2000000000 500000000 2100000000 604800 1799999999 0 (a 1#u8 1#u8) (a 1#u8 2#u8) 7 0 0#u8
/-- A repaid loan of the same two after both payouts. -/
def settled : List U8 := stateOf 3#u8 0#u8 0#u8 2000000000 500000000 2100000000 604800 1800500000 1799900000 (a 1#u8 1#u8) (a 1#u8 2#u8) 8 0 1#u8

noncomputable def later : Ledger :=
  ((((nothing.put (a 200#u8 50#u8) 1788720 (.loan running)).put (a 100#u8 50#u8) 2039280 (tokens (a 200#u8 50#u8) 500000000)).put (a 200#u8 51#u8) 3828000 (.loan settled)).put
    (a 1#u8 1#u8) 3000000000 .wallet)
theorem later_holds : Holds later := by
  refine ((((holds_nothing.put _ ?_ ?_).put _ ?_ ?_).put _ ?_ ?_).put _ ?_ ?_) <;> simp [tokens, running, settled, stateOf]
noncomputable def start2 : Machine := ⟨later, true, later_holds⟩
theorem later_possible (ks sig : List Address) : Possible (callOf ks sig) later where
  fits := by
    refine Ledger.Below.fits ((((below_nothing.put _ _ _).put _ _ _).put _ _ _).put _ _ _) ?_ ?_ <;> simp [tokens, Account.usdc']
  kind k h := by rcases loans ks sig k h with rfl | rfl <;> simp [later, Ledger.put, set]
  own k t h e := by
    rcases loans ks sig k h with rfl | rfl
    · simp [later, Ledger.put, set, tokens] at e; subst e; simp
    · simp [later, Ledger.put, set, nothing] at e

theorem running_at : later.acc (a 200#u8 50#u8) = .loan running := by simp [later, Ledger.put, set]
theorem settled_at : later.acc (a 200#u8 51#u8) = .loan settled := by simp [later, Ledger.put, set]
theorem offered_at : small.acc (a 200#u8 51#u8) = .loan offered := by simp [small, Ledger.put, set]

theorem running_stored (ks sig : List Address) : Stored (callOf ks sig) (a 200#u8 50#u8) running := by stored running (a 1#u8 1#u8) (a 1#u8 2#u8) 7
theorem settled_stored (ks sig : List Address) : Stored (callOf ks sig) (a 200#u8 51#u8) settled := by stored settled (a 1#u8 1#u8) (a 1#u8 2#u8) 8
theorem offered_stored (ks sig : List Address) : Stored (callOf ks sig) (a 200#u8 51#u8) offered := by stored offered (a 1#u8 3#u8) (a 1#u8 3#u8) 8

def one (x : U8) : Slice U8 := (Array.make 1#usize [x]).to_slice

/-- Person 3 takes his offer back. -/
theorem example_cancel : ∃ S h', actions.run (machine (callOf [a 1#u8 3#u8, a 200#u8 51#u8] [a 1#u8 3#u8]) S) start (one 1#u8) = ok (.Ok (), h') := by
  have S : Sane (callOf [a 1#u8 3#u8, a 200#u8 51#u8] [a 1#u8 3#u8]) := sane (by simp) (by simp) (by simp)
  refine ⟨S, cancel_works (machine_solana _ S) (machine_live _ S) (small_possible _ _) offered_at (offered_stored _ _) (by decide) ?_ rfl (by simp [callOf])⟩
  have f : (read offered).phase = .opened ∧ le (a 1#u8 3#u8) = (read offered).maker := by decide
  have e : (view (callOf [a 1#u8 3#u8, a 200#u8 51#u8] [a 1#u8 3#u8]) small (a 200#u8 51#u8)).loan = some (read offered) := by simp only [view, offered_at]
  show (step _ (view (callOf [a 1#u8 3#u8, a 200#u8 51#u8] [a 1#u8 3#u8]) small (a 200#u8 51#u8)) (le (a 1#u8 3#u8)) _).isSome
  simp [step, rule, e, Loan.act, f.1, f.2, World.moves]

/-- Person 2 claims after the deadline. -/
theorem example_claim : ∃ S h', actions.run (machine (callOf [a 1#u8 2#u8, a 200#u8 50#u8] [a 1#u8 2#u8]) S) start2 (one 4#u8) = ok (.Ok (), h') := by
  have S : Sane (callOf [a 1#u8 2#u8, a 200#u8 50#u8] [a 1#u8 2#u8]) := sane (by simp) (by simp) (by simp)
  refine ⟨S, claim_works (machine_solana _ S) (machine_live _ S) (later_possible _ _) running_at (running_stored _ _) (by decide) ?_ rfl (by simp [callOf])⟩
  have f : (read running).phase = .active ∧ le (a 1#u8 2#u8) = (read running).lender ∧ (read running).deadline ≤ 1800000000 := by decide
  have e : (view (callOf [a 1#u8 2#u8, a 200#u8 50#u8] [a 1#u8 2#u8]) later (a 200#u8 50#u8)).loan = some (read running) := by simp only [view, running_at]
  have t : (view (callOf [a 1#u8 2#u8, a 200#u8 50#u8] [a 1#u8 2#u8]) later (a 200#u8 50#u8)).now = 1800000000 := rfl
  show (step _ (view (callOf [a 1#u8 2#u8, a 200#u8 50#u8] [a 1#u8 2#u8]) later (a 200#u8 50#u8)) (le (a 1#u8 2#u8)) _).isSome
  simp [step, rule, e, t, Loan.act, f.1, f.2.1, f.2.2, World.moves]

/-- The deposit of U and the rent surplus go back to person 1. Nobody but the fee payer signs. -/
theorem example_refund : ∃ S h', actions.run (machine (callOf [a 200#u8 51#u8, a 1#u8 1#u8] []) S) start2 (one 6#u8) = ok (.Ok (), h') := by
  have S : Sane (callOf [a 200#u8 51#u8, a 1#u8 1#u8] []) := sane (by simp) (by simp) (by simp)
  refine ⟨S, refund_works (who := 0) (machine_solana _ S) (machine_live _ S) (later_possible _ _) settled_at (settled_stored _ _) (by decide) ?_ rfl (.inr (by decide))⟩
  have f : (read settled).phase.final = true ∧ (read settled).solOwed = 0 ∧ (read settled).usdcPaid = true := by decide
  have e : (view (callOf [a 200#u8 51#u8, a 1#u8 1#u8] []) later (a 200#u8 51#u8)).loan = some (read settled) := by simp only [view, settled_at]
  show (step _ (view (callOf [a 200#u8 51#u8, a 1#u8 1#u8] []) later (a 200#u8 51#u8)) _ _).isSome
  have x : (view (callOf [a 200#u8 51#u8, a 1#u8 1#u8] []) later (a 200#u8 51#u8)).sol = 3828000 := by simp [view, later, Ledger.put, set]
  have y : (view (callOf [a 200#u8 51#u8, a 1#u8 1#u8] []) later (a 200#u8 51#u8)).rent = 1788720 := rfl
  simp [step, rule, e, x, y, Loan.act, f.1, f.2.1, f.2.2, World.moves, World.move, World.debit, World.credit]

/-- The call data of a repayment: the terms and the borrower as stored. -/
def repayData : Slice U8 := (Array.make 63#usize (3#u8 :: (bytes running 1 30 ++ bytes running 47 32)) (by decide)).to_slice

/-- Person 1 pays 2.1 SOL back. -/
theorem example_repay : ∃ S h', actions.run (machine (callOf [a 1#u8 1#u8, a 200#u8 50#u8, a 100#u8 50#u8, a 1#u8 0#u8, a 1#u8 0#u8, a 1#u8 0#u8] [a 1#u8 1#u8]) S) start2 repayData =
    ok (.Ok (), h') := by
  have S : Sane (callOf [a 1#u8 1#u8, a 200#u8 50#u8, a 100#u8 50#u8, a 1#u8 0#u8, a 1#u8 0#u8, a 1#u8 0#u8] [a 1#u8 1#u8]) := sane (by simp) (by simp) (by simp)
  have R : (read running).terms.R = 2100000000 ∧ (read running).terms.lent = .sol := by decide
  refine ⟨S, repay_works (t := (read running).terms) (b := (read running).borrower) (machine_solana _ S) (machine_live _ S) (later_possible _ _) rfl running_at (running_stored _ _)
    (by decide) ?_ rfl (by simp [callOf]) rfl ?_⟩
  · have f : (read running).phase = .active := by decide
    have e : (view (callOf [a 1#u8 1#u8, a 200#u8 50#u8, a 100#u8 50#u8, a 1#u8 0#u8, a 1#u8 0#u8, a 1#u8 0#u8] [a 1#u8 1#u8]) later (a 200#u8 50#u8)).loan = some (read running) := by
      simp only [view, running_at]
    show (step _ (view (callOf [a 1#u8 1#u8, a 200#u8 50#u8, a 100#u8 50#u8, a 1#u8 0#u8, a 1#u8 0#u8, a 1#u8 0#u8] [a 1#u8 1#u8]) later (a 200#u8 50#u8)) _ _).isSome
    simp [step, rule, e, Loan.act, f, World.moves, World.move, R.1, R.2, World.debit, World.credit]
  · refine .inr ?_; rw [R.1, R.2]
    show later.acc (a 1#u8 1#u8) = _ ∧ _ ∧ _ ≤ later.sol (a 1#u8 1#u8)
    refine ⟨by simp [later, Ledger.put, set], by simp [callOf], by simp [later, Ledger.put, set]⟩

/-! ## Create -/

/-- Address 51 is unused, but somebody sent 5 lamports there; its USDC account exists. Person 3 has 5 SOL and 200 USDC. -/
noncomputable def unused : Ledger :=
  ((((nothing.put (a 200#u8 51#u8) 5 .wallet).put (a 100#u8 51#u8) 2039280 (tokens (a 200#u8 51#u8) 0)).put (a 1#u8 3#u8) 5000000000 .wallet).put
    (a 100#u8 3#u8) 2039280 (tokens (a 1#u8 3#u8) 200000000))
theorem unused_holds : Holds unused := by
  refine ((((holds_nothing.put _ ?_ ?_).put _ ?_ ?_).put _ ?_ ?_).put _ ?_ ?_) <;> simp [tokens]
theorem unused_possible (ks sig : List Address) : Possible (callOf ks sig) unused where
  fits := by
    refine Ledger.Below.fits ((((below_nothing.put _ _ _).put _ _ _).put _ _ _).put _ _ _) ?_ ?_ <;> simp [tokens, Account.usdc']
  kind k h := by rcases loans ks sig k h with rfl | rfl <;> simp [unused, nothing, Ledger.put, set]
  own k t h e := by
    rcases loans ks sig k h with rfl | rfl <;> simp [unused, nothing, Ledger.put, set, tokens] at e
    subst e; simp

/-- Call data of an offer with id 8: 100 USDC against 1 SOL. -/
def offerBytes (side : U8) : List U8 := 0#u8 :: (toBytes 8 8 ++ side :: 1#u8 :: (toBytes 8 100000000 ++ toBytes 8 1000000000 ++ toBytes 8 105000000 ++ toBytes 4 604800))
def offerData (side : U8) : Slice U8 := (Array.make 39#usize (offerBytes side) (by simp [offerBytes])).to_slice
theorem offerData_val (side : U8) : (offerData side).val = offerBytes side := by simp [offerData, Array.to_slice, Array.make]

noncomputable def offerCall : Call := callOf [a 1#u8 3#u8, a 200#u8 51#u8, a 100#u8 51#u8, a 100#u8 3#u8, a 1#u8 0#u8, a 1#u8 0#u8] [a 1#u8 3#u8]

/-- Person 3 offers 100 USDC for 1 SOL, or asks for them. -/
theorem example_create (side : U8) (h : side = 0#u8 ∨ side = 1#u8) :
    ∃ S h', actions.run (machine offerCall S) ⟨unused, true, unused_holds⟩ (offerData side) = ok (.Ok (), h') := by
  have S : Sane offerCall := sane (by simp) (by simp) (by simp)
  have hd : said offerCall (offerData side).val = some (.create 8 255 ⟨sideOf side.val, .usdc, 100000000, 1000000000, 105000000, 604800⟩) := by
    rw [offerData_val]; rcases h with rfl | rfl <;> decide
  have x : (view offerCall unused (a 200#u8 51#u8)).loan = none := by simp [view, unused, nothing, Ledger.put, set]
  have x2 : (view offerCall unused (a 200#u8 51#u8)).u = some ⟨0, 2039280⟩ := by simp [view, offerCall, unused, nothing, Ledger.put, set, tokens]
  have x3 : (view offerCall unused (a 200#u8 51#u8)).frozen = false := by simp [view, offerCall, unused, nothing, Ledger.put, set, tokens]
  have x4 : (view offerCall unused (a 200#u8 51#u8)).rent = 1788720 := rfl
  have x5 : (view offerCall unused (a 200#u8 51#u8)).sol = 5 := by simp [view, unused, nothing, Ledger.put, set]
  refine ⟨S, create_works (machine_solana _ S) (machine_live _ S) (unused_possible _ _) rfl hd rfl ?_ ?_ rfl ?_ rfl ?_ ?_ ?_⟩
  · simp [offerCall, callOf, unused, nothing, Ledger.put, set]
  · show (step _ (view offerCall unused (a 200#u8 51#u8)) _ _).isSome
    rcases h with rfl | rfl <;>
      simp [step, rule, x, x2, x3, x4, x5, World.moves, World.move, World.debit, World.credit, sideOf, Terms.coinOf, Terms.stake, Coin.other, SoloLoan.fee]
  · simp [offerCall, callOf]
  · simp [offerCall, callOf, unused, nothing, Ledger.put, set]
  · rcases h with rfl | rfl <;> simp [offerCall, callOf, unused, nothing, Ledger.put, set, sideOf, Terms.coinOf, Terms.stake, Coin.other]
  · intro g
    refine .inr ⟨?_, ⟨a 1#u8 3#u8, 200000000, false, none, a 1#u8 3#u8⟩, ?_, rfl, ?_, ?_, ?_⟩
    · simp [offerCall, callOf, unused, nothing, Ledger.put, set]
    · simp [offerCall, callOf, unused, nothing, Ledger.put, set, tokens]
    · simp [offerCall, callOf]
    · simp [Token.mayTake, offerCall, callOf]
    · rcases h with rfl | rfl <;> simp [sideOf, Terms.coinOf, Terms.stake, Coin.other, SoloLoan.fee] at g ⊢

/-! ## Accept -/

/-- The small network, and a USDC account of the treasury `a 1 9`. -/
noncomputable def small2 : Ledger := small.put (a 100#u8 9#u8) 2039280 (tokens (a 1#u8 9#u8) 0)
theorem small2_holds : Holds small2 := by refine small_holds.put _ ?_ ?_ <;> simp [tokens]
noncomputable def start3 : Machine := ⟨small2, true, small2_holds⟩
theorem small2_possible (ks sig : List Address) : Possible (callOf ks sig) small2 where
  fits := by
    refine Ledger.Below.fits (((((((below_nothing.put _ _ _).put _ _ _).put _ _ _).put _ _ _).put _ _ _).put _ _ _).put _ _ _) ?_ ?_ <;> simp [tokens, Account.usdc']
  kind k h := by rcases loans ks sig k h with rfl | rfl <;> simp [small2, small, Ledger.put, set]
  own k t h e := by
    rcases loans ks sig k h with rfl | rfl <;> simp [small2, small, Ledger.put, set, tokens] at e <;> subst e <;> simp

theorem offered_at2 : small2.acc (a 200#u8 51#u8) = .loan offered := by simp [small2, small, Ledger.put, set]
def acceptData : Slice U8 := (Array.make 31#usize [2#u8, 1#u8, 1#u8, 0#u8, 225#u8, 245#u8, 5#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 202#u8, 154#u8, 59#u8, 0#u8, 0#u8, 0#u8, 0#u8, 64#u8, 44#u8, 66#u8, 6#u8, 0#u8, 0#u8, 0#u8, 0#u8, 128#u8, 58#u8, 9#u8, 0#u8]).to_slice
/-- 0 taker (person 1), 1 L, 2 U, 3 his USDC account, 4 the same (he is the borrower), 5 treasury, 6 System, 7 Token. -/
def acceptKeys : List Address := [a 1#u8 1#u8, a 200#u8 51#u8, a 100#u8 51#u8, a 100#u8 1#u8, a 100#u8 1#u8, a 100#u8 9#u8, a 1#u8 0#u8, a 1#u8 0#u8]

/-- **An accept succeeds**: person 1 brings 1 SOL and gets 100 USDC, the treasury gets 1 USDC. -/
theorem example_accept : ∃ S h', actions.run (machine (callOf acceptKeys [a 1#u8 1#u8]) S) start3 acceptData = ok (.Ok (), h') := by
  have S : Sane (callOf acceptKeys [a 1#u8 1#u8]) := sane (by simp [acceptKeys]) (by simp [acceptKeys]) (by simp)
  have t1 : terms offered 1 = ⟨.lender, .usdc, 100000000, 1000000000, 105000000, 604800⟩ := by decide
  have t2 : terms acceptData.val 1 = ⟨.lender, .usdc, 100000000, 1000000000, 105000000, 604800⟩ := by decide
  have sd : said (callOf acceptKeys [a 1#u8 1#u8]) acceptData.val = some (.accept ⟨.lender, .usdc, 100000000, 1000000000, 105000000, 604800⟩) := by
    rw [← t2]; decide
  have sg : (callOf acceptKeys [a 1#u8 1#u8]).signed (a 1#u8 1#u8) := by simp [callOf]
  refine ⟨S, accept_works (s := offered) (machine_solana _ S) (machine_live _ S) (small2_possible _ _) rfl offered_at2 (offered_stored _ _) sd ?_ rfl sg rfl
    (.inr ⟨by simp [acceptKeys, callOf, start3, small2, small, Ledger.put, set], sg,
      by simp [acceptKeys, callOf, start3, small2, small, Ledger.put, set, Terms.stake, Side.other]⟩) (.inr rfl) (.inr rfl)⟩
  set C := callOf acceptKeys [a 1#u8 1#u8] with hC
  have k0 : C.keys 0 = a 1#u8 1#u8 := rfl
  have tr : C.treasury = a 1#u8 9#u8 := rfl
  have k1 : C.keys 1 = a 200#u8 51#u8 := rfl
  have now : C.now = 1800000000 := rfl
  have ph : (read offered).phase = .opened := by decide
  have tt : (read offered).terms = ⟨.lender, .usdc, 100000000, 1000000000, 105000000, 604800⟩ := t1
  have e : (view C small2 (a 200#u8 51#u8)).loan = some (read offered) := by simp only [view, offered_at2]
  have n : (view C small2 (a 200#u8 51#u8)).now = 1800000000 := rfl
  have x : (view C small2 (a 200#u8 51#u8)).u = some ⟨101000000, 2039280⟩ := by
    simp [view, hC, small2, small, Ledger.put, set, tokens]
  have y : (view C small2 (a 200#u8 51#u8)).frozen = false := by simp [view, hC, small2, small, Ledger.put, set, tokens]
  have z1 : (view C small2 (a 200#u8 51#u8)).works (le (a 1#u8 1#u8)) = true := by
    simp [view, addr_le, hC, small2, small, Ledger.put, set, tokens]
  have z2 : (view C small2 (a 200#u8 51#u8)).works (le (a 1#u8 9#u8)) = true := by
    simp [view, addr_le, hC, small2, small, Ledger.put, set, tokens]
  rw [k0, k1, tr]
  show (step _ (view C small2 (a 200#u8 51#u8)) _ _).isSome
  simp [step, rule, e, Loan.act, ph, tt, n, World.moves, World.move, World.debit, World.credit, x, y, z1, z2, Terms.coinOf, Terms.stake, Side.other, Coin.other, fee]

end Code
