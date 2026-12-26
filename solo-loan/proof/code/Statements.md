# The theorems of each action, and how they are proved

For whoever changes a proof. All of this is proved; what it adds up to is in [README.md](README.md). `PayOut.lean` is the best file to read first.

Every action has four theorems.

* **(S)** If the call succeeds, it was exactly one step of the specification on the real balances. `Did` (View.lean) says it all: the step, every other
  account as before, every other loan untouched, the loan is still a proper one.
* **(C)** If the specification allows the step and the caller did his part, the call succeeds. "His part" is listed: the accounts, the signature, the money.
* **(K)** The network keeps the result (rent rule).
* **(Z)** An account of this program that no `create` made, for example one full of zeros, is refused.

The assumptions are in Solana.lean: `N` what the methods of `lib.rs` do, `V` when they succeed, `P` what is true of the accounts at any time. `Network.lean` proves
that they hold together for every sensible call; `Examples.lean` runs each action once.

All start with

```lean
import Step
open Aeneas Aeneas.Std Result loan_core SoloLoan
namespace Code
variable {H : Type} {J : actions.Host H} {c : Call} {w : H → Ledger} {early : H → Prop}
  {h h' : H} {d : Slice U8} {s : List U8} {least : Address → Nat}
```

## `Cancel.lean`: cancel and claim

Accounts: 0 signer, 1 loan. Call data `[1]` and `[4]`.

```lean
/-- **(S)** Only the maker can do it, while the offer is open. No money moves. -/
theorem cancel (N : Solana J c w) (P : Possible c (w h)) (S : Sound c (w h) (c.keys 1)) (hd : said c d.val = some .cancel)
    (e : actions.run J h d = ok (.Ok (), h')) :
    c.count = 2 ∧ c.signed (c.keys 0) ∧ ∀ source, Did c (w h) (w h') (c.keys 1) source (c.keys 0) .cancel

/-- **(C)** Two accounts and one signature are enough. -/
theorem cancel_works (N : Solana J c w) (V : Live J c w early) (P : Possible c (w h)) (hs : (w h).acc (c.keys 1) = .loan s) (S : Stored c (c.keys 1) s)
    (hd : said c d.val = some .cancel) (spec : (step (le c.treasury) (view c (w h) (c.keys 1)) (le (c.keys 0)) .cancel).isSome)
    (hc : c.count = 2) (sg : c.signed (c.keys 0)) : ∃ h', actions.run J h d = ok (.Ok (), h')

/-- **(K)** No lamports move, so the network has nothing to refuse. -/
theorem cancel_kept (N : Solana J c w) (P : Possible c (w h)) (S : Sound c (w h) (c.keys 1)) (hd : said c d.val = some .cancel)
    (e : actions.run J h d = ok (.Ok (), h')) : RentRule least (w h) (w h')

/-- **(Z)** -/
theorem cancel_phase (N : Solana J c w) (hd : said c d.val = some .cancel) (e : actions.run J h d = ok (.Ok (), h')) :
    ∃ s, (w h).acc (c.keys 1) = .loan s ∧ s.length = 129 ∧ number s 0 1 = 1

/-- **(S)** Only the lender can do it, after the deadline of an active loan. No money moves. -/
theorem claim (N : Solana J c w) (P : Possible c (w h)) (S : Sound c (w h) (c.keys 1)) (hd : said c d.val = some .claim)
    (e : actions.run J h d = ok (.Ok (), h')) :
    c.count = 2 ∧ c.signed (c.keys 0) ∧ ∀ source, Did c (w h) (w h') (c.keys 1) source (c.keys 0) .claim

/-- **(C)** Two accounts and one signature are enough. -/
theorem claim_works (N : Solana J c w) (V : Live J c w early) (P : Possible c (w h)) (hs : (w h).acc (c.keys 1) = .loan s) (S : Stored c (c.keys 1) s)
    (hd : said c d.val = some .claim) (spec : (step (le c.treasury) (view c (w h) (c.keys 1)) (le (c.keys 0)) .claim).isSome)
    (hc : c.count = 2) (sg : c.signed (c.keys 0)) : ∃ h', actions.run J h d = ok (.Ok (), h')

/-- **(K)** No lamports move, so the network has nothing to refuse. -/
theorem claim_kept (N : Solana J c w) (P : Possible c (w h)) (S : Sound c (w h) (c.keys 1)) (hd : said c d.val = some .claim)
    (e : actions.run J h d = ok (.Ok (), h')) : RentRule least (w h) (w h')

/-- **(Z)** -/
theorem claim_phase (N : Solana J c w) (hd : said c d.val = some .claim) (e : actions.run J h d = ok (.Ok (), h')) :
    ∃ s, (w h).acc (c.keys 1) = .loan s ∧ s.length = 129 ∧ number s 0 1 = 2
```

## `Refund.lean`

Accounts: 0 loan, 1 maker. Call data `[6]`. No data are written; use `write_same` before `Moved.did`.

```lean
/-- **(S)** What L holds above the rent minimum went to the maker. Anybody may send it. -/
theorem refund (N : Solana J c w) (P : Possible c (w h)) (S : Sound c (w h) (c.keys 0)) (hd : said c d.val = some .refund)
    (e : actions.run J h d = ok (.Ok (), h')) : c.count = 2 ∧ ∀ source who, Did c (w h) (w h') (c.keys 0) source who .refund

/-- **(C)** -/
theorem refund_works (N : Solana J c w) (V : Live J c w early) {who : Key} (P : Possible c (w h)) (hs : (w h).acc (c.keys 0) = .loan s)
    (S : Stored c (c.keys 0) s) (hd : said c d.val = some .refund)
    (spec : (step (le c.treasury) (view c (w h) (c.keys 0)) who .refund).isSome) (hc : c.count = 2)
    (hk : (w h).sol (c.keys 0) ≤ c.rent ∨ c.keys 1 = addr (read s).maker) : ∃ h', actions.run J h d = ok (.Ok (), h')

/-- **(K)** L keeps the minimum; the maker ends with the minimum of a wallet, or gets nothing. -/
theorem refund_kept (N : Solana J c w) (P : Possible c (w h)) (hs : (w h).acc (c.keys 0) = .loan s) (S : Stored c (c.keys 0) s)
    (hd : said c d.val = some .refund) (e : actions.run J h d = ok (.Ok (), h')) (hL : least (c.keys 0) ≤ c.rent)
    (hk : (w h).sol (c.keys 0) ≤ c.rent ∨ least (addr (read s).maker) ≤ (w h).sol (addr (read s).maker) + ((w h).sol (c.keys 0) - c.rent)) :
    RentRule least (w h) (w h')

/-- **(Z)** -/
theorem refund_ended (N : Solana J c w) (hd : said c d.val = some .refund) (e : actions.run J h d = ok (.Ok (), h')) :
    ∃ s, (w h).acc (c.keys 0) = .loan s ∧ s.length = 129 ∧ Ended s
```

## `Repay.lean`

Accounts: 0 payer, 1 loan, 2 U, 3 USDC account of the payer, 4 System, 5 Token. `decode` does not look at side and kind, but the stored terms do; so (S) starts
from the action byte alone and also proves that the call data mean something.

```lean
/-- **(S)** The payer signed and paid exactly the repayment into the loan. -/
theorem repay (N : Solana J c w) (P : Possible c (w h)) (S : Sound c (w h) (c.keys 1)) (hd : number d.val 0 1 = 3)
    (e : actions.run J h d = ok (.Ok (), h')) :
    c.count = 6 ∧ c.signed (c.keys 0) ∧ c.keys 2 = c.ata (c.keys 1) ∧
    ∃ t b, said c d.val = some (.repay t b) ∧ Did c (w h) (w h') (c.keys 1) (c.keys 3) (c.keys 0) (.repay t b)

/-- **(C)** Anybody who has the repayment can pay it; nothing of the lender is needed. -/
theorem repay_works (N : Solana J c w) (V : Live J c w early) {t : Terms} {b : Key} (P : Possible c (w h)) (E : early h)
    (hs : (w h).acc (c.keys 1) = .loan s) (S : Stored c (c.keys 1) s) (hd : said c d.val = some (.repay t b))
    (spec : (step (le c.treasury) (view c (w h) (c.keys 1)) (le (c.keys 0)) (.repay t b)).isSome)
    (hc : c.count = 6) (sg : c.signed (c.keys 0)) (hu : c.keys 2 = c.ata (c.keys 1))
    (pay : CanPay c (w h) t.lent (c.keys 0) (c.keys 3) t.R) : ∃ h', actions.run J h d = ok (.Ok (), h')

/-- **(K)** The loan only gains. A payer of SOL ends with nothing or with the minimum of a wallet. -/
theorem repay_kept (N : Solana J c w) (P : Possible c (w h)) (S : Sound c (w h) (c.keys 1)) (hd : number d.val 0 1 = 3)
    (e : actions.run J h d = ok (.Ok (), h')) (hL : least (c.keys 1) ≤ (w h).sol (c.keys 1))
    (hS : (w h').sol (c.keys 0) = 0 ∨ least (c.keys 0) ≤ (w h').sol (c.keys 0)) : RentRule least (w h) (w h')

/-- **(Z)** -/
theorem repay_phase (N : Solana J c w) (hd : number d.val 0 1 = 3) (e : actions.run J h d = ok (.Ok (), h')) :
    ∃ s, (w h).acc (c.keys 1) = .loan s ∧ s.length = 129 ∧ number s 0 1 = 2
```

## `Create.lean`

Accounts: 0 maker, 1 loan, 2 U, 3 USDC account of the maker, 4 System, 5 Token. There is no (Z): instead (S) proves that the address was unused.

```lean
/-- **(S)** The address was unused and is the canonical one for this maker and id; the maker signed, and paid the missing rent and his side. Now there is a proper loan. -/
theorem create (N : Solana J c w) {id b : Nat} {t : Terms} (P : Possible c (w h)) (hd : said c d.val = some (.create id b t))
    (e : actions.run J h d = ok (.Ok (), h')) :
    c.count = 6 ∧ c.signed (c.keys 0) ∧ c.keys 2 = c.ata (c.keys 1) ∧ (c.keys 1, b) = c.canonical (c.keys 0) id ∧
    (w h).acc (c.keys 1) = .wallet ∧ Did c (w h) (w h') (c.keys 1) (c.keys 3) (c.keys 0) (.create id b t)

/-- **(C)** The maker has the missing rent and his side; SOL that lies at L already counts for the rent, so nobody can block an offer by sending some. -/
theorem create_works (N : Solana J c w) (V : Live J c w early) {id b : Nat} {t : Terms} (P : Possible c (w h)) (E : early h)
    (hd : said c d.val = some (.create id b t)) (hL : c.keys 1 = (c.canonical (c.keys 0) id).1) (hn : (w h).acc (c.keys 1) = .wallet)
    (spec : (step (le c.treasury) (view c (w h) (c.keys 1)) (le (c.keys 0)) (.create id b t)).isSome)
    (hc : c.count = 6) (sg : c.signed (c.keys 0)) (hu : c.keys 2 = c.ata (c.keys 1)) (hm : (w h).acc (c.keys 0) = .wallet)
    (rent : c.rent - (w h).sol (c.keys 1) + (if t.coinOf t.side = .sol then t.stake t.side else 0) ≤ (w h).sol (c.keys 0))
    (pay : t.coinOf t.side = .usdc → CanPay c (w h) .usdc (c.keys 0) (c.keys 3) (t.stake t.side)) :
    ∃ h', actions.run J h d = ok (.Ok (), h')

/-- **(K)** L ends with at least the minimum; the maker ends empty or with the minimum of a wallet. -/
theorem create_kept (N : Solana J c w) {id b : Nat} {t : Terms} (P : Possible c (w h)) (hd : said c d.val = some (.create id b t))
    (e : actions.run J h d = ok (.Ok (), h')) (hL : least (c.keys 1) ≤ c.rent)
    (hS : (w h').sol (c.keys 0) = 0 ∨ least (c.keys 0) ≤ (w h').sol (c.keys 0)) : RentRule least (w h) (w h')
```

## `Accept.lean`

Accounts: 0 taker, 1 loan, 2 U, 3 USDC account of the taker, 4 where the borrower receives, 5 where the treasury receives, 6 System, 7 Token.
As for repay, (S) starts from the action byte.

```lean
/-- **(S)** The taker signed and brought exactly the other side; the borrower got the principal, the treasury the fee. -/
theorem accept (N : Solana J c w) (P : Possible c (w h)) (S : Sound c (w h) (c.keys 1)) (hd : number d.val 0 1 = 2)
    (e : actions.run J h d = ok (.Ok (), h')) :
    c.count = 8 ∧ c.signed (c.keys 0) ∧ c.keys 2 = c.ata (c.keys 1) ∧
    ∃ t, said c d.val = some (.accept t) ∧ Did c (w h) (w h') (c.keys 1) (c.keys 3) (c.keys 0) (.accept t)

/-- The borrower once the loan is accepted: the maker, or the taker who signs. -/
def borrowerOf (c : Call) (s : List U8) (t : Terms) : Address := match t.side with | .borrower => bytes s 47 32 | .lender => c.keys 0

/-- **(C)** -/
theorem accept_works (N : Solana J c w) (V : Live J c w early) {t : Terms} (P : Possible c (w h)) (E : early h)
    (hs : (w h).acc (c.keys 1) = .loan s) (S : Stored c (c.keys 1) s) (hd : said c d.val = some (.accept t))
    (spec : (step (le c.treasury) (view c (w h) (c.keys 1)) (le (c.keys 0)) (.accept t)).isSome)
    (hc : c.count = 8) (sg : c.signed (c.keys 0)) (hu : c.keys 2 = c.ata (c.keys 1))
    (pay : CanPay c (w h) (t.coinOf t.side.other) (c.keys 0) (c.keys 3) (t.stake t.side.other))
    (hb : t.P = 0 ∨ c.keys 4 = c.place t.lent (borrowerOf c s t)) (ht : t.P = 0 ∨ c.keys 5 = c.place t.lent c.treasury) :
    ∃ h', actions.run J h d = ok (.Ok (), h')

/-- **(K)** Only four accounts can have other lamports. If each ends empty or with its minimum, the network keeps the result. -/
theorem accept_kept (N : Solana J c w) {t : Terms} (P : Possible c (w h)) (hs : (w h).acc (c.keys 1) = .loan s) (S : Stored c (c.keys 1) s)
    (hd : said c d.val = some (.accept t)) (e : actions.run J h d = ok (.Ok (), h'))
    (hk : ∀ k, k = c.keys 0 ∨ k = c.keys 1 ∨ k = borrowerOf c s t ∨ k = c.treasury → (w h').sol k = 0 ∨ least k ≤ (w h').sol k) :
    RentRule least (w h) (w h')

/-- **(Z)** -/
theorem accept_phase (N : Solana J c w) (hd : number d.val 0 1 = 2) (e : actions.run J h d = ok (.Ok (), h')) :
    ∃ s, (w h).acc (c.keys 1) = .loan s ∧ s.length = 129 ∧ number s 0 1 = 1
```

## From one call to the whole life of a loan

`Whole.lean` joins the eight actions: `run_is_step`, `step_runs`, `not_a_loan`. `History.lean` says what can happen on the network, `Life.lean` proves the bridge `history_life` to
`../spec/Theorems.lean`, `Gains.lean` and `WayOut.lean` prepare the two halves of `Main.lean`, and `Lives.lean` walks twelve whole lives on the model network.

## How they are proved

Build one file: `check.sh PROGRAM_FOLDER Module` (at most one Lean at a time). The base is compiled in `artifacts/v2-code`. The full check deletes compiled files
first: while others work, run it with `OUT=` a folder of your own. A file should need seconds. `check.sh PROGRAM_FOLDER` builds all, refuses an outdated extraction, forbidden words and any axiom except `propext`, `Classical.choice`,
`Quot.sound`. A new file must be added to the list in `check.sh`.

1. **The rule on bytes.** For each function of `logic.rs` (`cancel`, `claim`, `repay`, `refund`, `accept`, `create`) a lemma like `pay_sol_spec` in Decide.lean: either
   the condition is true and the new bytes are exactly these splices, or the exact error. Lines: `WP.spec_bind (..._spec ...)`. Do not assume `Stored` there but only
   what the branch needs (see `hk` of `pay_sol_spec`), then (Z) is cheap. Ready: `num_spec put_spec key_spec copy_spec same_spec index_spec update_spec add_spec sub_spec`
   (Bytes), `fee_spec other_spec party_spec maker_spec stake_spec ended_spec finish_spec receiver_spec` (Decide).
2. **The new bytes as a `Loan`.** Like `read_solPaid`; `Stored.change` or `Stored.tail` shows that they are still a proper loan.
   Fields next to a splice: `number_out number_in number_put number_set terms_out terms_eq`.
3. **The code, exactly**: one theorem `..._exact : Exact live (actions.f J h ...) can post`. Go line by line: `check E` for a checked read
   (`count_reads signed_reads is_reads usdc_account_reads token_reads load_reads now_reads rent_reads`), `act E` for a change (`bring_exact send_exact send_sol_exact
   close_exact create_loan_exact save_exact`), `Exact.pure` for computation, `Exact.read` for `key`, `lamports`, `treasury`, `loan_address`, and `Exact.last`, `Exact.done`, `Exact.no` at the end. Both
   directions come from this one proof: (S) with `live := False`, (C) with `live := True`.
4. **(S)**: build `Moved` with `Moved.none`, `Moved.bring`, `Moved.send`, `Moved.trans`; then `Moved.did`. Data written before the money moved: `write_send write_bring sends_write
   brings_write write_write write_same`. Who is a person: `signer_person treasury_person`, `Stored.borrower`, `Stored.lender`.
   (Z) is the same walk with an impossible `can`: see `pay_out_ended`.
5. **(C)**: take the step apart with `step_inv`, `moves_cons`; `brings_of_move` and `sends_of_move` turn each move into the condition of the code.
6. **(K)**: `settle_sol` says whose lamports can change at all.

Pitfalls: numerals in place lemmas come as `(2#usize).val`: use `v0` to `v5`. Use `simp only` on goals that contain `view` (decidability instances). `early` is true until
lamports are written directly; every call to another program comes before that. The signer and the treasury can be the same person as a party, and
the taker can be the maker: do not assume that they differ.
