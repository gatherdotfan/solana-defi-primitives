import Lemmas
/-!
# Solo Loan v2: what is proved

`Life tre w0 o w tr`: at an empty address the offer `o` was created in the world `w0`; after any calls by
anybody and any outside events, in any order, the world is now `w`, and `tr` is everything that happened.
`step … = some (v, ms)`: the call succeeds, leads to `v` and moves the money `ms`. `tre` is the treasury.
-/
namespace SoloLoan
set_option linter.unusedSimpArgs false
variable {tre : Key} {w v z w0 : World} {s s' : Loan} {o : Offer} {tr tr' : Trace} {ms : List Move}
  {es : List Event} {who k : Key} {a : Act} {c : Coin} {m : Move}

/-! ## QUESTION 2: only the relevant parties get the funds -/

/-- What the signer of each action pays, and nothing else. -/
def price (w : World) : Act → List (Coin × Nat)
  | .create _ _ t => [(.sol, w.rent - w.sol), (t.coinOf t.side, t.stake t.side)]
  | .accept t => [(t.coinOf t.side.other, t.stake t.side.other)]
  | .repay t _ => [(t.lent, t.R)]
  | _ => []

/-- **Only the signer pays**, exactly the price of his action, and all of it goes into the loan. -/
theorem only_the_signer_pays (h : step tre w who a = some (v, ms)) :
    ms.filter (fun m => m.src ≠ .loan ∧ m.src ≠ .deposit) =
      (price w a).map (fun p => ⟨.wallet who, .loan, p.1, p.2⟩) := by
  obtain ⟨s', h1, -⟩ := step_spec h
  simp only [rule] at h1
  split at h1
  · cases a with
    | create => simp [Loan.act] at h1
    | payOut c' => cases c' <;> simp only [Loan.act] at h1 <;> grind [price]
    | _ => simp only [Loan.act] at h1 <;> split at h1 <;> simp at h1 <;> obtain ⟨-, rfl⟩ := h1 <;> simp [price]
  · split at h1
    · split at h1 <;> simp at h1; obtain ⟨-, rfl⟩ := h1; simp [price]
    · cases h1

/-- Who is paid by each action, in which coin and how much. `s` is the loan after the call. -/
def payees (tre : Key) (w : World) (s : Loan) : Act → List (Key × Coin × Nat)
  | .accept t => [(s.borrower, t.lent, t.P), (tre, t.lent, fee t.P)]
  | .payOut .sol => [(s.receiver .sol, .sol, match w.loan with | some old => old.solOwed | none => 0)]
  | .payOut .usdc => [(s.receiver .usdc, .usdc, w.has .loan .usdc)]
  | .refund => [(s.maker, .sol, w.sol - w.rent)]
  | _ => []

/-- **Money leaves a loan only to these people**, exactly these amounts, each once per call. Accept: the principal
to the borrower, the fee to the treasury. Payout: the SOL owed, or all USDC, to the receiver of that coin. Refund: what
is above the rent minimum, to the maker. The deposit of U goes only into L. -/
theorem money_leaves_only_to (h : step tre w who a = some (v, ms)) (hv : v.loan = some s) :
    ms.filter (fun m => m.src = .loan) = (payees tre w s a).map (fun p => ⟨.loan, .wallet p.1, p.2.1, p.2.2⟩) ∧
    ∀ m ∈ ms, m.src = .deposit → m.dst = .loan := by
  obtain ⟨s1, h1, h2, -⟩ := step_spec h
  rw [hv] at h2; cases h2
  simp only [rule] at h1
  split at h1
  · rename_i s0 hl
    cases a with
    | create => simp [Loan.act] at h1
    | payOut c' =>
      cases c' <;> simp only [Loan.act] at h1 <;> (try split at h1) <;> (try split at h1) <;> simp at h1 <;>
        obtain ⟨rfl, rfl⟩ := h1 <;> simp_all [payees, World.has, Loan.receiver]
    | _ => simp only [Loan.act] at h1 <;> split at h1 <;> simp at h1 <;> obtain ⟨rfl, rfl⟩ := h1 <;> simp [payees]
  · split at h1
    · split at h1 <;> simp at h1; obtain ⟨-, rfl⟩ := h1; simp [payees]
    · cases h1

/-- The receiver of a payout and the maker are always the borrower or the lender. -/
theorem receivers_are_parties (s : Loan) (c : Coin) :
    (s.receiver c = s.borrower ∨ s.receiver c = s.lender) ∧ (s.maker = s.borrower ∨ s.maker = s.lender) := by
  constructor
  · unfold Loan.receiver; split <;> split <;> simp
  · unfold Loan.maker; split <;> simp

/-- **Who gets exactly what in every ending** (the amounts of the two payouts; a cancel gives the maker its own
side back). -/
theorem ending_table (L : Life tre w0 o w tr) (hl : w.loan = some s) :
    (s.phase = .repaid → s.receiver s.terms.lent = s.lender ∧ s.holds s.terms.lent = s.terms.R ∧
      s.receiver s.terms.lent.other = s.borrower ∧ s.holds s.terms.lent.other = s.terms.C) ∧
    (s.phase = .defaulted → s.receiver s.terms.lent.other = s.lender ∧ s.holds s.terms.lent.other = s.terms.C ∧
      s.receiver s.terms.lent = s.borrower ∧ s.holds s.terms.lent = 0) ∧
    (s.phase = .cancelled → ∀ c, s.receiver c = s.maker ∧
      s.holds c = if c = s.terms.coinOf s.terms.side then s.terms.stake s.terms.side else 0) := by
  obtain ⟨p, s1, G⟩ := life_good L
  have := G.inv.loan; rw [hl] at this; cases this
  have hs := G.inv.same
  refine ⟨?_, ?_, ?_⟩ <;> intro hp
  · cases ht : s.terms.lent <;> simp [Loan.receiver, Loan.holds, hp, ht, Coin.other]
  · cases ht : s.terms.lent <;> simp [Loan.receiver, Loan.holds, hp, ht, Coin.other]
  · intro c; have := hs (.inr hp)
    refine ⟨?_, by simp [Loan.holds, hp]⟩
    unfold Loan.receiver Loan.maker
    split <;> split <;> rw [this] <;> cases s.terms.side <;> rfl

/-- **The SOL that is owed is paid once.** Paid so far + still owed = the amount of the table. -/
theorem sol_paid_once (L : Life tre w0 o w tr) (hl : w.loan = some s) (hf : s.phase.final) :
    tr.paidOut .sol + s.solOwed = s.holds .sol := by
  obtain ⟨p, s1, G⟩ := life_good L
  have := G.inv.loan; rw [hl] at this; cases this
  simpa [hf] using G.acc.sol

/-- **The USDC that is owed is paid once.** Paid so far + still in U = the amount of the table + USDC that
others sent there. -/
theorem usdc_paid_once (L : Life tre w0 o w tr) (hl : w.loan = some s) :
    tr.paidOut .usdc + w.has .loan .usdc = s.holds .usdc + (w0.has .loan .usdc + stray .usdc tr.all) := by
  obtain ⟨p, s1, G⟩ := life_good L
  have := G.inv.loan; rw [hl] at this; cases this
  have := G.acc.usdc; omega

/-- **"Paid" is true.** Once a coin is marked as paid, its whole amount of the table has been paid out. -/
theorem settled_means_paid (L : Life tre w0 o w tr) (hl : w.loan = some s) (hf : s.phase.final) (h : s.settled c) :
    s.holds c ≤ tr.paidOut c := by
  obtain ⟨p, s1, G⟩ := life_good L
  have := G.inv.loan; rw [hl] at this; cases this
  cases c with
  | sol => have := G.acc.sol; simp only [Loan.settled] at h; simp [hf, h] at this; omega
  | usdc => exact G.acc.flag h

/-- **No payout before the end.** -/
theorem no_payout_before_the_end (L : Life tre w0 o w tr) (hl : w.loan = some s) (hf : s.phase.final = false) :
    tr.paidOut c = 0 := by
  obtain ⟨p, s1, G⟩ := life_good L
  have := G.inv.loan; rw [hl] at this; cases this
  have := G.acc.none hf
  cases c <;> simp [this]

/-- **Who has what at any moment**, also in the middle of a loan or between two payouts. Everybody's gain or loss is the
`story` so far (Model.lean), except: what is still owed at the end is not yet with its receiver, stray USDC goes with the
USDC, and the maker has paid the SOL in L that is owed to nobody, less what was there before or came from outside or
from U. -/
theorem who_has_what_now (L : Life tre w0 o w tr) (hl : w.loan = some s) :
    ∃ payer, (s.phase = .repaid → ∃ t b ms, (Event.call payer (.repay t b), ms) ∈ tr) ∧
    ∀ k c, net k c tr.all = net k c (story tre payer s) + (match c with
      | .usdc => if s.phase.final ∧ k = s.receiver .usdc then
          (w0.has .loan .usdc : Int) + stray .usdc tr.all - w.has .loan .usdc else 0
      | .sol => (if k = s.maker then
          (w0.has .loan .sol : Int) + stray .sol tr.all + s.solOwed - w.has .loan .sol else 0) -
          (if s.phase.final ∧ k = s.receiver .sol then (s.solOwed : Int) else 0)) := by
  obtain ⟨p, s1, G⟩ := life_good L
  have := G.inv.loan; rw [hl] at this; cases this
  refine ⟨p, G.acc.real, fun k c => ?_⟩
  have h1 := G.acc.sol; have h2 := G.acc.usdc; have h3 := G.acc.net k c; have h4 := G.inv.before; have h5 := G.acc.none
  by_cases hf : s.phase.final
  · cases c <;> simp only [hf, true_and, ite_true, reduceCtorEq, false_and, ite_false] at h1 h3 ⊢ <;>
      (repeat' split at h3) <;> (repeat' split) <;> first | contradiction | omega
  · have hf' : s.phase.final = false := by simpa using hf
    obtain ⟨h4, -⟩ := h4 hf'; obtain ⟨h5, h6⟩ := h5 hf'
    cases c <;> simp only [hf', Bool.false_eq_true, false_and, true_and, ite_false, reduceCtorEq] at h3 ⊢ <;>
      (repeat' split at h3) <;> (repeat' split) <;> first | contradiction | omega

/-- **The whole life, for every person and every coin.** When both sides are paid, everybody's gain or loss is
exactly the `story` of that ending (Model.lean). On top of it only: USDC sent to U by mistake goes to the
receiver of the USDC; and the maker gets all SOL that was in L before, was sent there or came from the deposit of
U, except what L still holds (after a refund: the rent of the receipt). True for equal keys too. -/
theorem who_gets_what (L : Life tre w0 o w tr) (hl : w.loan = some s) (hf : s.phase.final) (hp : s.paid) :
    ∃ payer, (s.phase = .repaid → ∃ t b ms, (Event.call payer (.repay t b), ms) ∈ tr) ∧
    ∀ k c, net k c tr.all = net k c (story tre payer s) +
      (if c = .usdc ∧ k = s.receiver .usdc then
        (w0.has .loan .usdc : Int) + stray .usdc tr.all - w.has .loan .usdc else 0) +
      (if c = .sol ∧ k = s.maker then (w0.has .loan .sol : Int) + stray .sol tr.all - w.has .loan .sol else 0) := by
  obtain ⟨p, s1, G⟩ := life_good L
  have := G.inv.loan; rw [hl] at this; cases this
  refine ⟨p, G.acc.real, fun k c => ?_⟩
  have h1 := G.acc.sol; have h2 := G.acc.usdc; have h3 := G.acc.net k c
  simp only [hf, ite_true, hp.1, true_and] at h1 h3
  cases c <;> simp only [reduceCtorEq, false_and, true_and, ite_false] at h3 ⊢ <;> repeat' split
  all_goals simp_all
  all_goals omega

/-- **Terms, id and maker never change**, and the second party is the one who accepted exactly these terms. -/
theorem terms_never_change (L : Life tre w0 o w tr) : ∃ s, w.loan = some s ∧
    s.terms = o.terms ∧ s.id = o.id ∧ s.bump = o.bump ∧ s.maker = o.maker ∧
    (s.phase = .opened ∨ s.phase = .cancelled → s.borrower = o.maker ∧ s.lender = o.maker) ∧
    (s.phase ≠ .opened ∧ s.phase ≠ .cancelled → ∃ ms, (Event.call s.taker (.accept o.terms), ms) ∈ tr) := by
  obtain ⟨p, s, G⟩ := life_good L
  refine ⟨s, G.inv.loan, G.fixed.1, G.fixed.2.1, G.fixed.2.2.1, G.fixed.2.2.2, ?_, G.taken⟩
  intro h; have h1 := G.inv.same h; have h2 := G.fixed.2.2.2
  unfold Loan.maker at h2; split at h2 <;> simp_all

/-- **What accept writes:** the signer becomes the second party, and the deadline is now + T. -/
theorem accept_writes {t : Terms} (hl : w.loan = some s) (h : step tre w who (.accept t) = some (v, ms)) :
    s.phase = .opened ∧ t = s.terms ∧ ∃ s', v.loan = some s' ∧ s'.phase = .active ∧ s'.taker = who ∧
      s'.maker = s.maker ∧ s'.deadline = w.now + t.T := by
  obtain ⟨s', h1, h2, -⟩ := step_spec h
  simp only [rule, hl, Loan.act] at h1; split at h1
  · rename_i hc; obtain ⟨hp, rfl, -⟩ := hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h1; obtain ⟨rfl, -⟩ := h1
    refine ⟨hp, rfl, _, h2, rfl, ?_, ?_, rfl⟩ <;> cases hs : s.terms.side <;> simp [Loan.taker, Loan.maker, hs]
  · cases h1

/-- **What create writes.** -/
theorem create_writes {id bump : Nat} {t : Terms} (h : step tre w who (.create id bump t) = some (v, ms)) :
    v.loan = some { phase := .opened, terms := t, deadline := 0, endedAt := 0, borrower := who, lender := who, id, bump,
                    solOwed := if t.coinOf t.side = .sol then t.stake t.side else 0, usdcPaid := false } := by
  obtain ⟨s', h1, h2, -⟩ := step_spec h
  simp only [rule] at h1; split at h1
  · simp [Loan.act] at h1
  · split at h1
    · simp only [Option.some.injEq, Prod.mk.injEq] at h1; rw [h2, ← h1.1]
    · cases h1

/-- **The time of the end is written once**, by the call that ends the loan. No other call changes it. -/
theorem end_time (hl : w.loan = some s) (h : step tre w who a = some (v, ms)) (hv : v.loan = some s') :
    s'.endedAt = if s'.phase.final ∧ s.phase.final = false then w.now else s.endedAt := by
  obtain ⟨s1, h1, h2, -⟩ := step_spec h
  rw [hv] at h2; cases h2
  simp only [rule, hl] at h1
  cases a with
  | create => simp [Loan.act] at h1
  | payOut c' => cases c' <;> simp only [Loan.act] at h1 <;> grind
  | _ => simp only [Loan.act] at h1 <;> grind [Phase.final]

/-- **From accept on, both parties and the deadline are fixed for ever.** -/
theorem parties_never_change (hl : w.loan = some s) (hp : s.phase ≠ .opened) (h : run tre w es = some (z, tr)) :
    ∃ s', z.loan = some s' ∧ s'.borrower = s.borrower ∧ s'.lender = s.lender ∧ s'.deadline = s.deadline := by
  have := run_ind (tre := tre) (P := fun v _ => ∃ s', v.loan = some s' ∧ s'.phase ≠ .opened ∧
      s'.borrower = s.borrower ∧ s'.lender = s.lender ∧ s'.deadline = s.deadline) ?_ es w [] z tr ⟨s, hl, hp, rfl, rfl, rfl⟩ h
  · obtain ⟨s', a, -, b⟩ := this; exact ⟨s', a, b⟩
  · rintro w tr e v ms ⟨s1, h1, h2, h3, h4, h5⟩ hn
    rcases call_or_not e with ⟨who, a, rfl⟩ | he
    · obtain ⟨s2, g1, -, -, -, -, g6, g7⟩ := step_keeps hn h1
      obtain ⟨g8, g9, g10⟩ := g6 h2
      refine ⟨s2, g1, ?_, g8.trans h3, g9.trans h4, g10.trans h5⟩
      obtain ⟨s3, r1, r2, -⟩ := step_spec hn
      rw [g1] at r2; cases r2
      simp only [rule, h1] at r1
      cases a with
      | create => simp [Loan.act] at r1
      | payOut c' => cases c' <;> simp only [Loan.act] at r1 <;> grind
      | _ => simp only [Loan.act] at r1 <;> grind
    · exact ⟨s1, (outside_spec hn he).1.trans h1, h2, h3, h4, h5⟩

/-- **Nothing appears or vanishes.** In every run, what L (or U) holds at the end is what it held before, plus what
the listed moves brought in, minus what they took out. Every move has one source and one target. -/
theorem nothing_vanishes (h : run tre w es = some (z, tr)) (p : Place) (hp : p = .loan ∨ p = .deposit) (c : Coin) :
    z.has p c + outOf p c tr.all = w.has p c + into p c tr.all := by
  refine run_ind (tre := tre) (P := fun v t => v.has p c + outOf p c (Trace.all t) = w.has p c + into p c (Trace.all t))
    ?_ es w [] z tr rfl h
  intro w1 tr e v ms h1 hn
  have : v.has p c + outOf p c ms = w1.has p c + into p c ms := by
    rcases call_or_not e with ⟨who, a, rfl⟩ | he
    · obtain ⟨-, -, -, -, -, -, -, h4, -⟩ := step_spec hn; exact h4 p hp c
    · exact (outside_spec hn he).2.2.2.1 p hp c
  rw [all_snoc]; simp only [outOf, into, sum_append] at *; omega

/-- **The fee** is 1% of the principal, rounded up. -/
theorem fee_is_one_percent (p : Nat) : p ≤ 100 * fee p ∧ 100 * fee p < p + 100 := by
  unfold fee; split <;> omega

/-! ## QUESTION 1: no funds are ever locked -/

/-- **The loan can always pay.** Until both sides are paid, L holds the SOL owed plus the rent minimum of the day of
create, and U holds the USDC owed. Before the end, `solOwed` is exactly the SOL of the table. -/
theorem always_solvent (L : Life tre w0 o w tr) : ∃ s, w.loan = some s ∧
    (¬ s.paid → s.solOwed + w0.rent ≤ w.has .loan .sol) ∧
    (s.usdcPaid = false → w.u.isSome ∧ s.holds .usdc ≤ w.has .loan .usdc) ∧
    (s.phase.final = false → s.solOwed = s.holds .sol ∧ s.usdcPaid = false) := by
  obtain ⟨p, s, G⟩ := life_good L
  refine ⟨s, G.inv.loan, fun h => ?_, fun h => ?_, G.inv.before⟩
  · rcases G.inv.sol with h' | h'
    · exact absurd h' h
    · exact h'
  · rcases G.inv.usdc with h' | h'
    · rw [h] at h'; cases h'
    · exact h'

/-- **The receipt is never closed and the address is never used twice.** -/
theorem never_closed_never_reused (L : Life tre w0 o w tr) :
    w.loan ≠ none ∧ 0 < w.sol ∧ ∀ who id bump t, step tre w who (.create id bump t) = none := by
  obtain ⟨p, s, G⟩ := life_good L
  refine ⟨by simp [G.inv.loan], G.inv.alive, fun who id bump t => ?_⟩
  simp [step, rule, G.inv.loan, Loan.act]

/-- **A refund leaves the present rent minimum in L**, or everything if there is less. -/
theorem refund_keeps_the_rent (h : step tre w who .refund = some (v, ms)) : v.sol = min w.sol w.rent := by
  obtain ⟨s', h1, -, -, -, -, -, h4, -⟩ := step_spec h
  have := h4 .loan (.inl rfl) .sol
  simp only [rule] at h1; split at h1
  · simp only [Loan.act] at h1; split at h1
    · simp at h1; obtain ⟨-, rfl⟩ := h1; simp [outOf, into, sum, World.has] at this; omega
    · cases h1
  · cases h1

/-- **A final phase stays for ever**, with its time. -/
theorem final_stays (hl : w.loan = some s) (hf : s.phase.final) (h : run tre w es = some (z, tr)) :
    ∃ s', z.loan = some s' ∧ s'.phase = s.phase ∧ s'.endedAt = s.endedAt := by
  refine run_ind (tre := tre) (P := fun v _ => ∃ s', v.loan = some s' ∧ s'.phase = s.phase ∧ s'.endedAt = s.endedAt)
    ?_ es w [] z tr ⟨s, hl, rfl, rfl⟩ h
  rintro w tr e v ms ⟨s1, h1, h2, h3⟩ hn
  rcases call_or_not e with ⟨who, a, rfl⟩ | he
  · obtain ⟨s2, g1, -, -, -, -, -, g7⟩ := step_keeps hn h1
    obtain ⟨g8, g9⟩ := g7 (by rw [h2]; exact hf)
    exact ⟨s2, g1, g8.trans h2, g9.trans h3⟩
  · exact ⟨s1, (outside_spec hn he).1.trans h1, h2, h3⟩

/-- **Create** works at every unused address if U exists and P + fee fits in a u64; a USDC side also needs that U is
not frozen. SOL or USDC that lies there before does not matter. -/
theorem create_iff (h0 : w.loan = none) {id bump : Nat} (t : Terms) :
    (step tre w who (.create id bump t)).isSome ↔ w.u.isSome ∧ t.P + fee t.P < 2 ^ 64 ∧
      (t.coinOf t.side = .usdc ∧ t.stake t.side ≠ 0 → w.frozen = false) := by
  rcases hu : w.u with _ | u
  · simp [step, rule, h0, hu]
  · by_cases h1 : t.P + fee t.P < 2 ^ 64 <;> by_cases h2 : w.rent - w.sol = 0 <;>
      by_cases h3 : t.stake t.side = 0 <;> cases h4 : t.coinOf t.side <;> by_cases h5 : w.frozen <;>
      simp [step, rule, h0, hu, h1, h2, h3, h4, h5, World.moves, World.move, World.debit, World.credit]

/-- **P + fee always fits in a u64**, so the same check inside accept (logic.rs, `stake`) never refuses. -/
theorem principal_and_fee_fit (L : Life tre w0 o w tr) (hl : w.loan = some s) :
    s.terms.P + fee s.terms.P < 2 ^ 64 := by
  obtain ⟨s', h1, h2, -⟩ := terms_never_change L
  rw [hl] at h1; cases h1; rw [h2]
  obtain ⟨h0, -, es, h⟩ := L
  simp only [run, next] at h; split at h
  · cases h
  · rename_i hv; exact ((create_iff h0 o.terms).mp (by rw [hv]; rfl)).2.1

/-- **Accept** needs an open offer, its exact terms and a deadline that fits in an i64. If USDC is borrowed, also working
USDC accounts of the borrower and the treasury, and U not frozen. If USDC comes in as collateral, U not frozen.
Anybody can do it. -/
theorem accept_iff (L : Life tre w0 o w tr) (hl : w.loan = some s) (t : Terms) :
    (step tre w who (.accept t)).isSome ↔ s.phase = .opened ∧ t = s.terms ∧ w.now + t.T < 2 ^ 63 ∧
      (t.lent = .usdc ∧ t.P ≠ 0 → w.frozen = false ∧ w.works tre ∧
        w.works (match t.side with | .borrower => s.borrower | .lender => who)) ∧
      (t.lent = .sol ∧ t.side = .lender ∧ t.C ≠ 0 → w.frozen = false) := by
  obtain ⟨p, s1, G⟩ := life_good L
  have := G.inv.loan; rw [hl] at this; cases this
  by_cases hc : s.phase = .opened ∧ t = s.terms ∧ w.now + t.T < 2 ^ 63
  · obtain ⟨hp, rfl, ht⟩ := hc
    have hb := (G.inv.before (by simp [hp, Phase.final]))
    have hs : s.holds .sol ≤ w.sol := by
      have : w.has .loan .sol = w.sol := rfl
      rcases G.inv.sol with h | h
      · rw [h.2] at hb; cases hb.2
      · omega
    obtain ⟨hu, hx⟩ : w.u.isSome ∧ s.holds .usdc ≤ w.has .loan .usdc := by
      rcases G.inv.usdc with h | h
      · rw [h] at hb; cases hb.2
      · exact h
    obtain ⟨⟨x, d⟩, hu⟩ := Option.isSome_iff_exists.mp hu
    simp only [hp, true_and, ht]
    clear G L hb
    obtain ⟨ph, ⟨side, lent, P, C, R, T⟩, dl, en, bo, le, id, bump, so, up⟩ := s
    simp only at hp ht hl; subst hp
    have hf : fee P = 0 ↔ P = 0 := by unfold fee; split <;> omega
    have hf0 : fee 0 = 0 := rfl
    have ht' : w.now + (T : Int) < 9223372036854775808 := by simpa using ht
    by_cases h0 : P = 0 <;> by_cases h1 : C = 0 <;> by_cases h2 : w.frozen <;> by_cases h3 : w.works tre <;> by_cases h4 : w.works bo <;> by_cases h5 : w.works who <;>
      cases side <;> cases lent <;>
      simp [Loan.holds, Terms.coinOf, Terms.stake, Coin.other, World.has, hu] at hs hx <;>
      simp [step, rule, hl, Loan.act, ht', hf0, World.moves, World.move, World.debit, World.credit, Terms.coinOf, Terms.stake,
        Coin.other, Side.other, hu, h0, h1, h2, h3, h4, h5, hf] <;> grind
  · constructor
    · intro h; exfalso; apply hc
      simp only [step, rule, hl, Loan.act] at h; split at h
      · cases h
      · rename_i hh; split at hh
        · assumption
        · cases hh
    · rintro ⟨a, b, c, -⟩; exact absurd ⟨a, b, c⟩ hc

/-- **Cancel** needs an open offer and its maker. Nothing else. -/
theorem cancel_iff (hl : w.loan = some s) :
    (step tre w who .cancel).isSome ↔ s.phase = .opened ∧ who = s.maker := by
  simp only [step, rule, hl, Loan.act]; split <;> simp_all <;> grind [World.moves]

/-- **Claim** needs an active loan, its lender and the deadline. Nothing of the borrower. -/
theorem claim_iff (hl : w.loan = some s) :
    (step tre w who .claim).isSome ↔ s.phase = .active ∧ who = s.lender ∧ s.deadline ≤ w.now := by
  simp only [step, rule, hl, Loan.act]; split <;> simp_all <;> grind [World.moves]

/-- **Repay** needs an active loan, the right terms and borrower, and, for a USDC repayment, that U is not frozen.
Anybody can do it, at any time, and nothing of the lender is needed. -/
theorem repay_iff (L : Life tre w0 o w tr) (hl : w.loan = some s) (t : Terms) (b : Key) :
    (step tre w who (.repay t b)).isSome ↔
      s.phase = .active ∧ t = s.terms ∧ b = s.borrower ∧ (t.lent = .usdc ∧ t.R ≠ 0 → w.frozen = false) := by
  obtain ⟨p, s1, G⟩ := life_good L
  have := G.inv.loan; rw [hl] at this; cases this
  constructor
  · intro h
    simp only [step, rule, hl, Loan.act] at h
    split at h
    · cases h
    · rename_i hc; split at hc
      · rename_i hh; simp at hc; obtain ⟨rfl, rfl⟩ := hc
        refine ⟨hh.1, hh.2.1, hh.2.2, ?_⟩
        rintro ⟨h1, h2⟩
        simp only [World.moves, World.move, h1, h2, ite_false, World.debit, World.credit] at h
        grind
      · cases hc
  · rintro ⟨h1, rfl, rfl, h2⟩
    have hb := G.inv.before (by simp [h1, Phase.final])
    have hu : w.u.isSome := by rcases G.inv.usdc with h | h
                               · rw [hb.2] at h; cases h
                               · exact h.1
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hu
    by_cases h0 : s.terms.R = 0
    · simp [step, rule, hl, Loan.act, h1, World.moves, World.move, h0]
    · cases ht : s.terms.lent
      · simp [step, rule, hl, Loan.act, h1, World.moves, World.move, h0, ht, World.debit, World.credit]
      · simp [step, rule, hl, Loan.act, h1, World.moves, World.move, h0, ht, World.debit, World.credit, hu, h2 ⟨ht, h0⟩]

/-- **Payout of SOL** needs only that the loan has ended. No account can stop it. (After a rise of the rent the
network may ask for a little more SOL in L: see `nothing_is_missing`.) -/
theorem payout_sol_iff (L : Life tre w0 o w tr) (hl : w.loan = some s) :
    (step tre w who (.payOut .sol)).isSome ↔ s.phase.final := by
  obtain ⟨p, s1, G⟩ := life_good L
  have := G.inv.loan; rw [hl] at this; cases this
  have : s.solOwed ≤ w.sol := by
    rcases G.inv.sol with h | h
    · rw [h.1]; omega
    · have : w.has .loan .sol = w.sol := rfl
      omega
  by_cases hf : s.phase.final <;> by_cases h0 : s.solOwed = 0 <;>
    simp [step, rule, hl, Loan.act, hf, World.moves, World.move, World.debit, World.credit, this, h0]

/-- **Payout of USDC** needs that the loan has ended and U exists; and, if U holds USDC, that U is not frozen and the
USDC account of the person who is paid works. Nothing of anybody else. -/
theorem payout_usdc_iff (hl : w.loan = some s) :
    (step tre w who (.payOut .usdc)).isSome ↔ s.phase.final ∧ w.u.isSome ∧
      (w.has .loan .usdc ≠ 0 → w.frozen = false ∧ w.works (s.receiver .usdc)) := by
  rcases hu : w.u with _ | ⟨x, d⟩
  · simp [step, rule, hl, Loan.act, hu]
  · by_cases hf : s.phase.final <;> by_cases h0 : x = 0 <;> by_cases h1 : d = 0 <;> by_cases h2 : w.frozen <;>
      by_cases h3 : w.works (s.receiver .usdc) <;>
      simp [step, rule, hl, Loan.act, hu, hf, World.moves, World.move, World.debit, World.credit, World.has, h0, h1, h2, h3]

/-- **Refund** needs only that both sides are paid. Too little SOL is no error. -/
theorem refund_iff (hl : w.loan = some s) :
    (step tre w who .refund).isSome ↔ s.phase.final ∧ s.paid := by
  by_cases hf : s.phase.final <;> by_cases h0 : s.solOwed = 0 <;> by_cases h1 : s.usdcPaid <;>
    by_cases h2 : w.sol - w.rent = 0 <;>
    simp [step, rule, hl, Loan.act, hf, World.moves, World.move, World.debit, World.credit, Loan.paid, h0, h1, h2]

/-- **How an active loan ends:** by a full repayment, or by its lender after the deadline. Never otherwise. -/
theorem how_a_loan_ends (hl : w.loan = some s) (hp : s.phase = .active)
    (h : step tre w who a = some (v, ms)) :
    (a = .repay s.terms s.borrower ∧ ms = [⟨.wallet who, .loan, s.terms.lent, s.terms.R⟩]) ∨
    (a = .claim ∧ who = s.lender ∧ s.deadline ≤ w.now) := by
  obtain ⟨s1, h1, -⟩ := step_spec h
  simp only [rule, hl] at h1
  cases a with
  | create => simp [Loan.act] at h1
  | payOut c' => cases c' <;> simp only [Loan.act, hp, Phase.final] at h1 <;> grind
  | _ => simp only [Loan.act, hp, Phase.final] at h1 <;> grind

/-! ### The way out

`pass w calls = some u`: these calls, one after the other, are all accepted by the program and by the network's rent
rule, and lead to `u`. `w.later t x`: `t` seconds later, with `x` more lamports in L. Below, `t` is `w.wait s`: 0, or
the time to the deadline of an active loan. `x` is `w.missing s`: 0, or at most the rise of the network's rent since create;
any party can send it itself. The result is again a `Life`, so `who_gets_what` tells exactly what everybody then has. -/

/-- **Nothing is missing in L** until both sides are paid, except at most what the network's rent rose since create. -/
theorem nothing_is_missing (L : Life tre w0 o w tr) (hl : w.loan = some s) (hp : ¬ s.paid) :
    w.missing s ≤ w.rent - w0.rent := by
  obtain ⟨p, s1, G⟩ := life_good L
  have := G.inv.loan; rw [hl] at this; cases this
  have h : w.has .loan .sol = w.sol := rfl
  rcases G.inv.sol with h' | h'
  · exact absurd h' hp
  · unfold World.missing; omega

/-- Calls that need no signature but that of the maker (cancel) or the lender (claim). `any` is whoever sends them. -/
def OwnCall (s : Loan) (c : Key × Act) : Prop :=
  c = (s.maker, .cancel) ∨ c = (s.lender, .claim) ∨ (∃ coin, c.2 = .payOut coin) ∨ c.2 = .refund

/-- Everything is out: both sides paid, U closed, no more than the rent of the receipt in L. -/
def AllOut (u : World) : Prop := ∃ s, u.loan = some s ∧ s.phase.final ∧ s.paid ∧ u.u = none ∧ u.sol ≤ u.rent

/-- **The loan can be ended**, an offer at once and an active loan at its deadline, with the signature of the maker or
the lender alone, whatever the state of any USDC account, frozen or not, and without extra SOL. -/
theorem can_always_be_ended (hl : w.loan = some s) (hf : s.phase.final = false) :
    ∃ c, (c = (s.maker, .cancel) ∨ c = (s.lender, .claim)) ∧ ∃ u s', pass tre (w.later (w.wait s) 0) [c] = some u ∧
      u.loan = some s' ∧ s'.phase.final := by
  obtain ⟨c, s', h1, h2, h3, -⟩ := end_it (tre := tre) hl hf 0
  exact ⟨c, h1, { w.later (w.wait s) 0 with loan := some s' }, s',
    by obtain ⟨c1, c2⟩ := c; simp only [pass, h2, or_true, ite_true], rfl, h3⟩

theorem later_enough (w : World) (s : Loan) (t : Nat) :
    s.solOwed + (w.later t (w.missing s)).rent ≤ (w.later t (w.missing s)).sol := by
  simp only [World.later, World.missing]; omega

/-- **There is always a way out.** From every reachable state the loan can be ended and everything taken out, with no
signature but the maker's or the lender's: at once, or at the deadline if the loan is active. Condition: the parties'
own USDC accounts work and U is not frozen. -/
theorem way_out (L : Life tre w0 o w tr) (hl : w.loan = some s) (any : Key)
    (hb : w.works s.borrower) (hd : w.works s.lender) (hz : w.frozen = false) :
    ∃ calls u tr', (∀ c ∈ calls, OwnCall s c) ∧
      pass tre (w.later (w.wait s) (w.missing s)) calls = some u ∧ Life tre w0 o u (tr ++ tr') ∧ AllOut u := by
  suffices H : ∃ calls u, (∀ c ∈ calls, OwnCall s c) ∧
      pass tre (w.later (w.wait s) (w.missing s)) calls = some u ∧ AllOut u by
    obtain ⟨calls, u, h1, h2, h3⟩ := H
    obtain ⟨tr', h4⟩ := life_pass L h2
    exact ⟨calls, u, tr', h1, h2, h4, h3⟩
  obtain ⟨p, s1, G⟩ := life_good L
  have := G.inv.loan; rw [hl] at this; cases this
  have I := inv_later G.inv (w.wait s) (w.missing s)
  have hr := later_enough w s (w.wait s)
  have hw : ∀ s' : Loan, s'.borrower = s.borrower → s'.lender = s.lender → w.works (s'.receiver .usdc) := by
    intro s' h1 h2; rcases (receivers_are_parties s' .usdc).1 with h | h <;> rw [h] <;> simp [h1, h2, hb, hd]
  by_cases hf : s.phase.final
  · obtain ⟨u, h1, h2⟩ := wind_up (tre := tre) any I hf hr (fun _ => ⟨hz, hw s rfl rfl⟩)
    exact ⟨_, u, by intro c hc; exact .inr (.inr (windUp_calls hc)), h1, h2⟩
  · obtain ⟨c, s', h1, h2, h3, h4, h5, h6, h7⟩ := end_it (tre := tre) hl (by simpa using hf) (w.missing s)
    obtain ⟨s2, I'⟩ := inv_step I h2
    have : s2 = s' := by have := I'.loan; simp at this; exact this.symm
    subst this
    obtain ⟨u, g1, g2⟩ := wind_up (tre := tre) any I' h3 (by rw [h6]; exact hr) (fun _ => ⟨hz, hw s2 h4 h5⟩)
    refine ⟨c :: windUp any { w.later (w.wait s) (w.missing s) with loan := some s2 }, u, ?_, ?_, g2⟩
    · intro d hd; rcases List.mem_cons.mp hd with rfl | hd
      · rcases h1 with h | h
        · exact .inl h
        · exact .inr (.inl h)
      · exact .inr (.inr (windUp_calls hd))
    · obtain ⟨c1, c2⟩ := c
      simp only [pass, h2, or_true, ite_true]; exact g1

/-- **Each payout needs nobody else.** After any ending, a coin that is not yet paid can be paid at once, alone, in
full. SOL needs nothing; USDC needs the receiver's own USDC account and U. The other side can do nothing about it. -/
theorem each_payout_needs_nobody (L : Life tre w0 o w tr) (hl : w.loan = some s) (hf : s.phase.final) (any : Key)
    (hn : ¬ s.settled c) (hu : c = .usdc → w.works (s.receiver .usdc) ∧ w.frozen = false) :
    ∃ u tr', pass tre (w.later 0 (w.missing s)) [(any, .payOut c)] = some u ∧ Life tre w0 o u (tr ++ tr') ∧
      s.holds c ≤ Trace.paidOut c (tr ++ tr') := by
  obtain ⟨p, s1, G⟩ := life_good L
  have := G.inv.loan; rw [hl] at this; cases this
  obtain ⟨u, s', g1, g2, g3, -, g4, g5⟩ := pay_one (tre := tre) any (inv_later G.inv 0 (w.missing s)) hf
    (later_enough w s 0) c (fun h => (hu h).symm) (fun h => by subst h; simpa [Loan.settled] using hn)
  obtain ⟨tr', h⟩ := life_pass L g1
  exact ⟨u, tr', g1, h, by rw [← g4]; exact settled_means_paid h g2 (by rw [g3]; exact hf) g5⟩

/-- **The lender alone can always take the collateral of an unpaid loan** once the deadline is there. Only his own
USDC account and U matter, and only if the collateral is USDC; the borrower can do nothing about it. -/
theorem lender_needs_nobody (L : Life tre w0 o w tr) (hl : w.loan = some s) (hp : s.phase = .active) (any : Key)
    (hu : s.terms.lent = .sol → w.works s.lender ∧ w.frozen = false) :
    ∃ u s' tr', pass tre (w.later (w.wait s) (w.missing s))
        [(s.lender, .claim), (any, .payOut s.terms.lent.other)] = some u ∧ Life tre w0 o u (tr ++ tr') ∧
      u.loan = some s' ∧ s'.receiver s.terms.lent.other = s.lender ∧
      s.terms.C ≤ Trace.paidOut s.terms.lent.other (tr ++ tr') := by
  obtain ⟨p, s1, G⟩ := life_good L
  have := G.inv.loan; rw [hl] at this; cases this
  have I := inv_later G.inv (w.wait s) (w.missing s)
  have hw : s.deadline ≤ w.now + (w.wait s : Int) := by simp only [World.wait, hp, ite_true]; omega
  have h2 : step tre (w.later (w.wait s) (w.missing s)) s.lender .claim = some
      ({ w.later (w.wait s) (w.missing s) with
        loan := some { s with phase := .defaulted, endedAt := w.now + w.wait s } }, []) := by
    generalize w.wait s = n at *
    simp [step, rule, World.later, hl, Loan.act, hp, World.moves, hw]
  obtain ⟨s2, I'⟩ := inv_step I h2
  have := I'.loan; simp at this; subst this
  obtain ⟨u, s', g1, g2, g3, g4, g5, g6⟩ := pay_one (tre := tre) any I' rfl (later_enough w s (w.wait s)) s.terms.lent.other
    (by intro h; cases ht : s.terms.lent
        · obtain ⟨a, b⟩ := hu ht; refine ⟨b, ?_⟩; simpa [Loan.receiver, ht, Coin.other, World.later] using a
        · rw [ht] at h; cases h) (fun _ => (G.inv.before (by simp [hp, Phase.final])).2)
  have hh : pass tre (w.later (w.wait s) (w.missing s))
      [(s.lender, .claim), (any, .payOut s.terms.lent.other)] = some u := by
    simp only [pass, h2, or_true, ite_true]; simpa [pass] using g1
  obtain ⟨tr', hh'⟩ := life_pass L hh
  refine ⟨u, s', tr', hh, hh', g2, ?_, ?_⟩
  · rw [g4]; cases ht : s.terms.lent <;> simp [Loan.receiver, ht, Coin.other]
  · refine Nat.le_trans ?_ (settled_means_paid hh' g2 (by rw [g3]; rfl) g6)
    rw [g5]; cases ht : s.terms.lent <;> simp [Loan.holds, ht, Coin.other]

/-- **The borrower alone can always get the collateral back** by repaying, until the lender has claimed. Only his own
USDC account and U matter; the lender can do nothing about it. The payer must have the money. -/
theorem borrower_needs_nobody (L : Life tre w0 o w tr) (hl : w.loan = some s) (hp : s.phase = .active)
    (payer any : Key) (hu : w.frozen = false) (hb : s.terms.lent = .sol → w.works s.borrower) :
    ∃ u s' tr', pass tre (w.later 0 (w.missing s))
        [(payer, .repay s.terms s.borrower), (any, .payOut s.terms.lent.other)] = some u ∧
      Life tre w0 o u (tr ++ tr') ∧ u.loan = some s' ∧ s'.receiver s.terms.lent.other = s.borrower ∧
      s.terms.C ≤ Trace.paidOut s.terms.lent.other (tr ++ tr') := by
  obtain ⟨p, s1, G⟩ := life_good L
  have := G.inv.loan; rw [hl] at this; cases this
  have I := inv_later G.inv 0 (w.missing s)
  have hr := later_enough w s 0
  have ok := (repay_iff (who := payer) (life_more L (run_later w 0 (w.missing s))) (s := s) hl s.terms s.borrower).mpr
    ⟨hp, rfl, rfl, fun _ => hu⟩
  obtain ⟨⟨v, ms⟩, h2⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨s2, I'⟩ := inv_step I h2
  obtain ⟨s3, r1, r2, r3, -, r5, r6, r7, -⟩ := step_spec h2
  rw [I'.loan] at r2; cases r2
  have hs := r7 .loan (.inl rfl) .sol
  have hl' : (w.later 0 (w.missing s)).loan = some s := hl
  simp only [rule, hl', Loan.act, hp, true_and, ite_true, Option.some.injEq, Prod.mk.injEq] at r1
  obtain ⟨rfl, rfl⟩ := r1
  have e1 : v.has .loan .sol = v.sol := rfl
  have e2 : (w.later 0 (w.missing s)).has .loan .sol = (w.later 0 (w.missing s)).sol := rfl
  simp [outOf, into, sum, e1, e2] at hs
  obtain ⟨u, s', g1, g2, g3, g4, g5, g6⟩ := pay_one (tre := tre) any I' rfl
    (by rw [r3]; cases ht : s.terms.lent <;> simp [ht] at hs ⊢ <;> omega) s.terms.lent.other
    (by intro h; cases ht : s.terms.lent
        · refine ⟨r6.trans hu, ?_⟩; rw [r5]; simpa [Loan.receiver, ht, Coin.other, World.later] using hb ht
        · rw [ht] at h; cases h) (fun _ => (G.inv.before (by simp [hp, Phase.final])).2)
  have hle : (w.later 0 (w.missing s)).rent ≤ v.sol := by omega
  have hh : pass tre (w.later 0 (w.missing s))
      [(payer, .repay s.terms s.borrower), (any, .payOut s.terms.lent.other)] = some u := by
    simp only [pass, h2, hle, true_or, ite_true]; simpa [pass, r3] using g1
  obtain ⟨tr', hh'⟩ := life_pass L hh
  refine ⟨u, s', tr', hh, hh', g2, ?_, ?_⟩
  · rw [g4]; cases ht : s.terms.lent <;> simp [Loan.receiver, ht, Coin.other]
  · refine Nat.le_trans ?_ (settled_means_paid hh' g2 (by rw [g3]; rfl) g6)
    rw [g5]; cases ht : s.terms.lent <;> simp [Loan.holds, ht, Coin.other]
end SoloLoan
