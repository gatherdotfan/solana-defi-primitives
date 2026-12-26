import Model
/-! Helper lemmas for Theorems.lean. Nothing here has to be read: Lean checks it. -/
namespace SoloLoan
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
variable {tre : Key} {w v z w0 : World} {s s' : Loan} {o : Offer} {tr : Trace} {ms : List Move}
  {who k : Key} {a : Act} {c : Coin} {m : Move}

/-- `v` differs from `w` at most in the balances of L and U. -/
structure Same (w v : World) : Prop where
  loan : v.loan = w.loan
  rent : v.rent = w.rent
  now : v.now = w.now
  works : v.works = w.works
  frozen : v.frozen = w.frozen
  u : v.u.isSome = w.u.isSome

theorem move_same (h : w.move m = some v) : Same w v := by
  obtain ⟨src, dst, coin, x⟩ := m
  simp only [World.move] at h
  split at h
  · cases h; constructor <;> rfl
  · split at h
    · rename_i y hy
      cases src <;> cases dst <;> cases coin <;> simp -failIfUnchanged only [World.debit, World.credit] at hy h <;>
        grind [Same]
    · cases h

theorem move_books (h : w.move m = some v) (p : Place) (hp : p = .loan ∨ p = .deposit) (c : Coin) :
    v.has p c + outOf p c [m] = w.has p c + into p c [m] := by
  obtain ⟨src, dst, coin, x⟩ := m
  simp only [World.move] at h
  simp only [outOf, into, sum]
  split at h
  · cases h; rename_i hx; subst hx; simp
  · split at h
    · rename_i y hy
      rcases hp with rfl | rfl <;> cases c <;>
      cases src <;> cases dst <;> cases coin <;> simp -failIfUnchanged only [World.debit, World.credit] at hy h <;>
        grind [World.has]
    · cases h

theorem sum_append (f : Move → Nat) (l l' : List Move) : sum f (l ++ l') = sum f l + sum f l' := by
  induction l with
  | nil => simp [sum]
  | cons m l ih => simp [sum, ih]; omega

theorem moves_same (h : w.moves ms = some v) : Same w v := by
  induction ms generalizing w with
  | nil => simp only [World.moves] at h; cases h; constructor <;> rfl
  | cons m ms ih =>
    simp only [World.moves] at h; split at h
    · rename_i y hy
      have h1 := move_same hy; have h2 := ih h
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2, h2.3.trans h1.3, h2.4.trans h1.4, h2.5.trans h1.5, h2.6.trans h1.6⟩
    · cases h

theorem moves_books (h : w.moves ms = some v) (p : Place) (hp : p = .loan ∨ p = .deposit) (c : Coin) :
    v.has p c + outOf p c ms = w.has p c + into p c ms := by
  induction ms generalizing w with
  | nil => simp only [World.moves] at h; cases h; simp [outOf, into, sum]
  | cons m ms ih =>
    simp only [World.moves] at h; split at h
    · rename_i y hy
      have h1 := move_books hy p hp c; have h2 := ih h
      simp only [outOf, into, sum] at *; omega
    · cases h

/-- Everything a successful call does, in one place. -/
theorem step_spec (h : step tre w who a = some (v, ms)) : ∃ s,
    rule tre w who a = some (s, ms) ∧ v.loan = some s ∧ v.rent = w.rent ∧ v.now = w.now ∧
    v.works = w.works ∧ v.frozen = w.frozen ∧
    (∀ p, p = .loan ∨ p = .deposit → ∀ c, v.has p c + outOf p c ms = w.has p c + into p c ms) ∧
    (if a = .payOut .usdc then v.u = none ∧ w.u.isSome else v.u.isSome = w.u.isSome) := by
  simp only [step] at h
  split at h
  · cases h
  · rename_i s ms' hr
    split at h
    · cases h
    · rename_i y hy
      have hs := moves_same hy
      have hb := moves_books hy
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨s, hr, rfl, hs.2, hs.3, hs.4, hs.5, ?_, ?_⟩
      · intro p hp c
        have h1 := hb p hp c
        by_cases ha : a = .payOut .usdc
        · subst ha
          have h0 : y.has p c = 0 ∨ (p = .loan ∧ c = .sol) := by
            simp only [rule, Loan.act] at hr
            split at hr
            · split at hr
              · rename_i b hb'
                split at hr
                · simp only [Option.some.injEq, Prod.mk.injEq] at hr
                  obtain ⟨-, rfl⟩ := hr
                  rcases hp with rfl | rfl <;> cases c <;>
                    simp_all [outOf, into, sum, World.has]
                · cases hr
              · cases hr
            · cases hr
          rcases hp with rfl | rfl <;> cases c <;> simp_all [World.has]
        · rw [← h1]
          rcases hp with rfl | rfl <;> cases c <;> simp [World.has, ha]
      · by_cases ha : a = .payOut .usdc
        · subst ha
          simp only [rule, Loan.act] at hr
          grind
        · simp only [ha, ite_false]; exact hs.6

/-- What holds in every reachable state. `r0` is the rent minimum at create. -/
structure Inv (r0 : Nat) (w : World) (s : Loan) : Prop where
  loan : w.loan = some s
  pos : 0 < r0
  rent : 0 < w.rent
  alive : 0 < w.has .loan .sol
  sol : s.paid ∨ s.solOwed + r0 ≤ w.has .loan .sol
  usdc : s.usdcPaid = true ∨ w.u.isSome ∧ s.holds .usdc ≤ w.has .loan .usdc
  before : s.phase.final = false → s.solOwed = s.holds .sol ∧ s.usdcPaid = false
  after : s.phase.final → s.solOwed = s.holds .sol ∨ s.solOwed = 0
  same : s.phase = .opened ∨ s.phase = .cancelled → s.borrower = s.lender

theorem inv_create {id bump t} (h0 : w.loan = none) (hr : 0 < w.rent)
    (h : step tre w who (.create id bump t) = some (v, ms)) :
    ∃ s, Inv w.rent v s ∧ s.phase = .opened ∧ s.terms = t ∧ s.maker = who ∧ s.id = id ∧ s.bump = bump := by
  obtain ⟨s, h1, h2, h3, -, -, -, h4, h5⟩ := step_spec h
  have hs := h4 .loan (.inl rfl) .sol
  have hu := h4 .loan (.inl rfl) .usdc
  simp only [rule, h0] at h1
  split at h1
  · rename_i hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨h1, rfl⟩ := h1
    refine ⟨s, ?_, by simp [← h1], by simp [← h1], ?_, by simp [← h1], by simp [← h1]⟩
    · have hw : w.has .loan .sol = w.sol := rfl
      subst h1
      obtain ⟨side, lent, P, C, R, T⟩ := t
      cases side <;> cases lent <;>
        simp [outOf, into, sum, Terms.coinOf, Terms.stake, Coin.other] at hs hu <;>
        constructor <;>
        simp_all [Loan.holds, Loan.paid, Phase.final, Terms.coinOf, Terms.stake, Coin.other] <;> omega
    · rw [← h1]; simp only [Loan.maker]; split <;> rfl
  · cases h1

theorem inv_step {r0} (I : Inv r0 w s) (h : step tre w who a = some (v, ms)) : ∃ s', Inv r0 v s' := by
  obtain ⟨s', h1, h2, h3, -, -, -, h4, h5⟩ := step_spec h
  have hs := h4 .loan (.inl rfl) .sol
  have hu := h4 .loan (.inl rfl) .usdc
  have hw : w.has .loan .sol = w.sol := rfl
  obtain ⟨i1, i0, i2, i3, i4, i5, i6, i7, i8⟩ := I
  simp only [rule, i1] at h1
  refine ⟨s', ?_⟩
  obtain ⟨ph, ⟨side, lent, P, C, R, T⟩, dl, en, bo, le, id, bump, so, up⟩ := s
  cases a with
  | create => simp [Loan.act] at h1
  | payOut c' =>
    cases c' <;> simp only [Loan.act] at h1 <;> (try split at h1) <;> (try split at h1) <;>
      simp at h1 <;> obtain ⟨rfl, rfl⟩ := h1 <;> cases ph <;> cases lent <;> cases side <;>
      simp [outOf, into, sum, Phase.final, Loan.holds, Terms.coinOf, Terms.stake, Coin.other, Loan.paid] at * <;>
      constructor <;> simp_all [Phase.final, Loan.holds, Terms.coinOf, Terms.stake, Coin.other, Loan.paid] <;>
      grind
  | _ =>
    simp only [Loan.act] at h1 <;> split at h1 <;>
      simp at h1 <;> obtain ⟨rfl, rfl⟩ := h1 <;> cases ph <;> cases lent <;> cases side <;>
      simp [outOf, into, sum, Phase.final, Loan.holds, Terms.coinOf, Terms.stake, Coin.other, Side.other, Loan.paid] at * <;>
      constructor <;> simp_all [Phase.final, Loan.holds, Terms.coinOf, Terms.stake, Coin.other, Loan.paid] <;>
      grind

/-- What a call never changes, and how the phase can move. -/
theorem step_keeps (h : step tre w who a = some (v, ms)) (hl : w.loan = some s) : ∃ s', v.loan = some s' ∧
    s'.terms = s.terms ∧ s'.id = s.id ∧ s'.bump = s.bump ∧ s'.maker = s.maker ∧
    (s.phase ≠ .opened → s'.borrower = s.borrower ∧ s'.lender = s.lender ∧ s'.deadline = s.deadline) ∧
    (s.phase.final → s'.phase = s.phase ∧ s'.endedAt = s.endedAt) := by
  obtain ⟨s', h1, h2, -⟩ := step_spec h
  refine ⟨s', h2, ?_⟩
  simp only [rule, hl] at h1
  cases a with
  | create => simp [Loan.act] at h1
  | payOut c' => cases c' <;> simp only [Loan.act] at h1 <;> grind [Loan.maker]
  | accept t =>
    simp only [Loan.act] at h1; split at h1
    · rename_i hc; obtain ⟨hp, rfl, -⟩ := hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h1; obtain ⟨rfl, -⟩ := h1
      cases hs : s.terms.side <;> simp [Loan.maker, hs, hp, Phase.final]
    · cases h1
  | _ => simp only [Loan.act] at h1 <;> grind [Loan.maker, Phase.final]

/-- An event that is not a call. -/
theorem outside_spec {e : Event} (h : next tre w e = some (v, ms)) (he : ∀ who a, e ≠ .call who a) :
    v.loan = w.loan ∧ (0 < w.rent → 0 < v.rent) ∧ (w.u.isSome → v.u.isSome) ∧
    (∀ p, p = .loan ∨ p = .deposit → ∀ c, v.has p c + outOf p c ms = w.has p c + into p c ms) ∧
    (∀ c, outOf .loan c ms = 0 ∧ into .loan c ms = stray c ms) ∧ (∀ k c, net k c ms = 0) := by
  have recv : ∀ m : Move, w.receive m = some (v, ms) → m.src = .outside → (∀ k, m.dst ≠ .wallet k) →
      v.loan = w.loan ∧ (0 < w.rent → 0 < v.rent) ∧ (w.u.isSome → v.u.isSome) ∧
      (∀ p, p = .loan ∨ p = .deposit → ∀ c, v.has p c + outOf p c ms = w.has p c + into p c ms) ∧
      (∀ c, outOf .loan c ms = 0 ∧ into .loan c ms = stray c ms) ∧ (∀ k c, net k c ms = 0) := by
    intro m hm h1 h2
    simp only [World.receive, Option.map_eq_some_iff, Prod.mk.injEq] at hm
    obtain ⟨y, hy, rfl, rfl⟩ := hm
    have hs := move_same hy
    refine ⟨hs.1, by rw [hs.2]; exact id, by rw [hs.6]; exact id, move_books hy, ?_, ?_⟩
    · intro c; simp [outOf, into, stray, sum, h1]
    · intro k c; simp [net, outOf, into, sum, h1, h2]
  cases e with
  | call who a => exact absurd rfl (he who a)
  | gift c x => exact recv _ h rfl (by simp)
  | giftU x => exact recv _ h rfl (by simp)
  | makeU d =>
    simp only [next] at h; split at h
    · rename_i hu; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      refine ⟨rfl, id, by simp, ?_, ?_, ?_⟩
      · intro p hp c
        rcases hp with rfl | rfl <;> cases c <;> simp [World.has, hu, outOf, into, sum]
      · intro c; simp [outOf, into, stray, sum]
      · intro k c; simp [net, outOf, into, sum]
    · cases h
  | setRent r =>
    simp only [next] at h; split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      rename_i hr
      exact ⟨rfl, fun _ => hr, id, fun _ _ _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩
    · cases h
  | wait | accounts =>
    simp only [next, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, id, id, fun _ _ _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩

theorem call_or_not (e : Event) : (∃ who a, e = .call who a) ∨ ∀ who a, e ≠ .call who a := by
  cases e <;> simp

/-- Whatever every event keeps, every run keeps. -/
theorem run_ind {P : World → Trace → Prop}
    (hP : ∀ w tr e v ms, P w tr → next tre w e = some (v, ms) → P v (tr ++ [(e, ms)])) :
    ∀ es w tr0 z tr, P w tr0 → run tre w es = some (z, tr) → P z (tr0 ++ tr) := by
  intro es
  induction es with
  | nil => intro w tr0 z tr h0 h; simp only [run, Option.some.injEq, Prod.mk.injEq] at h
           obtain ⟨rfl, rfl⟩ := h; simpa using h0
  | cons e es ih =>
    intro w tr0 z tr h0 h
    simp only [run] at h
    split at h
    · cases h
    · rename_i v ms hv
      split at h
      · cases h
      · rename_i z' tr' hr
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        have := ih v (tr0 ++ [(e, ms)]) z' tr' (hP _ _ _ _ _ h0 hv) hr
        simpa using this

theorem inv_next {r0} {e : Event} (I : Inv r0 w s) (h : next tre w e = some (v, ms)) : ∃ s', Inv r0 v s' := by
  rcases call_or_not e with ⟨who, a, rfl⟩ | he
  · exact inv_step I h
  · obtain ⟨h1, h2, h3, h4, h5, -⟩ := outside_spec h he
    have hs := h4 .loan (.inl rfl) .sol; have hu := h4 .loan (.inl rfl) .usdc
    have h5s := (h5 .sol).1; have h5u := (h5 .usdc).1
    obtain ⟨i1, i0, i2, i3, i4, i5, i6, i7, i8⟩ := I
    refine ⟨s, h1.trans i1, i0, h2 i2, by omega, ?_, ?_, i6, i7, i8⟩
    · rcases i4 with h | h
      · exact .inl h
      · right; omega
    · rcases i5 with h | ⟨h, h'⟩
      · exact .inl h
      · exact .inr ⟨h3 h, by omega⟩

/-! The full account of a life, kept by every event. -/

theorem all_snoc (tr : Trace) (e : Event) (ms : List Move) : Trace.all (tr ++ [(e, ms)]) = tr.all ++ ms := by
  simp [Trace.all]
theorem paidOut_snoc (c : Coin) (tr : Trace) (e : Event) (ms : List Move) :
    Trace.paidOut c (tr ++ [(e, ms)]) = tr.paidOut c + Trace.paidOut c [(e, ms)] := by
  induction tr with
  | nil => simp [Trace.paidOut]
  | cons x tr ih => obtain ⟨e', ms'⟩ := x; simp only [List.cons_append, Trace.paidOut] at *; omega
theorem net_append (l l' : List Move) : net k c (l ++ l') = net k c l + net k c l' := by
  simp only [net, into, outOf, sum_append]; omega

structure Acc (tre payer : Key) (w0 w : World) (tr : Trace) (s : Loan) : Prop where
  sol : tr.paidOut .sol + (if s.phase.final then s.solOwed else s.holds .sol) = s.holds .sol
  usdc : tr.paidOut .usdc + w.has .loan .usdc = s.holds .usdc + w0.has .loan .usdc + stray .usdc tr.all
  none : s.phase.final = false → tr.paidOut .sol = 0 ∧ tr.paidOut .usdc = 0
  flag : s.usdcPaid = true → s.holds .usdc ≤ tr.paidOut .usdc
  real : s.phase = .repaid → ∃ t b ms, (Event.call payer (.repay t b), ms) ∈ tr
  net : ∀ k c, net k c tr.all + (if s.phase.final ∧ k = s.receiver c then (s.holds c : Int) else 0) =
    net k c (story tre payer s) + (if k = s.receiver c then (tr.paidOut c : Int) else 0) +
    (if c = .sol ∧ k = s.maker then (w0.has .loan .sol : Int) + stray .sol tr.all + s.holds .sol
        - w.has .loan .sol - tr.paidOut .sol else 0)

theorem stray_append (l l' : List Move) : stray c (l ++ l') = stray c l + stray c l' := by
  simp only [stray, sum_append]

theorem acc_outside {payer} {e : Event} (A : Acc tre payer w0 w tr s)
    (h : next tre w e = some (v, ms)) (he : ∀ who a, e ≠ .call who a) :
    Acc tre payer w0 v (tr ++ [(e, ms)]) s := by
  obtain ⟨-, -, -, h4, h5, h6⟩ := outside_spec h he
  have hs := h4 .loan (.inl rfl) .sol; have hu := h4 .loan (.inl rfl) .usdc
  have h5s := h5 .sol; have h5u := h5 .usdc
  have hz : ∀ c, Trace.paidOut c [(e, ms)] = 0 := by
    intro c; cases e <;> simp_all [Trace.paidOut]
  obtain ⟨a1, a2, a3, a6, a4, a5⟩ := A
  constructor
  · rw [paidOut_snoc, hz]; exact a1
  · rw [paidOut_snoc, hz, all_snoc]; simp only [stray, sum_append] at *; omega
  · intro hf; simp only [paidOut_snoc, hz]; exact a3 hf
  · intro hf; simp only [paidOut_snoc, hz]; exact a6 hf
  · intro hp; obtain ⟨t, b, ms', hm⟩ := a4 hp; exact ⟨t, b, ms', by simp [hm]⟩
  · intro k c
    have := a5 k c
    rw [paidOut_snoc, paidOut_snoc, hz, hz, all_snoc, net_append, h6]
    simp only [stray, sum_append] at *
    by_cases hq : c = .sol ∧ k = s.maker
    · simp only [hq, and_self, ite_true, Nat.add_zero] at this ⊢; omega
    · simp only [hq, ite_false, Nat.add_zero] at this ⊢; omega

theorem acc_create {id bump t} (h0 : w0.loan = none)
    (h : step tre w0 who (.create id bump t) = some (v, ms)) (hl : v.loan = some s) :
    Acc tre 0 w0 v [(.call who (.create id bump t), ms)] s := by
  obtain ⟨s', h1, h2, -, -, -, -, h4, -⟩ := step_spec h
  have hs := h4 .loan (.inl rfl) .sol
  have hu := h4 .loan (.inl rfl) .usdc
  rw [hl] at h2; cases h2
  have hw : w0.has .loan .sol = w0.sol := rfl
  simp only [rule, h0] at h1
  split at h1
  · simp only [Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨side, lent, P, C, R, T⟩ := t
    constructor
    · simp [Trace.paidOut, Phase.final]
    · cases side <;> cases lent <;>
        simp [Trace.paidOut, Trace.all, stray, outOf, into, sum, Loan.holds, Terms.coinOf, Terms.stake, Coin.other] at hs hu ⊢ <;> omega
    · simp [Trace.paidOut]
    · simp
    · simp
    · intro k c
      cases side <;> cases lent <;> cases c <;>
        simp [Trace.paidOut, Trace.all, stray, outOf, into, sum, Loan.holds, Terms.coinOf, Terms.stake, Coin.other,
          net, story, Phase.final, Loan.maker, Loan.receiver] at hs hu ⊢ <;>
        (repeat' split) <;> first | omega | (exfalso; simp_all)
  · cases h1

/-- The payer of the account: the signer of a repay, else as before. -/
def payerOf (a : Act) (who payer : Key) : Key := match a with | .repay .. => who | _ => payer

set_option maxHeartbeats 1000000 in
theorem acc_call {r0 payer} (I : Inv r0 w s) (A : Acc tre payer w0 w tr s)
    (h : step tre w who a = some (v, ms)) (hl : v.loan = some s') :
    Acc tre (payerOf a who payer) w0 v (tr ++ [(.call who a, ms)]) s' := by
  obtain ⟨s1, h1, h2, h3, -, -, -, h4, h5⟩ := step_spec h
  rw [hl] at h2; cases h2
  have hs := h4 .loan (.inl rfl) .sol
  have hu := h4 .loan (.inl rfl) .usdc
  obtain ⟨i1, i0, i2, i3, i4, i5, i6, i7, i8⟩ := I
  obtain ⟨a1, a2, a3, a6, a4, a5⟩ := A
  have hw : w.has .loan .sol = w.sol := rfl
  simp only [rule, i1] at h1
  clear h h4 h5 hl h3 i1 i0 i2 i3 i4 i5 i7
  constructor
  case real =>
    intro hp
    cases a with
    | repay t b => exact ⟨t, b, ms, by simp [payerOf]⟩
    | create => simp [Loan.act] at h1
    | payOut c' =>
      have : s.phase = .repaid := by cases c' <;> simp only [Loan.act] at h1 <;> grind
      obtain ⟨t, b, ms', hm⟩ := a4 this; exact ⟨t, b, ms', by simp [hm, payerOf]⟩
    | _ =>
      have : s.phase = .repaid := by simp only [Loan.act] at h1 <;> grind
      obtain ⟨t, b, ms', hm⟩ := a4 this; exact ⟨t, b, ms', by simp [hm, payerOf]⟩
  all_goals
    clear a4
    simp only [paidOut_snoc, all_snoc, net_append, stray_append]
    generalize stray .sol tr.all = x at *
    generalize stray .usdc tr.all = y at *
    first | intro k c; have a5 := a5 k c; generalize net k c tr.all = n at * | clear a5
    obtain ⟨ph, ⟨side, lent, P, C, R, T⟩, dl, en, bo, le, id, bump, so, up⟩ := s
    cases a with
    | create => simp [Loan.act] at h1
    | payOut c' =>
      cases c' <;> simp only [Loan.act] at h1 <;> (try split at h1) <;> (try split at h1) <;>
        simp at h1 <;> obtain ⟨rfl, rfl⟩ := h1 <;> cases ph <;> cases lent <;> cases side <;>
        (try cases c) <;> simp_all [outOf, into, sum, stray, Phase.final, Loan.holds, Terms.coinOf, Terms.stake,
          Coin.other, Side.other, Trace.paidOut, net, story, Loan.maker, Loan.receiver, payerOf, World.has] <;> grind
    | accept t =>
      simp only [Loan.act] at h1; split at h1
      · rename_i hc; obtain ⟨hp, rfl, -⟩ := hc; simp -failIfUnchanged only at hp; subst hp
        have i8 := i8 (.inl rfl); simp -failIfUnchanged only at i8; subst i8
        simp at h1; obtain ⟨rfl, rfl⟩ := h1
        cases lent <;> cases side <;> (try cases c) <;> simp [outOf, into, sum, stray, Phase.final, Loan.holds, Terms.coinOf, Terms.stake,
          Coin.other, Side.other, Trace.paidOut, net, story, Loan.maker, Loan.receiver, payerOf, World.has] at * <;> grind
      · cases h1
    | refund =>
      simp only [Loan.act] at h1; split at h1
      · rename_i hc; obtain ⟨hp, hq, hq'⟩ := hc
        simp at h1; obtain ⟨rfl, rfl⟩ := h1
        cases ph <;> cases lent <;> cases side <;> (try cases c) <;> simp [outOf, into, sum, stray, Phase.final, Loan.holds, Terms.coinOf, Terms.stake,
          Coin.other, Side.other, Trace.paidOut, net, story, Loan.maker, Loan.receiver, payerOf, World.has] at * <;> grind
      · cases h1
    | repay t b =>
      simp only [Loan.act] at h1; split at h1
      · rename_i hc; obtain ⟨hp, rfl, -⟩ := hc; simp -failIfUnchanged only at hp; subst hp
        simp at h1; obtain ⟨rfl, rfl⟩ := h1
        cases lent <;> cases side <;> (try cases c) <;> simp [outOf, into, sum, stray, Phase.final, Loan.holds, Terms.coinOf, Terms.stake,
          Coin.other, Side.other, Trace.paidOut, net, story, Loan.maker, Loan.receiver, payerOf, World.has] at * <;> grind
      · cases h1
    | _ =>
      simp only [Loan.act] at h1; split at h1
      · rename_i hc; obtain ⟨hp, -⟩ := hc; simp -failIfUnchanged only at hp; subst hp
        simp at h1; obtain ⟨rfl, rfl⟩ := h1
        cases lent <;> cases side <;> (try cases c) <;> simp [outOf, into, sum, stray, Phase.final, Loan.holds, Terms.coinOf, Terms.stake,
          Coin.other, Side.other, Trace.paidOut, net, story, Loan.maker, Loan.receiver, payerOf, World.has] at * <;> grind
      · cases h1

/-- The other side than the maker. -/
def Loan.taker (s : Loan) : Key := match s.terms.side with | .borrower => s.lender | .lender => s.borrower

theorem step_taker (h : step tre w who a = some (v, ms)) (hl : w.loan = some s) (hv : v.loan = some s')
    (hp : s'.phase ≠ .opened ∧ s'.phase ≠ .cancelled) :
    (s.phase ≠ .opened ∧ s.phase ≠ .cancelled ∧ s'.taker = s.taker) ∨
    (s'.taker = who ∧ a = .accept s.terms) := by
  obtain ⟨s1, h1, h2, -⟩ := step_spec h
  rw [hv] at h2; cases h2
  simp only [rule, hl] at h1
  cases a with
  | create => simp [Loan.act] at h1
  | payOut c' => cases c' <;> simp only [Loan.act] at h1 <;> grind [Loan.taker, Phase.final]
  | accept t =>
    simp only [Loan.act] at h1; split at h1
    · rename_i hc; obtain ⟨-, rfl, -⟩ := hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h1; obtain ⟨rfl, -⟩ := h1
      right; cases hs : s.terms.side <;> simp [Loan.taker, hs]
    · cases h1
  | _ => simp only [Loan.act] at h1 <;> grind [Loan.taker, Phase.final]

/-- Everything known about a reachable state. -/
structure Good (tre payer : Key) (w0 : World) (o : Offer) (w : World) (tr : Trace) (s : Loan) : Prop where
  inv : Inv w0.rent w s
  acc : Acc tre payer w0 w tr s
  fixed : s.terms = o.terms ∧ s.id = o.id ∧ s.bump = o.bump ∧ s.maker = o.maker
  taken : s.phase ≠ .opened ∧ s.phase ≠ .cancelled → ∃ ms, (Event.call s.taker (.accept o.terms), ms) ∈ tr

theorem life_good (L : Life tre w0 o w tr) : ∃ payer s, Good tre payer w0 o w tr s := by
  obtain ⟨h0, hr, es, h⟩ := L
  simp only [run] at h
  split at h
  · cases h
  · rename_i v ms hv
    split at h
    · cases h
    · rename_i z tr' hz
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      simp only [next] at hv
      refine run_ind (P := fun w tr => ∃ payer s, Good tre payer w0 o w tr s) ?_ es v
        [(.call o.maker (.create o.id o.bump o.terms), ms)] _ _ ?_ hz
      · rintro w tr e v ms ⟨payer, s, I, A, F, K⟩ hn
        rcases call_or_not e with ⟨who, a, rfl⟩ | he
        · obtain ⟨s', I'⟩ := inv_step I hn
          obtain ⟨s2, h2, k1, k2, k3, k4, -⟩ := step_keeps hn I.loan
          rw [I'.loan] at h2; cases h2
          refine ⟨_, s', I', acc_call I A hn I'.loan, ⟨k1.trans F.1, k2.trans F.2.1, k3.trans F.2.2.1, k4.trans F.2.2.2⟩, ?_⟩
          intro hp
          rcases step_taker hn I.loan I'.loan hp with ⟨q1, q2, q3⟩ | ⟨q1, q2⟩
          · obtain ⟨ms', hm⟩ := K ⟨q1, q2⟩; exact ⟨ms', by simp [q3, hm]⟩
          · exact ⟨ms, by simp [q1, q2, F.1]⟩
        · obtain ⟨s', I'⟩ := inv_next I hn
          have hl := (outside_spec hn he).1
          have : s' = s := by have := I'.loan; rw [hl, I.loan] at this; cases this; rfl
          subst this
          refine ⟨payer, s', I', acc_outside A hn he, F, ?_⟩
          intro hp; obtain ⟨ms', hm⟩ := K hp; exact ⟨ms', by simp [hm]⟩
      · obtain ⟨s, I, p1, p2, p3, p4, p5⟩ := inv_create h0 hr hv
        exact ⟨0, s, I, acc_create h0 hv I.loan, ⟨p2, p4, p5, p3⟩, by simp [p1]⟩

/-- A life goes on: more events give another life. -/
theorem life_more (L : Life tre w0 o w tr) {es tr'} (h : run tre w es = some (z, tr')) :
    Life tre w0 o z (tr ++ tr') := by
  obtain ⟨h0, hr, es0, h1⟩ := L
  refine ⟨h0, hr, es0 ++ es, ?_⟩
  have app : ∀ (l : List Event) (w z y : World) (t t' : Trace), run tre w l = some (z, t) → run tre z es = some (y, t') →
      run tre w (l ++ es) = some (y, t ++ t') := by
    intro l; induction l with
    | nil => intro w z y t t' a b; simp only [run, Option.some.injEq, Prod.mk.injEq] at a
             obtain ⟨rfl, rfl⟩ := a; simpa using b
    | cons e l ih =>
      intro w z y t t' a b
      simp only [List.cons_append, run] at a ⊢
      split at a
      · cases a
      · rename_i v ms hv
        split at a
        · cases a
        · rename_i z' tr'' hz
          simp only [Option.some.injEq, Prod.mk.injEq] at a; obtain ⟨rfl, rfl⟩ := a
          rw [ih _ _ _ _ _ hz b]; rfl
  exact app _ _ _ _ _ _ h1 h

/-! Calls that succeed, for the way out. -/

theorem inv_later {r0} (I : Inv r0 w s) (t x : Nat) : Inv r0 (w.later t x) s := by
  obtain ⟨i1, i0, i2, i3, i4, i5, i6, i7, i8⟩ := I
  have h1 : (w.later t x).has .loan .sol = w.has .loan .sol + x := rfl
  have h2 : (w.later t x).has .loan .usdc = w.has .loan .usdc := rfl
  refine ⟨i1, i0, i2, by omega, ?_, by rw [h2]; exact i5, i6, i7, i8⟩
  rcases i4 with h | h
  · exact .inl h
  · right; omega

def later_trace (t x : Nat) : Trace := [(.wait t, []), (.gift .sol x, [⟨.outside, .loan, .sol, x⟩])]
theorem run_later (w : World) (t x : Nat) :
    run tre w [.wait t, .gift .sol x] = some (w.later t x, later_trace t x) := by
  by_cases h : x = 0
  · subst h; rfl
  · simp [run, next, World.receive, World.move, h, World.debit, World.credit, World.later, later_trace]

theorem do_sol {r0} (any : Key) (I : Inv r0 w s) (hf : s.phase.final) :
    step tre w any (.payOut .sol) = some ({ w with loan := some { s with solOwed := 0 }, sol := w.sol - s.solOwed },
      [⟨.loan, .wallet (s.receiver .sol), .sol, s.solOwed⟩]) := by
  have : s.solOwed ≤ w.sol := by
    rcases I.sol with h | h
    · rw [h.1]; omega
    · have : w.has .loan .sol = w.sol := rfl
      omega
  by_cases h0 : s.solOwed = 0 <;>
    simp [step, rule, I.loan, Loan.act, hf, World.moves, World.move, World.debit, World.credit, this, h0]

theorem do_usdc {b : Usdc} (any : Key) (hl : w.loan = some s) (hf : s.phase.final) (hu : w.u = some b)
    (hc : b.amount ≠ 0 → w.frozen = false ∧ w.works (s.receiver .usdc)) :
    step tre w any (.payOut .usdc) = some
      ({ w with loan := some { s with usdcPaid := true }, sol := w.sol + b.deposit, u := none },
      [⟨.loan, .wallet (s.receiver .usdc), .usdc, b.amount⟩, ⟨.deposit, .loan, .sol, b.deposit⟩]) := by
  obtain ⟨x, d⟩ := b
  by_cases h0 : x = 0
  · by_cases h1 : d = 0 <;>
      simp [step, rule, hl, Loan.act, hf, hu, World.moves, World.move, World.debit, World.credit, h0, h1]
  · obtain ⟨h2, h3⟩ := hc h0
    by_cases h1 : d = 0 <;>
      simp [step, rule, hl, Loan.act, hf, hu, World.moves, World.move, World.debit, World.credit, h0, h1, h2, h3]

theorem do_refund (any : Key) (hl : w.loan = some s) (hf : s.phase.final) (hp : s.paid) :
    step tre w any .refund = some ({ w with sol := w.sol - (w.sol - w.rent) },
      [⟨.loan, .wallet s.maker, .sol, w.sol - w.rent⟩]) := by
  by_cases h2 : w.sol - w.rent = 0 <;>
    simp [step, rule, hl, Loan.act, hf, World.moves, World.move, World.debit, World.credit, hp.1, hp.2, h2]

/-- One payout passes. -/
theorem pay_one {r0} (any : Key) (I : Inv r0 w s) (hf : s.phase.final)
    (hr : s.solOwed + w.rent ≤ w.sol) (c : Coin)
    (hc : c = .usdc → w.frozen = false ∧ w.works (s.receiver .usdc)) (hn : c = .usdc → s.usdcPaid = false) :
    ∃ u s', pass tre w [(any, .payOut c)] = some u ∧ u.loan = some s' ∧
      s'.phase = s.phase ∧ s'.receiver = s.receiver ∧ s'.holds = s.holds ∧ s'.settled c := by
  cases c with
  | sol =>
    refine ⟨{ w with loan := some { s with solOwed := 0 }, sol := w.sol - s.solOwed },
      { s with solOwed := 0 }, ?_, rfl, rfl, rfl, rfl, rfl⟩
    have h : w.rent ≤ w.sol - s.solOwed := by omega
    simp only [pass, do_sol any I hf, h, true_or, ite_true]
  | usdc =>
    have hu : w.u.isSome := by
      rcases I.usdc with h | h
      · rw [hn rfl] at h; cases h
      · exact h.1
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hu
    refine ⟨{ w with loan := some { s with usdcPaid := true }, sol := w.sol + b.deposit, u := none },
      { s with usdcPaid := true }, ?_, rfl, rfl, rfl, rfl, rfl⟩
    have h : w.rent ≤ w.sol + b.deposit := by omega
    simp only [pass, do_usdc any I.loan hf hb (fun _ => hc rfl), h, true_or, ite_true]

def windUp (any : Key) (w : World) : List (Key × Act) :=
  (if w.u.isSome then [(any, Act.payOut .usdc)] else []) ++ [(any, .payOut .sol), (any, .refund)]

theorem windUp_calls {any : Key} {x : Key × Act} (h : x ∈ windUp any w) :
    (∃ c, x.2 = .payOut c) ∨ x.2 = .refund := by
  unfold windUp at h; split at h <;> simp at h <;> grind

/-- After the end: USDC, SOL, refund, and everything is out. -/
theorem wind_up {r0} (any : Key) (I : Inv r0 w s) (hf : s.phase.final)
    (hr : s.solOwed + w.rent ≤ w.sol) (hc : w.u.isSome → w.frozen = false ∧ w.works (s.receiver .usdc)) :
    ∃ u, pass tre w (windUp any w) = some u ∧
      ∃ s', u.loan = some s' ∧ s'.phase.final ∧ s'.paid ∧ u.u = none ∧ u.sol ≤ u.rent := by
  have tail : ∀ (v : World) (s1 : Loan), Inv r0 v s1 → s1.phase.final → s1.usdcPaid = true → v.u = none →
      s1.solOwed + v.rent ≤ v.sol →
      ∃ u, pass tre v [(any, .payOut .sol), (any, .refund)] = some u ∧
        ∃ s', u.loan = some s' ∧ s'.phase.final ∧ s'.paid ∧ u.u = none ∧ u.sol ≤ u.rent := by
    intro v s1 J hf1 hp1 hu1 hr1
    have h : v.rent ≤ v.sol - s1.solOwed := by omega
    have e := do_refund (tre := tre) (s := { s1 with solOwed := 0 })
      (w := { v with loan := some { s1 with solOwed := 0 }, sol := v.sol - s1.solOwed }) any rfl hf1 ⟨rfl, hp1⟩
    have h' : v.rent ≤ v.sol - s1.solOwed - (v.sol - s1.solOwed - v.rent) := by omega
    let y : World := { v with loan := some { s1 with solOwed := 0 }, sol := v.sol - s1.solOwed - (v.sol - s1.solOwed - v.rent) }
    refine ⟨y, ?_, { s1 with solOwed := 0 }, rfl, hf1, ⟨rfl, hp1⟩, hu1, ?_⟩
    · simp only [pass, do_sol any J hf1, h, true_or, ite_true, e, h', y]
    · show v.sol - s1.solOwed - (v.sol - s1.solOwed - v.rent) ≤ v.rent; omega
  rcases hu : w.u with _ | b
  · have hp : s.usdcPaid = true := by
      rcases I.usdc with h | h
      · exact h
      · rw [hu] at h; cases h.1
    simp only [windUp, hu, Option.isSome_none, Bool.false_eq_true, ite_false, List.nil_append]
    exact tail w s I hf hp hu hr
  · have e := do_usdc (tre := tre) any I.loan hf hu (fun _ => hc (by simp [hu]))
    obtain ⟨s2, J⟩ := inv_step I e
    have := J.loan; simp at this; subst this
    obtain ⟨u, g1, g2⟩ := tail _ _ J hf rfl rfl (by
      show s.solOwed + w.rent ≤ w.sol + b.deposit; omega)
    refine ⟨u, ?_, g2⟩
    simp only [windUp, hu, Option.isSome_some, ite_true, List.singleton_append]
    have h : w.rent ≤ w.sol + b.deposit := by omega
    rw [pass, e]; simp only [h, true_or, ite_true]; exact g1

/-- Cancel, or claim at the deadline. -/
theorem end_it (hl : w.loan = some s) (hf : s.phase.final = false) (x : Nat) : ∃ (c : Key × Act) (s' : Loan),
    (c = (s.maker, .cancel) ∨ c = (s.lender, .claim)) ∧
    step tre (w.later (w.wait s) x) c.1 c.2 = some ({ w.later (w.wait s) x with loan := some s' }, []) ∧
    s'.phase.final ∧ s'.borrower = s.borrower ∧ s'.lender = s.lender ∧ s'.solOwed = s.solOwed ∧ s'.usdcPaid = s.usdcPaid := by
  cases hp : s.phase <;> simp only [hp, Phase.final, reduceCtorEq] at hf
  · refine ⟨(s.maker, .cancel), { s with phase := .cancelled, endedAt := w.now + w.wait s }, .inl rfl,
      ?_, rfl, rfl, rfl, rfl, rfl⟩
    simp [step, rule, World.later, hl, Loan.act, hp, World.moves]
  · refine ⟨(s.lender, .claim), { s with phase := .defaulted, endedAt := w.now + w.wait s }, .inr rfl,
      ?_, rfl, rfl, rfl, rfl, rfl⟩
    have : s.deadline ≤ w.now + (w.wait s : Int) := by simp only [World.wait, hp, ite_true]; omega
    generalize w.wait s = n at *
    simp [step, rule, World.later, hl, Loan.act, hp, World.moves, this]

/-- Calls that pass are a run. -/
theorem pass_run : ∀ (l : List (Key × Act)) (w u : World), pass tre w l = some u →
    ∃ tr, run tre w (l.map fun c => .call c.1 c.2) = some (u, tr) := by
  intro l; induction l with
  | nil => intro w u h; simp only [pass, Option.some.injEq] at h; subst h; exact ⟨[], rfl⟩
  | cons c l ih =>
    intro w u h; obtain ⟨who, a⟩ := c
    simp only [pass] at h; split at h
    · rename_i v ms hv; split at h
      · obtain ⟨tr, ht⟩ := ih v u h
        exact ⟨(.call who a, ms) :: tr, by simp only [List.map_cons, run, next, hv, ht]⟩
      · cases h
    · cases h

theorem life_pass {t x : Nat} {l : List (Key × Act)} {u : World} (L : Life tre w0 o w tr)
    (h : pass tre (w.later t x) l = some u) : ∃ tr', Life tre w0 o u (tr ++ tr') := by
  obtain ⟨tr', h'⟩ := pass_run l _ _ h
  have := life_more (life_more L (run_later w t x)) h'
  exact ⟨later_trace t x ++ tr', by simpa using this⟩
end SoloLoan
