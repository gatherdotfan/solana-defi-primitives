import Step
/-!
# Both payouts, from the call data to the balances

For each: the exact answer of the code (`_exact`), what a successful call did (`pay_out_sol`, `pay_out_usdc`), that a call
which the specification allows succeeds (`_works`), and that the network keeps the result (`_kept`).
-/
open Aeneas Aeneas.Std Result loan_core SoloLoan

namespace Code

variable {H : Type} {J : actions.Host H} {c : Call} {w : H → Ledger} {early : H → Prop} {live : Prop}

theorem Stored.receiver {L : Address} {s : List U8} (S : Stored c L s) (coin : Coin) : Person c (bytes s (receiverAt s coin) 32) := by
  rcases receiverAt_cases s coin with h | h <;> rw [h]
  · exact S.lender
  · exact S.borrower

/-- The person who receives `coin`, as an address. -/
theorem receiver_addr {s : List U8} (h : s.length = 129) (coin : Coin) : addr ((read s).receiver coin) = bytes s (receiverAt s coin) 32 := by
  rw [receiver_read, addr_number (by have := receiverAt_le s coin; omega)]
theorem receiver_le (s : List U8) (coin : Coin) : (read s).receiver coin = le (bytes s (receiverAt s coin) 32) := receiver_read s coin
theorem receiver_len {s : List U8} (h : s.length = 129) (coin : Coin) : (bytes s (receiverAt s coin) 32).length = 32 :=
  bytes_len (by have := receiverAt_le s coin; omega)

/-! ## SOL -/

/-- **The code, exactly.** Two accounts, the loan has ended, and it can send the SOL it owes to the listed receiver. Then that is what happens. -/
theorem pay_out_sol_exact (N : Solana J c w) (V : live → Live J c w early) (h : H) {s : List U8} (P : Possible c (w h))
    (hs : (w h).acc (c.keys 0) = .loan s) (S : Stored c (c.keys 0) s) :
    let who := bytes s (receiverAt s .sol) 32
    Exact live (actions.pay_out_sol J h) (c.count = 2 ∧ Ended s ∧ Sends c (w h) .sol (c.keys 0) (c.keys 1) who (number s 120 8))
      (fun h' => w h' = ((w h).send c .sol (c.keys 0) who (number s 120 8)).write (c.keys 0) (solPaid s)) := by
  intro who
  unfold actions.pay_out_sol
  check count_reads N V h 2#usize
  · intro hc; simpa using hc.1
  rintro - hn -
  have hn : c.count = 2 := by simpa using hn
  check load_reads N V h 0#usize (by simp [hn])
  · intro _; exact ⟨s, by simpa using hs, S.len⟩
  rintro st - hst
  have hst : st.val = s := by rw [v0, hs] at hst; cases hst; rfl
  refine Exact.pure (pay_sol_spec st (by rw [hst]; exact fun _ => S.kind)) ?_
  rw [hst]
  rintro ⟨r, st1⟩ (⟨h1, i, x, e, h2, h3, h4⟩ | ⟨h1, e⟩)
  swap
  · cases e; simp only [Std.uncurry, branch_err, residual_err, ok_bind]; exact Exact.no fun _ hc => h1 hc.2.1
  cases e; simp only at h2
  simp only [Std.uncurry, branch_ok, ok_bind]
  act save_exact N V h 0#usize (by simp [hn]) st1 (s := s) (by simpa using hs) S.len
  · intro _; trivial
  rintro h' - ⟨h5, -⟩
  rw [v0, h2] at h5
  refine Exact.pure (key_spec st1 i (by rw [h4]; exact receiverAt_le s .sol)) ?_
  intro k hk
  have hk : k.val = who := by
    rw [hk, h2, h4, solPaid, bytes_out (by simp [S.len]) (by have := receiverAt_le s .sol; simp only [S.len]; omega)]
    left; rcases receiverAt_cases s .sol with g | g <;> omega
  have hs' : (w h').acc (c.keys (0#usize).val) = .loan (solPaid s) := by rw [h5]; simp [Ledger.write]
  refine Exact.last (send_sol_exact N V h' 0#usize 1#usize (by simp [hn]) (by simp [hn]) k x hs' (fun _ => by rw [h5]; exact (P.write _).fits)) ?_ ?_
  · intro hc; rw [h3, hk, h5]; simpa [Sends] using hc.2.2
  · intro h2' hc e
    rw [h3, hk, h5] at hc; rw [h3, hk, h5] at e
    refine ⟨⟨hn, h1, by simpa [Sends] using hc⟩, ?_⟩
    rw [e, Ledger.send]; split
    · rename_i g; rw [g]; simp
    · simp only [v0]; rfl

/-- **(S) SOL.** Call data `[5, 0]`. If the call succeeds, it was the step "pay out SOL" of the specification on the real balances: exactly the SOL
owed went from L to its receiver, L says so, and nothing else in the world changed. Anybody may send it. -/
theorem pay_out_sol (N : Solana J c w) {h h' : H} {d : Slice U8} (P : Possible c (w h)) (S : Sound c (w h) (c.keys 0))
    (hd : said c d.val = some (.payOut .sol)) (e : actions.run J h d = ok (.Ok (), h')) :
    c.count = 2 ∧ ∀ source who, Did c (w h) (w h') (c.keys 0) source who (.payOut .sol) := by
  obtain ⟨s, hs, S⟩ := S
  obtain ⟨D, h5, h1, h6⟩ := said_inv hd
  have h1 := coin_sol h1
  rw [(run_action D).2.2.2.2.2.1 h5 h1] at e
  obtain ⟨⟨hn, he, hc⟩, hw⟩ := (pay_out_sol_exact (live := False) (early := fun _ => True) N False.elim h P hs S).1 h' e
  have hL := S.address
  refine ⟨hn, fun source who => ?_⟩
  rw [hw]
  refine (Moved.send P hL (receiver_len S.len .sol) (S.receiver .sol) hc source).did hL ?_ (by simp) (S.tail (by omega) (by simp))
  simp only [rule, view, hs, Loan.act, (ended_final S).mpr he, ite_true, receiver_le, read_solPaid S.len]; rfl

/-- **(C) SOL.** If the specification allows it, the call works. The caller lists the loan and the receiver; anybody may send it. -/
theorem pay_out_sol_works (N : Solana J c w) (V : Live J c w early) {h : H} {d : Slice U8} {s : List U8} {who : Key} (P : Possible c (w h))
    (hs : (w h).acc (c.keys 0) = .loan s) (S : Stored c (c.keys 0) s) (hd : said c d.val = some (.payOut .sol))
    (spec : (step (le c.treasury) (view c (w h) (c.keys 0)) who (.payOut .sol)).isSome)
    (hc : c.count = 2) (hk : (read s).solOwed = 0 ∨ c.keys 1 = addr ((read s).receiver .sol)) :
    ∃ h', actions.run J h d = ok (.Ok (), h') := by
  obtain ⟨D, h5, h1, h6⟩ := said_inv hd
  have h1 := coin_sol h1
  rw [(run_action D).2.2.2.2.2.1 h5 h1]
  refine (pay_out_sol_exact (live := True) N (fun _ => V) h P hs S).2 trivial ⟨hc, ?_⟩
  obtain ⟨s', ms, v, h2, h3⟩ := step_inv spec
  simp only [rule, view, hs, Loan.act, receiver_le] at h2
  split at h2
  · rename_i hf; simp only [Option.some.injEq, Prod.mk.injEq] at h2; obtain ⟨-, rfl⟩ := h2
    refine ⟨(ended_final S).mp hf, sends_of_move (moves_head h3) (receiver_len S.len .sol) ?_⟩
    rwa [← receiver_addr S.len]
  · simp at h2

/-- The network keeps the result: L had the rent minimum on top of what it owes, and the receiver ends with the minimum of a wallet. -/
theorem pay_out_sol_kept (N : Solana J c w) {h h' : H} {d : Slice U8} {s : List U8} {least : Address → Nat} (P : Possible c (w h))
    (hs : (w h).acc (c.keys 0) = .loan s) (S : Stored c (c.keys 0) s) (hd : said c d.val = some (.payOut .sol))
    (e : actions.run J h d = ok (.Ok (), h')) (hL : (read s).solOwed + least (c.keys 0) ≤ (w h).sol (c.keys 0))
    (hk : (read s).solOwed = 0 ∨ least (addr ((read s).receiver .sol)) ≤ (w h).sol (addr ((read s).receiver .sol)) + (read s).solOwed) :
    RentRule least (w h) (w h') := by
  obtain ⟨D, h5, h1, h6⟩ := said_inv hd
  have h1 := coin_sol h1
  rw [(run_action D).2.2.2.2.2.1 h5 h1] at e
  obtain ⟨-, hw⟩ := (pay_out_sol_exact (live := False) (early := fun _ => True) N False.elim h P hs S).1 h' e
  rw [receiver_addr S.len] at hk
  have ne := ((S.receiver .sol).2 _ S.address).1
  change number s 120 8 + _ ≤ _ at hL; change number s 120 8 = 0 ∨ _ ≤ _ + number s 120 8 at hk
  intro k; rw [hw, write_sol, Ledger.send]
  split
  · exact .inr (.inr rfl)
  rename_i some
  have hk := hk.resolve_left some
  simp only [Ledger.paySol]
  by_cases a : k = c.keys 0
  · subst a; rw [move_from _ _ ne.symm]; omega
  by_cases b : k = bytes s (receiverAt s .sol) 32
  · subst b; rw [move_to _ _ ne.symm]; omega
  · exact .inr (.inr (move_ne _ _ a b))

/-! ## USDC -/

/-- **The code, exactly.** Four accounts, the third is U, the loan has ended, U exists, and its whole balance can go to the USDC account of the
receiver. Then that happens, U is closed, and its lamports are in L. -/
theorem pay_out_usdc_exact (N : Solana J c w) (V : live → Live J c w early) (h : H) {s : List U8} (P : Possible c (w h)) (E : live → early h)
    (hs : (w h).acc (c.keys 0) = .loan s) (S : Stored c (c.keys 0) s) :
    let L := c.keys 0
    let who := bytes s (receiverAt s .usdc) 32
    Exact live (actions.pay_out_usdc J h)
      (c.count = 4 ∧ c.keys 2 = c.ata L ∧ Ended s ∧ ∃ a, (w h).acc (c.ata L) = .usdc a ∧ Sends c (w h) .usdc L (c.keys 1) who a.amount)
      (fun h' => ∀ a, (w h).acc (c.ata L) = .usdc a →
        w h' = (((w h).send c .usdc L who a.amount).close (c.ata L) L).write L (usdcPaid s)) := by
  intro L who
  have hL := S.address
  have pk : Person c who := S.receiver .usdc
  have nl : ∀ t, (w h).acc L ≠ .usdc t := by simp [L, hs]
  unfold actions.pay_out_usdc
  check count_reads N V h 4#usize
  · intro hc; simpa using hc.1
  rintro - hn -
  have hn : c.count = 4 := by simpa using hn
  check load_reads N V h 0#usize (by simp [hn])
  · intro _; exact ⟨s, by simpa using hs, S.len⟩
  rintro st - hst
  have hst : st.val = s := by rw [v0, hs] at hst; cases hst; rfl
  check usdc_account_reads N V h 2#usize 0#usize (by simp [hn]) (by simp [hn]) (fun _ => .inr (by simpa using hL))
  · intro hc; simpa using hc.2.1
  rintro - hU -
  have hU' : c.keys 2 = c.ata L := by simpa using hU
  refine Exact.pure (pay_usdc_spec st (by rw [hst]; exact fun _ => S.kind)) ?_
  rw [hst]
  rintro ⟨r, st1⟩ (⟨h1, i, e, h2, h4⟩ | ⟨h1, e⟩)
  swap
  · cases e; simp only [Std.uncurry, branch_err, residual_err, ok_bind]; exact Exact.no fun _ hc => h1 hc.2.2.1
  cases e; simp only at h2
  simp only [Std.uncurry, branch_ok, ok_bind]
  check token_reads N V h 2#usize (by simp [hn]) (o := L) (.inr hL) (by simpa using hU')
  · rintro ⟨-, -, -, a, ha, -⟩; exact ⟨a, by rw [v2, hU']; exact ha⟩
  rintro ⟨o, x⟩ ⟨a, ha⟩ hx
  have hx := (hx a ha).2
  rw [v2, hU'] at ha
  refine Exact.pure (key_spec st1 i (by rw [h4]; exact receiverAt_le s .usdc)) ?_
  intro k hk
  have hk : k.val = who := by
    rw [hk, h2, h4, usdcPaid, bytes_out (by simp [S.len]) (by have := receiverAt_le s .usdc; simp only [S.len]; omega)]
    left; rcases receiverAt_cases s .usdc with g | g <;> omega
  have sg : c.Signs st1.val (c.keys (0#usize).val) := by rw [h2, v0]; exact (S.tail (by omega) (by simp)).signs
  act send_usdc_exact N V h st1 0#usize 2#usize 1#usize (by simp [hn]) (by simp [hn]) (by simp [hn]) k x (by simpa using hs) hU P
    (by simpa using hL) (by rw [hk]; exact pk.1) (fun lv => ⟨sg, E lv, P.fits⟩)
  · rintro ⟨-, -, -, a', ha', hc⟩
    rw [ha] at ha'; cases ha'
    rw [hx, hk]; simpa using hc
  rintro g1 hc ⟨w1, e1⟩
  rw [hx, hk, v0, v1] at hc; rw [hx, hk, v0] at w1
  have P1 : Possible c (w g1) := by rw [w1]; exact P.send hc
  obtain ⟨b, hb, b0⟩ := send_empties P hL pk ha hc
  have hs1 : (w g1).acc (c.keys (0#usize).val) = .loan s := by rw [w1, v0, send_loan nl]; exact hs
  act close_exact N V g1 st1 0#usize 2#usize (by simp [hn]) (by simp [hn]) hs1 hU P1 (by simpa using hL) (a := b)
    (by rw [w1]; simpa using hb) (fun lv => ⟨sg, e1 lv (E lv), P1.fits⟩)
  · intro _; exact b0
  rintro g2 - ⟨w2, e2⟩
  have hs2 : (w g2).acc (c.keys (0#usize).val) = .loan s := by
    rw [w2, close_eq]; simp only [Ledger.gone, paySol_acc]
    rw [set_ne _ _ (by rw [v0]; exact (apart nl ha).symm)]; exact hs1
  refine Exact.last (save_exact N V g2 0#usize (by simp [hn]) st1 hs2 S.len) (fun _ => trivial) ?_
  rintro g3 - ⟨w3, -⟩
  refine ⟨⟨hn, hU', h1, a, ha, hc⟩, fun a' ha' => ?_⟩
  rw [ha] at ha'; cases ha'
  rw [w3, w2, w1, h2, v0]

/-- **(S) USDC.** Call data `[5, 1]`. If the call succeeds, it was the step "pay out USDC" of the specification on the real balances: the whole
balance of U went to its receiver, the lamports of U went into L, U is gone, and nothing else in the world changed. Anybody may send it. -/
theorem pay_out_usdc (N : Solana J c w) {h h' : H} {d : Slice U8} (P : Possible c (w h)) (S : Sound c (w h) (c.keys 0))
    (hd : said c d.val = some (.payOut .usdc)) (e : actions.run J h d = ok (.Ok (), h')) :
    c.count = 4 ∧ ∀ source who, Did c (w h) (w h') (c.keys 0) source who (.payOut .usdc) := by
  obtain ⟨s, hs, S⟩ := S
  obtain ⟨D, h5, h1, h6⟩ := said_inv hd
  have h1 := coin_usdc h1 h6
  rw [(run_action D).2.2.2.2.2.2.1 h5 h1] at e
  obtain ⟨⟨hn, -, he, a, ha, hc⟩, hw⟩ := (pay_out_usdc_exact (live := False) (early := fun _ => True) N False.elim h P False.elim hs S).1 h' e
  have hw := hw a ha
  have hL := S.address
  set L := c.keys 0
  set k := bytes s (receiverAt s .usdc) 32 with hk
  have k32 : k.length = 32 := receiver_len S.len .usdc
  have nl : ∀ t, (w h).acc L ≠ .usdc t := by simp [hs]
  have P1 := P.send hc
  set l1 := (w h).send c .usdc L k a.amount with hl1
  have hs1 : l1.acc L = .loan s := by rw [hl1, send_loan nl]; exact hs
  obtain ⟨b, hb, -⟩ := send_empties P hL (S.receiver .usdc) ha hc
  have hd1 : l1.sol (c.ata L) = (w h).sol (c.ata L) := by rw [hl1, send_usdc_sol]
  have P2 : Possible c (l1.close (c.ata L) L) := by rw [close_eq]; exact (P1.paySol (le_refl _)).gone
  have ap := apart (by simp [hs]) ha
  have nl2 : ∀ t, (l1.close (c.ata L) L).acc L ≠ .usdc t := by
    intro t; rw [close_eq]; simp only [Ledger.gone, paySol_acc, set_ne _ _ ap.symm, hs1]; simp
  have m1 := move_send P hL nl k32 (S.receiver .usdc) hc
  have m2 := move_deposit (P1.no_token hL) hb
  refine ⟨hn, fun source who => ⟨⟨_, _, usdcPaid s, step_of (s := { read s with usdcPaid := true })
    (ms := [⟨.loan, .wallet (le k), .usdc, a.amount⟩, ⟨.deposit, .loan, .sol, (w h).sol (c.ata L)⟩])
    ?_ (moves_two m1 (hd1 ▸ m2)), ?_, ?_, ?_⟩, ?_, ⟨usdcPaid s, by rw [hw]; simp [Ledger.write], ?_⟩, by rw [hw]; exact P2.write _⟩⟩
  · simp only [rule, view, hs, ha, Loan.act, (ended_final S).mpr he, ite_true, receiver_le, ← hk]
  · rw [hw, view_write _ nl2, read_usdcPaid S.len, close_eq, hd1,
      view_gone (t := b) ap (by rw [paySol_acc]; exact hb) (P1.own L b hL hb).1]
    simp [tidy]
  · rw [hw, after, settle]
    simp only [List.foldl, carry_send k32, ite_true]
    rw [← hl1, close_eq, hd1, carry]
    by_cases z : (w h).sol (c.ata L) = 0
    · simp [z]
    · simp [z]
  · rw [hw]
    have first : Flows c L source (w h) [⟨.loan, .wallet (le k), .usdc, a.amount⟩] l1 := flows_send P hL k32 (S.receiver .usdc) hc source
    refine Flows.write (first.trans (ms' := [_]) ?_) nl2 _
    rw [close_eq]
    constructor
    · intro j _ n1 n2; simp [Ledger.gone, Ledger.paySol, move_ne _ _ n2 n1, outOf, into, sum]
    · intro j n1; simp [Ledger.usdc, Ledger.gone, set_ne _ _ n1, drawn, arrives, sum]
  · intro K hK e; rw [hw]
    exact ((others_send P hL (S.receiver .usdc) hc hK e).trans (others_close P1 hL hb hK e)).trans (others_write P2 hL _ e)
  · exact S.tail (by omega) (by simp)

/-- **(C) USDC.** If the specification allows it, the call works. The caller lists L, the receiver's USDC account, U and the Token program. -/
theorem pay_out_usdc_works (N : Solana J c w) (V : Live J c w early) {h : H} {d : Slice U8} {s : List U8} {who : Key} (P : Possible c (w h)) (E : early h)
    (hs : (w h).acc (c.keys 0) = .loan s) (S : Stored c (c.keys 0) s) (hd : said c d.val = some (.payOut .usdc))
    (spec : (step (le c.treasury) (view c (w h) (c.keys 0)) who (.payOut .usdc)).isSome)
    (hc : c.count = 4) (hu : c.keys 2 = c.ata (c.keys 0))
    (hk : (w h).usdc (c.ata (c.keys 0)) = 0 ∨ c.keys 1 = c.ata (addr ((read s).receiver .usdc))) :
    ∃ h', actions.run J h d = ok (.Ok (), h') := by
  obtain ⟨D, h5, h1, h6⟩ := said_inv hd
  have h1 := coin_usdc h1 h6
  rw [(run_action D).2.2.2.2.2.2.1 h5 h1]
  refine (pay_out_usdc_exact (live := True) N (fun _ => V) h P (fun _ => E) hs S).2 trivial ⟨hc, hu, ?_⟩
  obtain ⟨s', ms, v, h2, h3⟩ := step_inv spec
  cases ha : (w h).acc (c.ata (c.keys 0)) with
  | usdc a =>
    simp only [rule, view, hs, ha, Loan.act, receiver_le] at h2
    split at h2
    · rename_i hf; simp only [Option.some.injEq, Prod.mk.injEq] at h2; obtain ⟨-, rfl⟩ := h2
      refine ⟨(ended_final S).mp hf, a, rfl, sends_of_move (moves_head h3) (receiver_len S.len .usdc) ?_⟩
      rw [receiver_addr S.len] at hk
      simpa [Ledger.usdc, ha, Call.place] using hk
    · simp at h2
  | _ => simp [rule, view, hs, ha, Loan.act] at h2

/-- The network keeps the result: L only gains, and U ends with nothing. -/
theorem pay_out_usdc_kept (N : Solana J c w) {h h' : H} {d : Slice U8} {s : List U8} {least : Address → Nat} (P : Possible c (w h))
    (hs : (w h).acc (c.keys 0) = .loan s) (S : Stored c (c.keys 0) s) (hd : said c d.val = some (.payOut .usdc))
    (e : actions.run J h d = ok (.Ok (), h')) (hL : least (c.keys 0) ≤ (w h).sol (c.keys 0)) : RentRule least (w h) (w h') := by
  obtain ⟨D, h5, h1, h6⟩ := said_inv hd
  have h1 := coin_usdc h1 h6
  rw [(run_action D).2.2.2.2.2.2.1 h5 h1] at e
  obtain ⟨⟨-, -, -, a, ha, -⟩, hw⟩ := (pay_out_usdc_exact (live := False) (early := fun _ => True) N False.elim h P False.elim hs S).1 h' e
  have ap := apart (by simp [hs]) ha
  intro k; rw [hw a ha, write_sol, close_eq]
  simp only [Ledger.gone, Ledger.paySol, send_usdc_sol]
  by_cases g : k = c.ata (c.keys 0)
  · subst g; rw [move_from _ _ ap]; omega
  by_cases b : k = c.keys 0
  · subst b; rw [move_to _ _ ap]; omega
  · exact .inr (.inr (move_ne _ _ g b))

/-! ## Accounts that no loan made -/

/-- **(Z)** Anybody can give this program an account full of zeros. A payout refuses it, and everything else that is no loan which has ended. -/
theorem pay_out_ended (N : Solana J c w) {h h' : H} {d : Slice U8} {coin : Coin} (hd : said c d.val = some (.payOut coin))
    (e : actions.run J h d = ok (.Ok (), h')) : ∃ s, (w h).acc (c.keys 0) = .loan s ∧ s.length = 129 ∧ Ended s := by
  by_contra no
  obtain ⟨D, h5, h1, h6⟩ := said_inv hd
  suffices g : Exact False (actions.run J h d) False (fun _ => True) from (g.1 h' e).1
  have V : False → Live J c w (fun _ => True) := False.elim
  have fresh : ∀ st : Array U8 129#usize, (w h).acc (c.keys (0#usize).val) = .loan st.val → ¬ Ended st.val := fun st a b => no ⟨_, by simpa using a, by simp, b⟩
  cases coin with
  | sol =>
    rw [(run_action D).2.2.2.2.2.1 h5 (coin_sol h1)]
    unfold actions.pay_out_sol
    check count_reads N V h 2#usize
    · exact False.elim
    rintro - hn -
    check load_reads N V h 0#usize (by rw [hn]; simp)
    · exact False.elim
    rintro st - hst
    refine Exact.pure (pay_sol_spec st fun g => absurd g (fresh st hst)) ?_
    rintro ⟨r, st1⟩ (⟨h1, -⟩ | ⟨h1, e⟩)
    · exact absurd h1 (fresh st hst)
    · cases e; simp only [Std.uncurry, branch_err, residual_err, ok_bind]; exact Exact.no fun g => g.elim
  | usdc =>
    rw [(run_action D).2.2.2.2.2.2.1 h5 (coin_usdc h1 h6)]
    unfold actions.pay_out_usdc
    check count_reads N V h 4#usize
    · exact False.elim
    rintro - hn -
    check load_reads N V h 0#usize (by rw [hn]; simp)
    · exact False.elim
    rintro st - hst
    check usdc_account_reads N V h 2#usize 0#usize (by rw [hn]; simp) (by rw [hn]; simp) False.elim
    · exact False.elim
    rintro - - -
    refine Exact.pure (pay_usdc_spec st fun g => absurd g (fresh st hst)) ?_
    rintro ⟨r, st1⟩ (⟨h1, -⟩ | ⟨h1, e⟩)
    · exact absurd h1 (fresh st hst)
    · cases e; simp only [Std.uncurry, branch_err, residual_err, ok_bind]; exact Exact.no fun g => g.elim

end Code
