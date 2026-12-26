import WayOut
/-!
# The owner's two questions, answered for the real balances

`History c l es` (History.lean): `l` are all accounts of the network at some moment after the deployment, `es` is everything that happened so far: any
calls of this program by anybody, with any data and accounts, on any loans, and between them anything that other people and programs can do.
`c` holds what is true at that moment: the time, the rent, the treasury, the addresses.
`L` is any address that this program can sign for; `s` are the 129 bytes that lie there; `read s` is the loan in them.

What is assumed is in `Solana.lean`. One rule of the network stands outside of the theorems: a call that ends with an error or a panic changes nothing,
and neither does a transaction that fails later. So only successful calls are in a history.
-/
open Aeneas Aeneas.Std Result loan_core SoloLoan

namespace Code

variable {c : Call} {l : Ledger} {es : List Entry} {L : Address} {s : List U8} {e : Entry} {a : Act} {least : Address → Nat}

/-! ## QUESTION 2: only the relevant parties get the funds -/

/-- **1. In every call only the signer loses and only the parties gain.** For all 32-byte addresses and all USDC accounts on the network, besides the loan's own:
lamports fall only for the first account, and it signed; they rise only for the borrower, the lender, and in an accept the treasury. The same for USDC, which
falls only in the listed account of the signer and rises only in the USDC accounts of these people. All other loans keep everything. -/
theorem only_these_people (h : History c l es) (he : e ∈ es) (ha : e.act = some a) (hL : loanOf e.call a = L) :
    ∃ s, e.after.acc L = .loan s ∧
    (∀ k, k.length = 32 → k ≠ L → k ≠ c.ata L →
      (e.after.sol k < e.before.sol k → k = e.call.keys 0 ∧ e.call.signed k) ∧
      (e.before.sol k < e.after.sol k → k = borrowerIn s ∨ k = lenderIn s ∨ k = c.treasury ∧ ∃ t, a = .accept t)) ∧
    (∀ j, j ≠ c.ata L →
      (e.after.usdc j < e.before.usdc j → j = e.call.keys 3 ∧ e.call.signed (e.call.keys 0)) ∧
      (e.before.usdc j < e.after.usdc j → j = c.ata (borrowerIn s) ∨ j = c.ata (lenderIn s) ∨ j = c.ata c.treasury ∧ ∃ t, a = .accept t)) ∧
    ∀ K, c.LoanAddress K → K ≠ L → Untouched c e.before e.after K := by
  rcases h.entry he with ⟨g, -⟩ | ⟨b, g, S, T, D, sg⟩
  · rw [ha] at g; cases g
  rw [ha] at g; cases g; subst hL
  have len := h.good.2.2.2
  obtain ⟨s, h1, -, h2, h3⟩ := D.changes (by rw [← S.known]; exact len) (by rw [← S.known, ← S.treasury]; exact T) (fun g => by rw [← S.known]; exact (sg g).2)
  rw [← S.ata] at h2 h3; rw [← S.treasury] at h2 h3
  refine ⟨s, h1, fun k k1 k2 k3 => ⟨fun g => ?_, (h2 k k1 k2 k3).2⟩, fun j j1 => ⟨fun g => ?_, (h3 j j1).2⟩, fun K hK ne => ?_⟩
  · obtain ⟨rfl, i⟩ := (h2 k k1 k2 k3).1 g; exact ⟨rfl, (sg i).1⟩
  · obtain ⟨i1, i2⟩ := (h3 j j1).1 g; exact ⟨i1, (sg i2).1⟩
  · have := D.others K (S.loans.mp hK) ne; unfold Untouched at this ⊢; rw [S.ata]; exact this

/-- **2. The exact amounts of every call.** For every person: the gain is what the table `payees` gives him, minus what the table `price` asks of the signer
(both in ../spec/Theorems.lean, a few lines each). For USDC: if the payer paid from his own USDC account. -/
theorem exact_amounts (h : History c l es) (he : e ∈ es) (ha : e.act = some a) (hL : loanOf e.call a = L) {k : Address} (hk : Person c k) :
    ∃ s, e.after.acc L = .loan s ∧ let w := view e.call e.before L
    (e.after.sol k : Int) - e.before.sol k =
      (gets (le k) .sol (payees (le c.treasury) w (read s) a) : Int) - (if k = e.call.keys 0 then costs .sol (price w a) else 0 : Nat) ∧
    ((paidCoin a = some .usdc → e.call.keys 3 = c.ata (e.call.keys 0)) → OwnAccount c k → (e.after.usdc (c.ata k) : Int) - e.before.usdc (c.ata k) =
      (gets (le k) .usdc (payees (le c.treasury) w (read s) a) : Int) - (if k = e.call.keys 0 then costs .usdc (price w a) else 0 : Nat)) := by
  rcases h.entry he with ⟨g, -⟩ | ⟨b, g, S, T, D, sg⟩
  · rw [ha] at g; cases g
  rw [ha] at g; cases g; subst hL
  have len := h.good.2.2.2
  obtain ⟨s, h1, h2, h3⟩ := D.amounts (k := k) (by rw [← S.known]; exact len) (by rw [← S.known, ← S.treasury]; exact T) (fun g => by rw [← S.known]; exact (sg g).2)
    (S.person.mp hk)
  have same : ∀ coin, (if le k = le (e.call.keys 0) then costs coin (price (view e.call e.before (loanOf e.call a)) a) else 0) =
      (if k = e.call.keys 0 then costs coin (price (view e.call e.before (loanOf e.call a)) a) else 0) := by
    intro coin
    by_cases f : a.free
    · have : costs coin (price (view e.call e.before (loanOf e.call a)) a) = 0 := by cases a <;> simp_all [Act.free, price, costs]
      simp [this]
    · have : le k = le (e.call.keys 0) ↔ k = e.call.keys 0 :=
        ⟨fun g => le_inj (by rw [len _ hk.1, len _ (sg f).2]) g, fun g => by rw [g]⟩
      simp [this]
  rw [same, ← S.treasury] at h2; rw [same, ← S.treasury, ← S.ata] at h3
  exact ⟨s, h1, h2, fun own ok => h3 own (S.own.mp ok)⟩

/-- **3. Nobody's USDC moves without permission.** If a USDC account other than the loan's own lost something in a successful call, then the first account
signed the call and is the holder of that account, or its delegate for at least what was taken. -/
theorem only_with_permission {H : Type} {J : actions.Host H} {w : H → Ledger} {h h' : H} {d : Slice U8} (N : Solana J c w) (hi : History c (w h) es)
    (run : actions.run J h d = ok (.Ok (), h')) (hd : said c d.val = some a) {j : Address} (hj : j ≠ c.ata (loanOf c a)) (less : (w h').usdc j < (w h).usdc j) :
    j = c.keys 3 ∧ c.signed (c.keys 0) ∧ ∃ t, (w h).acc j = .usdc t ∧ t.mayTake (c.keys 0) ((w h).usdc j - (w h').usdc j) := by
  obtain ⟨P, Q, -, len⟩ := hi.good
  obtain ⟨b, g, D, sg, -⟩ := run_is_step N P Q run
  rw [hd] at g; cases g
  obtain ⟨v, ms, s, st, -, -, F⟩ := D.step
  obtain ⟨_, _, _, _, C⟩ := D.changes len N.treasury_known fun g => N.signer_known _ (sg g)
  obtain ⟨rfl, -⟩ := (C j hj).1 less
  have f := F.usdc _ hj
  have q := drawn_le (source := c.keys 3) (j := c.keys 3) st
  obtain ⟨p1, t, p2, p3⟩ := paid_with_permission N P Q run hd (by omega)
  exact ⟨rfl, p1, t, p2, mayTake_less p3 (by omega)⟩

/-- **4. Who has what at any moment of any loan.** For every person: what he gained or lost through this loan is the `story` of the specification (Model.lean: the
stakes, the principal, the fee, the repayment, and who receives what at the end), except: what is still owed is not yet with its receiver; USDC that others sent
to the loan goes to the receiver of the USDC; and the maker has paid the SOL that lies in L beyond the owed, or gets it back with a refund. -/
theorem who_has_what (h : History c l es) (hL : c.LoanAddress L) (hs : l.acc L = .loan s) :
    ∃ payer, ((read s).phase = .repaid → ∃ e ∈ es, e.about L ∧ (∃ t b, e.act = some (.repay t b)) ∧ payer = le (e.call.keys 0)) ∧
    ∀ k, Person c k →
      solGain L k es = net (le k) .sol (story (le c.treasury) payer (read s)) +
        (if le k = (read s).maker then (strays L .sol es : Int) + (read s).solOwed - l.sol L else 0) -
        (if (read s).phase.final ∧ le k = (read s).receiver .sol then ((read s).solOwed : Int) else 0) ∧
      (OwnMoney L es → OwnAccount c k → usdcGain L (c.ata k) es = net (le k) .usdc (story (le c.treasury) payer (read s)) +
        (if (read s).phase.final ∧ le k = (read s).receiver .usdc then (strays L .usdc es : Int) - l.usdc (c.ata L) else 0)) := by
  obtain ⟨-, vl, w0, o, tr, lf, T⟩ := h.at hL hs
  obtain ⟨p, h1, h2⟩ := who_has_what_now lf vl
  refine ⟨p, fun g => ?_, fun k hk => ⟨?_, fun ow ok => ?_⟩⟩
  · obtain ⟨t, b, ms, g⟩ := h1 g; obtain ⟨e, e1, e2, e3, e4⟩ := T.real g; exact ⟨e, e1, e2, ⟨t, b, e3⟩, e4⟩
  · have q := h2 (le k) .sol
    have t := T.strays .sol
    have i : (view c l L).has .loan .sol = l.sol L := inside_view .sol
    simp only [i] at q
    rw [T.sol k hk, q, t]; push_cast; omega
  · have q := h2 (le k) .usdc
    have t := T.strays .usdc
    have i : (view c l L).has .loan .usdc = l.usdc (c.ata L) := inside_view .usdc
    simp only [i] at q
    rw [T.usdc ow k hk ok, q, t]; push_cast; rfl

/-- **5. Who gets what in the end.** When both sides are paid, everybody's real gain or loss is exactly the `story` of that ending. On top of it only: USDC that
others sent there goes to the receiver of the USDC, and the maker gets all SOL that others sent there and the deposit of U, less what L still holds. -/
theorem who_gets_what_really (h : History c l es) (hL : c.LoanAddress L) (hs : l.acc L = .loan s) (hf : (read s).phase.final) (hp : (read s).paid) :
    ∃ payer, ((read s).phase = .repaid → ∃ e ∈ es, e.about L ∧ (∃ t b, e.act = some (.repay t b)) ∧ payer = le (e.call.keys 0)) ∧
    ∀ k, Person c k →
      solGain L k es = net (le k) .sol (story (le c.treasury) payer (read s)) + (if le k = (read s).maker then (strays L .sol es : Int) - l.sol L else 0) ∧
      (OwnMoney L es → OwnAccount c k → usdcGain L (c.ata k) es = net (le k) .usdc (story (le c.treasury) payer (read s)) +
        (if le k = (read s).receiver .usdc then (strays L .usdc es : Int) - l.usdc (c.ata L) else 0)) := by
  obtain ⟨p, h1, h2⟩ := who_has_what h hL hs
  refine ⟨p, h1, fun k hk => ?_⟩
  obtain ⟨q1, q2⟩ := h2 k hk
  simpa [hf, hp.1] using And.intro q1 q2

/-- **6. Nothing in the deal ever changes.** What lies at a loan address was made by a successful `create`, signed by its maker, with exactly these
terms; and if somebody accepted, he signed an `accept` with exactly the same terms and is the second party. -/
theorem made_and_accepted (h : History c l es) (hL : c.LoanAddress L) (hs : l.acc L = .loan s) :
    (∃ e ∈ es, e.about L ∧ (∃ bump, e.act = some (.create (read s).id bump (read s).terms)) ∧ e.call.signed (e.call.keys 0) ∧
      (read s).maker = le (e.call.keys 0)) ∧
    ((read s).phase ≠ .opened ∧ (read s).phase ≠ .cancelled → ∃ e ∈ es, e.about L ∧ e.act = some (.accept (read s).terms) ∧ e.call.signed (e.call.keys 0) ∧
      (read s).taker = le (e.call.keys 0)) := by
  obtain ⟨-, vl, w0, o, tr, lf, T⟩ := h.at hL hs
  obtain ⟨s1, g1, g2, g3, g4, g5, -, g7⟩ := terms_never_change lf
  rw [vl] at g1; cases g1
  have sg : ∀ e ∈ es, ∀ a, e.act = some a → ¬ a.free → e.call.signed (e.call.keys 0) := by
    intro e he a ha f
    rcases h.entry he with ⟨g, -⟩ | ⟨b, g, -, -, -, i⟩
    · rw [ha] at g; cases g
    · rw [ha] at g; cases g; exact (i f).1
  constructor
  · obtain ⟨e, e1, e2, e3, e4, -⟩ := T.born
    exact ⟨e, e1, e2, ⟨o.bump, by rw [g2, g3]; exact e3⟩, sg e e1 _ e3 (by simp [Act.free]), g5.trans e4⟩
  · intro i; obtain ⟨ms, j⟩ := g7 i
    obtain ⟨e, e1, e2, e3, e4⟩ := T.real j
    exact ⟨e, e1, e2, by rw [g2]; exact e3, sg e e1 _ e3 (by simp [Act.free]), e4⟩

/-- **7. Accounts that `create` did not make never pass.** Every successful call except a create names an address where a successful create was made before.
(`not_a_loan` in Whole.lean says it for a single call: another owner, another length or a first byte 0 is always refused.) -/
theorem no_fakes {H : Type} {J : actions.Host H} {w : H → Ledger} {h h' : H} {d : Slice U8} (N : Solana J c w) (hi : History c (w h) es)
    (run : actions.run J h d = ok (.Ok (), h')) (hd : said c d.val = some a) (ha : ∀ id b t, a ≠ .create id b t) :
    ∃ e ∈ es, e.about (loanOf c a) ∧ ∃ id b t, e.act = some (.create id b t) := by
  obtain ⟨s, h1, h2, h3⟩ : ∃ s, (w h).acc (loanOf c a) = .loan s ∧ s.length = 129 ∧ number s 0 1 ≠ 0 := by
    by_contra g; push Not at g
    exact not_a_loan N hd ha (fun s hs => by by_cases l : s.length = 129 <;> [exact .inr (g s hs l); exact .inl l]) run
  have S : Stored c (loanOf c a) s := by
    rcases hi.good.2.1 _ s h1 with g | g | g
    · exact g
    · exact absurd h2 g
    · exact absurd g h3
  obtain ⟨⟨e, e1, e2, ⟨b, e3⟩, -⟩, -⟩ := made_and_accepted hi S.address h1
  exact ⟨e, e1, e2, _, _, _, e3⟩

/-! ## QUESTION 1: no funds are ever locked -/

/-- **8. The loan always holds what it owes.** Until both sides are paid L holds the SOL owed plus the rent minimum of the day of the `create`; until the USDC is
paid U exists and holds the USDC owed. (`Loan.holds` is the table of the design.) Before the end the SOL owed is the SOL of that table. -/
theorem always_enough (h : History c l es) (hL : c.LoanAddress L) (hs : l.acc L = .loan s) :
    (¬ (read s).paid → ∃ e ∈ es, e.about L ∧ (∃ id b t, e.act = some (.create id b t)) ∧ (read s).solOwed + e.call.rent ≤ l.sol L) ∧
    ((read s).usdcPaid = false → ∃ t, l.acc (c.ata L) = .usdc t ∧ (read s).holds .usdc ≤ t.amount) ∧
    ((read s).phase.final = false → (read s).solOwed = (read s).holds .sol ∧ (read s).usdcPaid = false) := by
  obtain ⟨-, vl, w0, o, tr, lf, T⟩ := h.at hL hs
  obtain ⟨s1, g1, g2, g3, g4⟩ := always_solvent lf
  rw [vl] at g1; cases g1
  refine ⟨fun i => ?_, fun i => ?_, g4⟩
  · obtain ⟨e, e1, e2, e3, -, e5⟩ := T.born
    have := g2 i; rw [e5] at this
    exact ⟨e, e1, e2, ⟨_, _, _, e3⟩, this⟩
  · obtain ⟨j1, j2⟩ := g3 i
    cases q : l.acc (c.ata L) with
    | usdc t => exact ⟨t, rfl, by simpa [view, World.has, q] using j2⟩
    | _ => simp [view, q] at j1

/-! In the next six theorems `CanDo` means: whoever sends exactly these data with these accounts, and the named signature if there is one, gets Ok from the program,
and the rent rule of the network accepts it. `least k` is the rent minimum of the account `k`. `Then`: it did exactly this one action, and the history goes on. -/

/-- **9. An open offer can always be cancelled** by its maker. Nothing else is needed. -/
theorem maker_can_cancel (h : History c l es) (hL : c.LoanAddress L) (hs : l.acc L = .loan s) (hp : (read s).phase = .opened) :
    CanDo least c l (askCancel L (makerOf s)) (Then c l es L .cancel) := by
  intro c' F
  obtain ⟨S, vl, -⟩ := h.at hL hs
  have k0 : c'.keys 0 = makerOf s := F.keys 0 _ rfl
  have k1 : c'.keys 1 = L := F.keys 1 _ rfl
  refine passes h hL hs F.same F.now F.rent rfl k1 ((cancel_iff vl).mpr ⟨hp, by rw [k0, maker_le]⟩) ⟨F.count, by rw [k0]; exact F.signed _ rfl⟩ ?_
  intro H J w x x' d N e hd run _
  subst e; exact cancel_kept N (F.same.possible h.good.1) ⟨s, by rw [k1]; exact hs, by rw [k1]; exact F.same.stored S⟩ hd run

/-- **10. From the deadline on the lender can always claim.** Nothing of the borrower is needed. -/
theorem lender_can_claim (h : History c l es) (hL : c.LoanAddress L) (hs : l.acc L = .loan s) (hp : (read s).phase = .active)
    (hd : (read s).deadline ≤ c.now) : CanDo least c l (askClaim L (lenderIn s)) (Then c l es L .claim) := by
  intro c' F
  obtain ⟨S, vl, -⟩ := h.at hL hs
  have k0 : c'.keys 0 = lenderIn s := F.keys 0 _ rfl
  have k1 : c'.keys 1 = L := F.keys 1 _ rfl
  refine passes h hL hs F.same F.now F.rent rfl k1 ((claim_iff vl).mpr ⟨hp, by rw [k0]; rfl, hd⟩) ⟨F.count, by rw [k0]; exact F.signed _ rfl⟩ ?_
  intro H J w x x' d N e hd run _
  subst e; exact claim_kept N (F.same.possible h.good.1) ⟨s, by rw [k1]; exact hs, by rw [k1]; exact F.same.stored S⟩ hd run

theorem repay_said {c : Call} (S : Stored c L s) (c' : Call) (U p f : Address) :
    said c' (askRepay L U p f s).data = some (.repay (read s).terms (read s).borrower) := by
  have hl := S.len
  have b1 : (bytes s 1 30).length = 30 := bytes_len (by omega)
  have b2 : (bytes s 47 32).length = 32 := bytes_len (by omega)
  set d := (askRepay L U p f s).data with hd
  have hd : d = 3#u8 :: (bytes s 1 30 ++ bytes s 47 32) := hd
  have len : d.length = 63 := by rw [hd]; simp [b1, b2]
  have e1 : bytes d 1 30 = bytes s 1 30 := by
    rw [hd, bytes, List.drop_succ_cons, List.drop_zero, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have e2 : bytes d 31 32 = bytes s 47 32 := by
    rw [hd, bytes, List.drop_succ_cons, List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append,
      List.take_of_length_le (by omega)]
  have e0 : number d 0 1 = 3 := by rw [hd]; simp [number, bytes, le]
  have n1 : number d 1 1 = number s 1 1 := by
    have x := number_bytes (s := d) (i := 1) (j := 0) (n := 30) (m := 1) (by omega); have y := number_bytes (s := s) (i := 1) (j := 0) (n := 30) (m := 1) (by omega)
    rw [e1, y] at x; exact x.symm
  have n2 : number d 2 1 = number s 2 1 := by
    have x := number_bytes (s := d) (i := 1) (j := 1) (n := 30) (m := 1) (by omega); have y := number_bytes (s := s) (i := 1) (j := 1) (n := 30) (m := 1) (by omega)
    rw [e1, y] at x; exact x.symm
  have t : terms d 1 = terms s 1 := terms_congr e1
  have b : number d 31 32 = number s 47 32 := by rw [number, e2, number]
  unfold said; rw [e0, len]; simp only [n1, n2, S.side, S.kind, and_self, ite_true, t, b]; rfl

/-- **11. Anybody can repay an active loan at any time**, also after the deadline as long as the lender has not claimed. The payer needs the money: SOL in his wallet,
or a USDC account that he may take it from. If USDC was lent, U must not be frozen. Nothing of the lender is needed. -/
theorem anybody_can_repay (h : History c l es) (hL : c.LoanAddress L) (hs : l.acc L = .loan s) (hp : (read s).phase = .active) {payer source : Address}
    (wallet : l.acc payer = .wallet) (rich : least payer + (if (read s).terms.lent = .sol then (read s).terms.R else 0) ≤ l.sol payer)
    (money : (read s).terms.lent = .usdc → ∃ t, l.acc source = .usdc t ∧ t.frozen = false ∧ t.mayTake payer (read s).terms.R ∧ (read s).terms.R ≤ t.amount)
    (free : (read s).terms.lent = .usdc → ∀ t, l.acc (c.ata L) = .usdc t → t.frozen = false) (small : least L ≤ l.sol L) :
    CanDo least c l (askRepay L (c.ata L) payer source s) (Then c l es L (.repay (read s).terms (read s).borrower)) := by
  intro c' F
  obtain ⟨S, vl, w0, o, tr, lf, -⟩ := h.at hL hs
  have k0 : c'.keys 0 = payer := F.keys 0 _ rfl
  have k1 : c'.keys 1 = L := F.keys 1 _ rfl
  have k2 : c'.keys 2 = c.ata L := F.keys 2 _ rfl
  have k3 : c'.keys 3 = source := F.keys 3 _ rfl
  have sg : c'.signed payer := F.signed _ rfl
  refine passes h hL hs F.same F.now F.rent (repay_said S c' _ _ _) k1 ((repay_iff lf vl _ _).mpr ⟨hp, rfl, rfl, fun g => ?_⟩)
    ⟨F.count, by rw [k0]; exact sg, by rw [k2, k1, F.same.ata], .inr ?_⟩ ?_
  · simp only [view]; split
    · exact free g.1 _ ‹_›
    · rfl
  · rw [k0, k3]; cases g : (read s).terms.lent with
    | sol => rw [ite_eq_left g] at rich; exact ⟨wallet, sg, by omega⟩
    | usdc => obtain ⟨t, t1, t2, t3, t4⟩ := money g; exact ⟨wallet, t, t1, t2, sg, t3, t4⟩
  · intro H J w x x' d N e hd run D
    subst e
    have P := signer_person N sg
    obtain ⟨_, _, a1, _⟩ := D.amounts (k := payer) (by rw [F.same.known]; exact h.good.2.2.2) N.treasury_known (fun _ => by rw [k0]; exact P.1) P
    refine repay_kept N (F.same.possible h.good.1) ⟨s, by rw [k1]; exact hs, by rw [k1]; exact F.same.stored S⟩ (said_inv hd).2.1 run (by rw [k1]; exact small) (.inr ?_)
    rw [k0] at a1 ⊢
    simp only [ite_true, payees, gets, price, costs, List.map_nil, List.sum_nil, List.map_cons, List.sum_cons, Nat.add_zero] at a1
    split at rich <;> rename_i g <;> simp only [g, ite_true, ite_false] at a1 <;> omega

/-- **12. After any ending the SOL side can be paid at once by anybody**, without any signature. Nobody's account and no freeze can stop it. The two rent conditions are
the network's: L keeps its minimum (true unless the rent rose, see 8), and the receiver ends with the minimum of a wallet (if anything is owed at all). -/
theorem sol_can_be_paid (h : History c l es) (hL : c.LoanAddress L) (hs : l.acc L = .loan s) (hf : (read s).phase.final)
    (small : (read s).solOwed + least L ≤ l.sol L)
    (receiver : (read s).solOwed = 0 ∨ least (addr ((read s).receiver .sol)) ≤ l.sol (addr ((read s).receiver .sol)) + (read s).solOwed) :
    CanDo least c l (askSol L (addr ((read s).receiver .sol))) (Then c l es L (.payOut .sol)) := by
  intro c' F
  obtain ⟨S, vl, w0, o, tr, lf, -⟩ := h.at hL hs
  have k0 : c'.keys 0 = L := F.keys 0 _ rfl
  have k1 : c'.keys 1 = addr ((read s).receiver .sol) := F.keys 1 _ rfl
  refine passes h hL hs F.same F.now F.rent rfl k0 ((payout_sol_iff lf vl).mpr hf) ⟨F.count, .inr k1⟩ ?_
  intro H J w x x' d N e hd run _
  subst e; exact pay_out_sol_kept N (F.same.possible h.good.1) (by rw [k0]; exact hs) (by rw [k0]; exact F.same.stored S) hd run (by rw [k0]; exact small) receiver

theorem works_of {k : Address} (hk : k.length = 32) (ne : k ≠ L) (h : UsdcWorks c l k) : (view c l L).works (le k) := by
  simp only [view, decide_eq_true_eq]; rw [addr_le hk]; exact ⟨ne, h⟩

/-- **13. After any ending the USDC side can be paid at once by anybody**, without any signature. If U holds USDC, U must not be frozen and the receiver's own USDC account must
work; nothing of anybody else is needed. -/
theorem usdc_can_be_paid (h : History c l es) (hL : c.LoanAddress L) (hs : l.acc L = .loan s) (hf : (read s).phase.final) {t : Token}
    (hu : l.acc (c.ata L) = .usdc t) (ok : t.amount ≠ 0 → t.frozen = false ∧ UsdcWorks c l (addr ((read s).receiver .usdc))) (small : least L ≤ l.sol L) :
    CanDo least c l (askUsdc L (c.ata (addr ((read s).receiver .usdc))) (c.ata L)) (Then c l es L (.payOut .usdc)) := by
  intro c' F
  obtain ⟨S, vl, -⟩ := h.at hL hs
  have k0 : c'.keys 0 = L := F.keys 0 _ rfl
  have k1 : c'.keys 1 = c.ata (addr ((read s).receiver .usdc)) := F.keys 1 _ rfl
  have k2 : c'.keys 2 = c.ata L := F.keys 2 _ rfl
  refine passes h hL hs F.same F.now F.rent rfl k0 ((payout_usdc_iff vl).mpr ⟨hf, by simp [view, hu], fun g => ?_⟩)
    ⟨F.count, by rw [k2, k0, F.same.ata], .inr (by rw [k1, F.same.ata])⟩ ?_
  · obtain ⟨g1, g2⟩ := ok (by simpa [view, World.has, hu] using g)
    refine ⟨by simp [view, hu, g1], ?_⟩
    rw [receiver_addr S.len] at g2; rw [receiver_le]
    exact works_of (receiver_len S.len _) ((S.receiver .usdc).2 _ hL).1 g2
  intro H J w x x' d N e hd run _
  subst e; exact pay_out_usdc_kept N (F.same.possible h.good.1) (by rw [k0]; exact hs) (by rw [k0]; exact F.same.stored S) hd run (by rw [k0]; exact small)

/-- **14. The rest of the SOL can always be refunded to the maker** once both sides are paid, by anybody, without any signature. The conditions are the network's: L keeps its
minimum, and the maker, if there is a rest for him, ends with the minimum of a wallet. -/
theorem rest_can_be_refunded (h : History c l es) (hL : c.LoanAddress L) (hs : l.acc L = .loan s) (hf : (read s).phase.final) (hp : (read s).paid)
    (small : least L ≤ c.rent) (maker : l.sol L ≤ c.rent ∨ least (makerOf s) ≤ l.sol (makerOf s) + (l.sol L - c.rent)) :
    CanDo least c l (askRefund L (makerOf s)) (Then c l es L .refund) := by
  intro c' F
  obtain ⟨S, vl, -⟩ := h.at hL hs
  have k0 : c'.keys 0 = L := F.keys 0 _ rfl
  have k1 : c'.keys 1 = makerOf s := F.keys 1 _ rfl
  refine passes h hL hs F.same F.now F.rent rfl k0 ((refund_iff vl).mpr ⟨hf, hp⟩) ⟨F.count, .inr (by rw [k1, maker_eq S])⟩ ?_
  intro H J w x x' d N e hd run _
  subst e
  exact refund_kept N (F.same.possible h.good.1) (by rw [k0]; exact hs) (by rw [k0]; exact F.same.stored S) hd run (by rw [k0, F.rent]; exact small)
    (by rw [maker_eq S, k0, F.rent]; exact maker)

/-- **15. There is always a way out.** From every moment of every loan everything can be taken out in at most four calls (`WayAsk`): a cancel by the maker or a
claim by the lender, then the two payouts and the refund, for which nobody has to sign. An offer at once; an active loan from its deadline on, even if nobody repays. Whatever others do in between, the same theorem holds again
at the next moment. The conditions, all outside of the program:
* `time`: the deadline of an active loan is there;
* `borrower`, `lender`, `free`: the USDC accounts of the two parties work, and Circle has not frozen U;
* `rich`: L holds the SOL owed and the present rent minimum. True by 8, unless the rent rose since the `create`; then the difference is missing, and anybody can send it;
* `wallets`, `small`: the wallets of the parties hold the rent minimum of a wallet, and L needs no more than the rent that the network tells.
If the USDC account of one party does not work, 12 to 14 say what the others can still do. -/
theorem always_a_way_out (h : History c l es) (hL : c.LoanAddress L) (hs : l.acc L = .loan s)
    (time : (read s).phase = .active → (read s).deadline ≤ c.now)
    (borrower : UsdcWorks c l (borrowerIn s)) (lender : UsdcWorks c l (lenderIn s)) (free : ∀ t, l.acc (c.ata L) = .usdc t → t.frozen = false)
    (rich : (read s).solOwed + c.rent ≤ l.sol L)
    (wallets : least (borrowerIn s) ≤ l.sol (borrowerIn s) ∧ least (lenderIn s) ≤ l.sol (lenderIn s)) (small : least L ≤ c.rent) :
    Out least L (borrowerIn s) (lenderIn s) es 4 c l := by
  have S := (h.at hL hs).1
  refine out_all ⟨⟨[], by simpa using h, by intro e he; cases he⟩, hL, hs, ⟨rfl, rfl⟩, rich, ⟨?_, ?_⟩, ?_, wallets, small⟩ time
  · exact works_of (bytes_len (by rw [S.len]; omega)) (S.borrower.2 L hL).1 borrower
  · exact works_of (bytes_len (by rw [S.len]; omega)) (S.lender.2 L hL).1 lender
  · simp only [view]; split
    · exact free _ ‹_›
    · rfl

/-- **16. When everything is out, everybody has what he should have**: 5 is true at that moment, nothing is left in U, and L holds at most the rent of the receipt. -/
theorem out_means_paid (d : AllDone L es c l) (hL : c.LoanAddress L) : ∃ s more payer, l.acc L = .loan s ∧ History c l (es ++ more) ∧ (read s).phase.final ∧ l.sol L ≤ c.rent ∧
    ((read s).phase = .repaid → ∃ e ∈ es ++ more, e.about L ∧ (∃ t b, e.act = some (.repay t b)) ∧ payer = le (e.call.keys 0)) ∧
    ∀ k, Person c k →
      solGain L k (es ++ more) = net (le k) .sol (story (le c.treasury) payer (read s)) + (if le k = (read s).maker then (strays L .sol (es ++ more) : Int) - l.sol L else 0) ∧
      (OwnMoney L (es ++ more) → OwnAccount c k → usdcGain L (c.ata k) (es ++ more) = net (le k) .usdc (story (le c.treasury) payer (read s)) +
        (if le k = (read s).receiver .usdc then (strays L .usdc (es ++ more) : Int) else 0)) := by
  obtain ⟨s, h1, h2, h3, h4, h5, more, h6, -⟩ := d
  obtain ⟨p, h8, h7⟩ := who_gets_what_really h6 hL h1 h2 h3
  have u : l.usdc (c.ata L) = 0 := by unfold Ledger.usdc; split <;> [(rename_i t g; exact absurd g (h4 t)); rfl]
  exact ⟨s, more, p, h1, h6, h2, h5, h8, fun k hk => by simpa [u] using h7 k hk⟩

end Code
