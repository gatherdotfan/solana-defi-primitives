import Main
import Examples
/-!
# Whole lives on the model network: four kinds of loans, three endings

A small town: person 1 borrows, person 2 lends, person 9 is the treasury. Every one has 10 SOL and 1000 USDC. The loan address is `a 200 50`; it is
unused, and its USDC account U is there and empty. The network is `machine` of `Network.lean`. Every call in these lives runs the translated Rust on it.

`every_life`: whoever makes the offer, whichever coin is lent, and however it ends: the calls run one after the other, at the end everything is out, and everybody has exactly
what he should have.
-/
open Aeneas Aeneas.Std Result loan_core SoloLoan

namespace Code

/-! ## The town -/

/-- The call that sends `q` at the time `t`. -/
def city (t : I64) (q : Ask) : Call where
  count := q.accounts.length
  keys i := (q.accounts.getD i none).getD (a 1#u8 0#u8)
  signed k := q.signer = some k
  ata k := 100#u8 :: k.tail
  derive _ _ bump := if bump = 255 then some (a 200#u8 50#u8) else none
  canonical _ _ := (a 200#u8 50#u8, 255)
  treasury := a 1#u8 9#u8
  known k := k = a 1#u8 1#u8 ∨ k = a 1#u8 2#u8 ∨ k = a 1#u8 9#u8
  now := t.val
  rent := 1788720

abbrev theLoan : Address := a 200#u8 50#u8

theorem city_loans {t : I64} {q : Ask} {k : Address} (h : (city t q).LoanAddress k) : k = theLoan := by
  obtain ⟨m, i, b, -, e⟩ := h
  simp only [city] at e; split at e
  · exact (Option.some.inj e).symm
  · cases e
theorem city_loan (t : I64) (q : Ask) : (city t q).LoanAddress theLoan := ⟨a 1#u8 1#u8, 0, 255, .inl rfl, by simp [city]⟩

/-- A sensible ask: real addresses, and only the three persons sign. -/
structure Sensible (q : Ask) : Prop where
  few : q.accounts.length ≤ 100
  keys : ∀ k, some k ∈ q.accounts → k.length = 32
  signer : ∀ k, q.signer = some k → k = a 1#u8 1#u8 ∨ k = a 1#u8 2#u8 ∨ k = a 1#u8 9#u8

theorem city_sane (t : I64) {q : Ask} (Q : Sensible q) : Sane (city t q) where
  count := usize_of _ (by have := Q.few; simp only [city]; omega)
  keys i := by
    simp only [city, List.getD_eq_getElem?_getD]
    cases e : q.accounts[i]? with
    | none => simp
    | some x =>
      cases x with
      | none => simp
      | some k => exact Q.keys k (List.mem_of_getElem? e)
  ata k h := by simp [city, h]
  canonical m id _ := by simp only [city]; exact ⟨by simp, ⟨255#u8, by simp⟩, by simp⟩
  treasury := by simp [city]
  now := ⟨t, rfl⟩
  rent := ⟨1788720#u64, by simp [city]⟩
  signer_known := Q.signer
  treasury_known := .inr (.inr rfl)
  quiet k h := by
    rw [city_loans h]
    constructor <;> intro g <;> rcases Q.signer _ g with g | g | g <;> simp [city, a] at g
  treasury_apart k h := by rw [city_loans h]; simp [city, a]

theorem city_same (t t' : I64) (q q' : Ask) : Same (city t q) (city t' q') := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem city_fits (t : I64) (q0 q : Ask) : Fits q (city t q0) (city t q) :=
  ⟨city_same .., rfl, rfl, rfl, fun i k e => by simp [city, List.getD_eq_getElem?_getD, e], fun _ e => e⟩

noncomputable def town : Ledger :=
  (((((((nothing.put (a 1#u8 1#u8) 10000000000 .wallet).put (a 1#u8 2#u8) 10000000000 .wallet).put (a 1#u8 9#u8) 10000000000 .wallet).put
    (a 100#u8 1#u8) 2039280 (tokens (a 1#u8 1#u8) 1000000000)).put (a 100#u8 2#u8) 2039280 (tokens (a 1#u8 2#u8) 1000000000)).put
    (a 100#u8 9#u8) 2039280 (tokens (a 1#u8 9#u8) 1000000000)).put (a 100#u8 50#u8) 2039280 (tokens theLoan 0))

theorem town_holds : Holds town := by
  refine (((((((holds_nothing.put _ ?_ ?_).put _ ?_ ?_).put _ ?_ ?_).put _ ?_ ?_).put _ ?_ ?_).put _ ?_ ?_).put _ ?_ ?_) <;> simp [tokens]

theorem town_loan : town.acc theLoan = .wallet := by simp [town, nothing, Ledger.put, set]

theorem town_possible (t : I64) (q : Ask) : Possible (city t q) town where
  fits := by
    refine Ledger.Below.fits (((((((below_nothing.put _ _ _).put _ _ _).put _ _ _).put _ _ _).put _ _ _).put _ _ _).put _ _ _) ?_ ?_ <;> simp [tokens, Account.usdc']
  kind k h := by rw [city_loans h]; exact .inl town_loan
  own k t h e := by
    rw [city_loans h] at e ⊢; simp [city, a, town, Ledger.put, set, tokens] at e; subst e; simp [a]

theorem town_history (t : I64) (q : Ask) : History (city t q) town [] := by
  refine .start (town_possible t q) (by simp [city]) ?_ ?_ ?_
  · rintro k (rfl | rfl | rfl) <;> simp
  · intro k s h; exfalso; revert h; simp only [town, nothing, Ledger.put, set, tokens]; repeat' split
    all_goals simp
  · intro L h; rw [city_loans h]; exact town_loan

/-! ## Calls on the model network -/

/-- The rent minimum of the loan, of a USDC account and of a wallet. -/
def fees (k : Address) : Nat := if k = theLoan then 1788720 else if k.head? = some 100#u8 then 2039280 else 890880

/-- This line of the history is a run of the translated Rust on the model network, and the rent rule accepts it. -/
def OnMachine (e : Entry) : Prop := ∃ (t : I64) (q : Ask) (S : Sane (city t q)) (holds : Holds e.before) (d : Slice U8) (h' : Machine),
  e.call = city t q ∧ d.val = q.data ∧ actions.run (machine (city t q) S) ⟨e.before, true, holds⟩ d = ok (.Ok (), h') ∧ h'.ledger = e.after ∧ RentRule fees e.before e.after

/-- Person 1 repays; whoever pays USDC pays from his own account; the offer was made in the town. -/
def Own (e : Entry) : Prop := (∀ t b, e.act = some (.repay t b) → e.call.keys 0 = a 1#u8 1#u8) ∧
  ((∃ b, e.act = some b ∧ paidCoin b = some .usdc) → e.call.keys 3 = e.call.ata (e.call.keys 0)) ∧ (∀ id b t, e.act = some (.create id b t) → e.before = town)

/-- One life on the model network so far: every line is a run of the program on it, or only time passed. -/
structure Story (t : I64) (q : Ask) (l : Ledger) (es : List Entry) : Prop where
  hist : History (city t q) l es
  holds : Holds l
  runs : ∀ e ∈ es, e.act ≠ none → OnMachine e
  quiet : ∀ e ∈ es, e.act = none → e.after = e.before
  own : ∀ e ∈ es, Own e

variable {t : I64} {q0 q : Ask} {l l' : Ledger} {es : List Entry} {s : List U8}

theorem slice_of (d : List U8) (h : d.length ≤ 100) : ∃ x : Slice U8, x.val = d := by
  obtain ⟨n, hn⟩ := usize_of d.length (by omega)
  exact ⟨(Array.make n d hn.symm).to_slice, by simp [Array.to_slice, Array.make]⟩

theorem own_none {c : Call} : Own ⟨c, none, l, l⟩ := ⟨by simp, by simp, by simp⟩

/-- One call: if it passes, it runs on the machine, and the life goes on. -/
theorem Story.play {G : Ledger → Prop} (A : Story t q0 l es) (Q : Sensible q) (hq : q.data.length ≤ 100) (P : Passes fees (city t q) l q.data G)
    (own : ∀ b l', said (city t q) q.data = some b → Own ⟨city t q, some b, l, l'⟩) :
    ∃ l' b, G l' ∧ said (city t q) q.data = some b ∧ Did (city t q) l l' (loanOf (city t q) b) ((city t q).keys 3) ((city t q).keys 0) b ∧
      Story t q l' (es ++ [⟨city t q0, none, l, l⟩, ⟨city t q, some b, l, l'⟩]) := by
  have S := city_sane t Q
  obtain ⟨d, hd⟩ := slice_of q.data hq
  obtain ⟨h', R, rr, g⟩ := P Machine (machine _ S) Machine.ledger (fun h => h.early = true) ⟨l, true, A.holds⟩ d (machine_solana _ S) (machine_live _ S) rfl rfl hd
  have Hq := A.hist.quiet (city_same t t q0 q) rfl rfl
  obtain ⟨P, C, -⟩ := Hq.good
  obtain ⟨b, hb, D, -⟩ := run_is_step (h := (⟨l, true, A.holds⟩ : Machine)) (machine_solana _ S) P C R
  have N := History.call Hq (machine_solana _ S) rfl R
  rw [hb] at N; rw [hd] at hb
  refine ⟨h'.ledger, b, g, hb, D, by simpa using N, h'.holds, ?_, ?_, ?_⟩
  · intro e he i; rcases List.mem_append.mp he with he | he
    · exact A.runs e he i
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl
      · exact absurd rfl i
      · exact ⟨t, q, S, A.holds, d, h', rfl, hd, R, rfl, rr⟩
  · intro e he i; rcases List.mem_append.mp he with he | he
    · exact A.quiet e he i
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl
      · rfl
      · cases i
  · intro e he; rcases List.mem_append.mp he with he | he
    · exact A.own e he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl
      · exact own_none
      · exact own b _ hb

/-- Time passes. -/
theorem Story.wait (A : Story t q0 l es) {t' : I64} (h : t.val ≤ t'.val) : Story t' q0 l (es ++ [⟨city t q0, none, l, l⟩]) := by
  obtain ⟨P, -, r, -⟩ := A.hist.good
  have S := city_same t t' q0 q0
  refine ⟨.others A.hist ⟨S, h, r, fun _ _ g _ => g, fun _ _ g => .inl g, fun _ _ g => g, fun _ _ => le_refl _, fun _ t _ g => ⟨le_refl _, t, g, le_refl _⟩, S.possible P⟩,
    A.holds, ?_, ?_, ?_⟩
  · intro e he i; rcases List.mem_append.mp he with he | he
    · exact A.runs e he i
    · rw [List.mem_singleton.mp he] at i; exact absurd rfl i
  · intro e he i; rcases List.mem_append.mp he with he | he
    · exact A.quiet e he i
    · rw [List.mem_singleton.mp he]
  · intro e he; rcases List.mem_append.mp he with he | he
    · exact A.own e he
    · rw [List.mem_singleton.mp he]; exact own_none

/-- No stray USDC in these lives. -/
theorem Story.no_strays (A : Story t q0 l es) : strays theLoan .usdc es = 0 := by
  have key : ∀ es : List Entry, (∀ e ∈ es, e.act = none → e.after = e.before) → (∀ e ∈ es, Own e) → (∀ e ∈ es, e.act ≠ none → OnMachine e) →
      strays theLoan .usdc es = 0 := by
    intro es
    induction es using List.reverseRecOn with
    | nil => intros; rfl
    | append_singleton es e ih =>
      intro h1 h2 h3
      have i := ih (fun x hx => h1 x (by simp [hx])) (fun x hx => h2 x (by simp [hx])) (fun x hx => h3 x (by simp [hx]))
      have e1 := h1 e (by simp); have e2 := h2 e (by simp); have e3 := h3 e (by simp)
      unfold strays at i ⊢; rw [List.foldl_append, List.foldl_cons, List.foldl_nil, i]
      cases ha : e.act with
      | none => simp only [e1 ha]; omega
      | some b =>
        simp only; split
        · cases b with
          | create id bu t =>
            obtain ⟨t', q', -, -, -, -, hc, -⟩ := e3 (by simp [ha])
            simp only [inside, e2.2.2 id bu t ha, hc]
            simp [city, a, town, Ledger.usdc, Ledger.put, set, tokens]
          | payOut coin => cases coin <;> rfl
          | _ => rfl
        · rfl
  exact key es A.quiet A.own A.runs

/-! ## The people -/

/-- The three persons still have their accounts and at least `x` of each coin. -/
def Folk (l : Ledger) (x : Nat) : Prop := ∀ y : U8, y = 1#u8 ∨ y = 2#u8 ∨ y = 9#u8 → l.acc (a 1#u8 y) = .wallet ∧ x ≤ l.sol (a 1#u8 y) ∧
  ∃ t, l.acc (a 100#u8 y) = .usdc t ∧ t.holder = a 1#u8 y ∧ t.frozen = false ∧ t.delegate = none ∧ x ≤ t.amount

theorem town_folk : Folk town 1000000000 := by
  rintro y (rfl | rfl | rfl) <;> simp [town, Ledger.put, set, tokens]

theorem settle_kind {c : Call} {L source k : Address} : ∀ (ms : List Move) (l : Ledger),
    (∀ x, l.acc k = .usdc x → ∃ y, (settle c L source ms l).acc k = .usdc y ∧ y.holder = x.holder ∧ y.frozen = x.frozen ∧ (x.delegate = none → y.delegate = none)) ∧
    ((∀ x, l.acc k ≠ .usdc x) → (settle c L source ms l).acc k = l.acc k) := by
  intro ms; induction ms with
  | nil => intro l; exact ⟨fun x h => ⟨x, h, rfl, rfl, id⟩, fun _ => rfl⟩
  | cons m ms ih =>
    intro l
    have one : (∀ x, l.acc k = .usdc x → ∃ y, (carry c L source l m).acc k = .usdc y ∧ y.holder = x.holder ∧ y.frozen = x.frozen ∧ (x.delegate = none → y.delegate = none)) ∧
        ((∀ x, l.acc k ≠ .usdc x) → (carry c L source l m).acc k = l.acc k) := by
      have u : ∀ f t p z, (∀ x, l.acc k = .usdc x → ∃ y, (l.payUsdc f t p z).acc k = .usdc y ∧ y.holder = x.holder ∧ y.frozen = x.frozen ∧ (x.delegate = none → y.delegate = none)) ∧
          ((∀ x, l.acc k ≠ .usdc x) → (l.payUsdc f t p z).acc k = l.acc k) := by
        intro f t p z; obtain ⟨g1, g2⟩ := payUsdc_kind l f t p k z
        exact ⟨fun x h => by obtain ⟨y, i1, i2, i3, -, i5⟩ := g1 x h; exact ⟨y, i1, i2, i3, i5⟩, g2⟩
      have z : (∀ x, l.acc k = .usdc x → ∃ y, l.acc k = .usdc y ∧ y.holder = x.holder ∧ y.frozen = x.frozen ∧ (x.delegate = none → y.delegate = none)) ∧
          ((∀ x, l.acc k ≠ .usdc x) → l.acc k = l.acc k) := ⟨fun x h => ⟨x, h, rfl, rfl, id⟩, fun _ => rfl⟩
      unfold carry; split
      · exact z
      · split <;> first | exact z | exact u _ _ _ _
    obtain ⟨i1, i2⟩ := ih (carry c L source l m)
    refine ⟨fun x h => ?_, fun h => ?_⟩
    · obtain ⟨y, y1, y2, y3, y4⟩ := one.1 x h; obtain ⟨z, z1, z2, z3, z4⟩ := i1 y y1
      exact ⟨z, z1, z2.trans y2, z3.trans y3, fun g => z4 (y4 g)⟩
    · have := one.2 h; rw [settle, List.foldl]; exact (i2 (by rw [this]; exact h)).trans this

theorem city_person {y : U8} (hy : y = 1#u8 ∨ y = 2#u8 ∨ y = 9#u8) : Person (city t q) (a 1#u8 y) := by
  refine ⟨by rcases hy with rfl | rfl | rfl <;> simp [city], fun K hK => ?_⟩
  rw [city_loans hK]; simp [city, a]

theorem city_own {y : U8} (hy : y = 1#u8 ∨ y = 2#u8 ∨ y = 9#u8) : OwnAccount (city t q) (a 1#u8 y) := by
  rintro k (h | h) e
  · rcases h with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp_all [city, a]
  · rw [city_loans h] at e; rcases hy with rfl | rfl | rfl <;> simp [city, a] at e

/-- A call takes at most its price from anybody and breaks nobody's account. -/
theorem Folk.after {b : Act} {who source : Address} {x z : Nat} (F : Folk l x) (D : Did (city t q) l l' theLoan source who b) (kw : ¬ b.free → (city t q).known who)
    (len : ∀ k, (city t q).known k → k.length = 32) (h1 : costs .sol (price (view (city t q) l theLoan) b) ≤ z) (h2 : costs .usdc (price (view (city t q) l theLoan) b) ≤ z) :
    Folk l' (x - z) := by
  intro y hy
  obtain ⟨f1, f2, t1, f3, f4, f5, f6, f7⟩ := F y hy
  obtain ⟨v, ms, s, st, -, eq, Fl⟩ := D.step
  have n1 : a 1#u8 y ≠ theLoan := by simp
  have n2 : a 100#u8 y ≠ theLoan := by simp
  have u : (city t q).ata theLoan = a 100#u8 50#u8 := rfl
  have n3 : a 1#u8 y ≠ a 100#u8 50#u8 := by simp
  have n4 : a 100#u8 y ≠ a 100#u8 50#u8 := by rcases hy with rfl | rfl | rfl <;> simp
  have acc : ∀ k, k ≠ theLoan → k ≠ a 100#u8 50#u8 → l'.acc k = (settle (city t q) theLoan source ms l).acc k := by
    intro k k1 k2; rw [eq]; simp only [Code.after, Ledger.write, set_ne _ _ k1]; split
    · simp only [Ledger.gone, u, set_ne _ _ k2]
    · rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [acc _ n1 n3, (settle_kind ms l).2 (by rw [f1]; simp), f1]
  · obtain ⟨_, _, g, _⟩ := D.amounts len (.inr (.inr rfl)) kw (city_person hy)
    split at g <;> omega
  · obtain ⟨t2, g1, g2, g3, g4⟩ := (settle_kind (c := city t q) (L := theLoan) (source := source) ms l).1 t1 f3
    refine ⟨t2, by rw [acc _ n2 n4, g1], g2.trans f4, g3.trans f5, g4 f6, ?_⟩
    have f := Fl.usdc (a 100#u8 y) (by rw [u]; exact n4)
    have i := drawn_le (source := source) (j := a 100#u8 y) st
    have j1 : l.usdc (a 100#u8 y) = t1.amount := by simp [Ledger.usdc, f3]
    have j2 : l'.usdc (a 100#u8 y) = t2.amount := by simp [Ledger.usdc, acc _ n2 n4, g1]
    omega

/-! ## The calls of one life -/

/-- The terms: 1000000 against 2000000, 1100000 back, 600 seconds. The fee is 10000. -/
def deal (side : Side) (lent : Coin) : Terms := ⟨side, lent, 1000000, 2000000, 1100000, 600⟩
def sideByte : Side → U8 | .borrower => 0#u8 | .lender => 1#u8
def coinByte : Coin → U8 | .sol => 0#u8 | .usdc => 1#u8
def dealBytes (side : Side) (lent : Coin) : List U8 := sideByte side :: coinByte lent :: (toBytes 8 1000000 ++ toBytes 8 2000000 ++ toBytes 8 1100000 ++ toBytes 4 600)
/-- The person on a side: 1 borrows, 2 lends. -/
def person : Side → Address | .borrower => a 1#u8 1#u8 | .lender => a 1#u8 2#u8
def account : Side → Address | .borrower => a 100#u8 1#u8 | .lender => a 100#u8 2#u8

def askCreate (side : Side) (lent : Coin) : Ask :=
  ⟨0#u8 :: (toBytes 8 7 ++ dealBytes side lent), some (person side), [some (person side), some theLoan, some (a 100#u8 50#u8), some (account side), none, none]⟩
def askAccept (side : Side) (lent : Coin) : Ask :=
  ⟨2#u8 :: dealBytes side lent, some (person side.other), [some (person side.other), some theLoan, some (a 100#u8 50#u8), some (account side.other),
    some (match lent with | .sol => a 1#u8 1#u8 | .usdc => a 100#u8 1#u8), some (match lent with | .sol => a 1#u8 9#u8 | .usdc => a 100#u8 9#u8), none, none]⟩

theorem create_sensible (side : Side) (lent : Coin) : Sensible (askCreate side lent) :=
  ⟨by simp [askCreate], by simp [askCreate]; cases side <;> simp [person, account], by simp [askCreate]; cases side <;> simp [person]⟩
theorem accept_sensible (side : Side) (lent : Coin) : Sensible (askAccept side lent) :=
  ⟨by simp [askAccept], by simp [askAccept]; cases side <;> cases lent <;> simp [person, account, Side.other], by simp [askAccept]; cases side <;> simp [person, Side.other]⟩

theorem create_said (side : Side) (lent : Coin) : said (city t (askCreate side lent)) (askCreate side lent).data = some (.create 7 255 (deal side lent)) := by
  cases side <;> cases lent <;> (simp only [said, city]; decide)
theorem accept_said (side : Side) (lent : Coin) : said (city t (askAccept side lent)) (askAccept side lent).data = some (.accept (deal side lent)) := by
  cases side <;> cases lent <;> (simp only [said, city]; decide)

theorem city_len : ∀ k, (city t q).known k → k.length = 32 := by rintro k (rfl | rfl | rfl) <;> simp

/-- U is not frozen. -/
def Free (l : Ledger) : Prop := ∀ x, l.acc (a 100#u8 50#u8) = .usdc x → x.frozen = false

theorem free_view : (view (city t q) l theLoan).frozen = false ↔ Free l := by
  have u : (city t q).ata theLoan = a 100#u8 50#u8 := rfl
  simp only [view, u, Free]; cases l.acc (a 100#u8 50#u8) <;> simp

/-- What a call leaves: the new loan is what the program decided, and U is as free as before. -/
theorem did_loan {b : Act} {who source : Address} (D : Did (city t q) l l' theLoan source who b) : ∃ s ms, l'.acc theLoan = .loan s ∧
    rule (le (a 1#u8 9#u8)) (view (city t q) l theLoan) (le who) b = some (read s, ms) ∧ (Free l → Free l') := by
  obtain ⟨v, ms, s, st, hv, -, -⟩ := D.step
  obtain ⟨s', h1, -⟩ := D.sound
  obtain ⟨r, r1, r2, -, -, -, r3, -⟩ := step_spec st
  have vl : v.loan = some (read s') := by
    have : (view (city t q) l' theLoan).loan = some (read s') := by simp only [view, h1]
    rw [hv] at this; unfold tidy at this; split at this <;> exact this
  rw [vl] at r2; cases r2
  refine ⟨s', ms, h1, r1, fun F => (free_view (t := t) (q := q)).mp ?_⟩
  rw [hv]; unfold tidy; split
  · rfl
  · rw [r3]; exact free_view.mpr F

/-- The new offer, as the program must store it. -/
def offer (side : Side) (lent : Coin) : Loan :=
  { phase := .opened, terms := deal side lent, deadline := 0, endedAt := 0, borrower := le (person side), lender := le (person side), id := 7, bump := 255, usdcPaid := false, solOwed := if (deal side lent).coinOf side = .sol then (deal side lent).stake side else 0 }

/-- The offer is made. -/
theorem life_create (t : I64) (side : Side) (lent : Coin) : ∃ l es s, Story t (askCreate side lent) l es ∧ l.acc theLoan = .loan s ∧ Folk l 990000000 ∧ Free l ∧
    read s = offer side lent := by
  have A : Story t (askCreate side lent) town [] := ⟨town_history _ _, town_holds, by simp, by simp, by simp⟩
  have hd := create_said (t := t) side lent
  have Q := create_sensible side lent
  have k0 : (city t (askCreate side lent)).keys 0 = person side := rfl
  have k1 : (city t (askCreate side lent)).keys 1 = theLoan := rfl
  have k3 : (city t (askCreate side lent)).keys 3 = account side := rfl
  have x : (view (city t (askCreate side lent)) town theLoan).loan = none := by simp only [view, town_loan]
  have x2 : (view (city t (askCreate side lent)) town theLoan).u = some ⟨0, 2039280⟩ := by simp [view, city, a, town, Ledger.put, set, tokens]
  have x3 : (view (city t (askCreate side lent)) town theLoan).frozen = false := by simp [view, city, a, town, Ledger.put, set, tokens]
  have x4 : (view (city t (askCreate side lent)) town theLoan).rent = 1788720 := rfl
  have x5 : (view (city t (askCreate side lent)) town theLoan).sol = 0 := by simp [view, town, nothing, Ledger.put, set]
  have f0 : Free town := by intro x h; simp [town, Ledger.put, set, tokens] at h; subst h; rfl
  have p0 : town.acc (person side) = .wallet ∧ town.sol (person side) = 10000000000 ∧ town.acc (account side) = tokens (person side) 1000000000 := by
    cases side <;> simp [person, account, town, Ledger.put, set]
  have c1 : costs .sol (price (view (city t (askCreate side lent)) town theLoan) (.create 7 255 (deal side lent))) ≤ 10000000 ∧
      costs .usdc (price (view (city t (askCreate side lent)) town theLoan) (.create 7 255 (deal side lent))) ≤ 10000000 := by
    simp only [price, x4, x5]; cases side <;> cases lent <;> decide
  have P : Passes fees (city t (askCreate side lent)) town (askCreate side lent).data fun _ => True := by
    intro H J w early h d N V E e hdd
    have hd' : said (city t (askCreate side lent)) d.val = some (.create 7 255 (deal side lent)) := by rw [hdd]; exact hd
    obtain ⟨P, C, -⟩ := (town_history t (askCreate side lent)).good
    rw [← e] at P C
    obtain ⟨h', R⟩ := step_runs (s := []) N V P E hd' (.inr (by rw [e]; exact town_loan)) (by
        rw [e]; exact (create_iff x _).mpr ⟨by rw [x2]; rfl, by show 1000000 + SoloLoan.fee 1000000 < 2 ^ 64; decide, fun _ => x3⟩)
      ⟨rfl, rfl, rfl, rfl, by rw [e, k0]; exact p0.1, by
          rw [e, k0, k1, p0.2.1]; have : town.sol theLoan = 0 := x5
          rw [this]; show 1788720 - 0 + (if (deal side lent).coinOf side = .sol then (deal side lent).stake side else 0) ≤ 10000000000
          cases side <;> cases lent <;> decide,
        fun g => .inr ⟨by rw [e, k0]; exact p0.1, ⟨person side, 1000000000, false, none, person side⟩, by rw [e, k3]; exact p0.2.2, rfl, rfl, rfl,
          by show (deal side lent).stake side ≤ 1000000000; cases side <;> cases lent <;> decide⟩⟩
    refine ⟨h', R, ?_, trivial⟩
    obtain ⟨b, hb, D, -⟩ := run_is_step N P C R
    rw [hd'] at hb; cases hb
    rw [e] at D
    have F := Folk.after town_folk D (fun _ => Q.signer _ rfl) city_len c1.1 c1.2
    have K := create_kept (least := fees) N P hd' R (by rw [k1]; show fees theLoan ≤ 1788720; simp [fees]) (.inr (by
      rw [k0]; have := (F 1#u8 (.inl rfl)).2.1; have := (F 2#u8 (.inr (.inl rfl))).2.1
      cases side <;> simp only [person] <;> simp [fees, a] <;> simp [a] at * <;> omega))
    rwa [e] at K
  obtain ⟨l, b, -, hb, D, A'⟩ := A.play Q (by cases side <;> cases lent <;> decide) P (by
    intro b l' hb; rw [hd] at hb; cases hb
    exact ⟨by simp, fun _ => by cases side <;> rfl, by simp⟩)
  rw [hd] at hb; cases hb
  have D : Did (city t (askCreate side lent)) town l theLoan _ _ (.create 7 255 (deal side lent)) := D
  obtain ⟨s, ms, h1, h2, h3⟩ := did_loan D
  refine ⟨l, _, s, A', h1, Folk.after town_folk D (fun _ => Q.signer _ rfl) city_len c1.1 c1.2, h3 f0, ?_⟩
  simp only [rule, x, x2] at h2; split at h2
  · simp only [Option.some.injEq, Prod.mk.injEq] at h2; rw [← h2.1, k0]; rfl
  · cases h2

/-- While not everything is paid, L holds what it owes and its rent. -/
theorem Story.rich (A : Story t q l es) (hs : l.acc theLoan = .loan s) (hp : ¬ (read s).paid) : (read s).solOwed + 1788720 ≤ l.sol theLoan := by
  obtain ⟨e, e1, -, ⟨id, b, x, e2⟩, e3⟩ := (always_enough A.hist (city_loan t q) hs).1 hp
  obtain ⟨t', q', -, -, -, -, g, -⟩ := A.runs e e1 (by rw [e2]; simp)
  rw [g] at e3; exact e3

theorem folk_works {x : Nat} (F : Folk l x) {y : U8} (hy : y = 1#u8 ∨ y = 2#u8 ∨ y = 9#u8) : UsdcWorks (city t q) l (a 1#u8 y) := by
  obtain ⟨-, -, x, h1, h2, h3, -⟩ := F y hy; exact ⟨x, h1, h2, h3⟩

theorem folk_view {x : Nat} (F : Folk l x) {y : U8} (hy : y = 1#u8 ∨ y = 2#u8 ∨ y = 9#u8) : (view (city t q) l theLoan).works (le (a 1#u8 y)) :=
  works_of (by simp) (by simp) (folk_works F hy)

/-- The offer is accepted. -/
theorem life_accept {side : Side} {lent : Coin} (ht : t.val + 600 < 2 ^ 63) (A : Story t q0 l es) (hs : l.acc theLoan = .loan s) (F : Folk l 990000000) (Fr : Free l)
    (hr : read s = offer side lent) :
    ∃ l' es' s', Story t (askAccept side lent) l' es' ∧ l'.acc theLoan = .loan s' ∧ Folk l' 980000000 ∧ Free l' ∧ (read s').phase = .active ∧
      (read s').terms = deal side lent ∧ (read s').borrower = le (a 1#u8 1#u8) ∧ (read s').lender = le (a 1#u8 2#u8) ∧ (read s').deadline = t.val + 600 ∧ (read s').usdcPaid = false := by
  have hd := accept_said (t := t) side lent
  have Q := accept_sensible side lent
  have k0 : (city t (askAccept side lent)).keys 0 = person side.other := rfl
  have k1 : (city t (askAccept side lent)).keys 1 = theLoan := rfl
  have k3 : (city t (askAccept side lent)).keys 3 = account side.other := rfl
  have hf : Fits (askAccept side lent) (city t q0) (city t (askAccept side lent)) := city_fits _ _ _
  obtain ⟨S, vl, w0, o, tr, lf, T⟩ := A.hist.at (city_loan t q0) hs
  have rich := A.rich hs (by rw [hr]; simp [Loan.paid, offer])
  have who : ∀ x, x = side → l.acc (person x.other) = .wallet ∧ 990000000 ≤ l.sol (person x.other) ∧
      ∃ t, l.acc (account x.other) = .usdc t ∧ t.holder = person x.other ∧ t.frozen = false ∧ t.delegate = none ∧ 990000000 ≤ t.amount := by
    intro x _; cases x
    · exact F _ (.inr (.inl rfl))
    · exact F _ (.inl rfl)
  obtain ⟨p1, p2, tok, p3, p4, p5, p6, p7⟩ := who side rfl
  have sp : (step (le (city t q0).treasury) (view (city t q0) l theLoan) (le (person side.other)) (.accept (deal side lent))).isSome := by
    refine (accept_iff lf vl _).mpr ⟨by rw [hr]; rfl, by rw [hr]; rfl, ht, fun _ => ⟨free_view.mpr Fr, folk_view F (.inr (.inr rfl)), ?_⟩, fun _ => free_view.mpr Fr⟩
    rw [hr]; cases side
    · exact folk_view F (.inl rfl)
    · exact folk_view F (.inl rfl)
  have c1 : costs .sol (price (view (city t (askAccept side lent)) l theLoan) (.accept (deal side lent))) ≤ 10000000 ∧
      costs .usdc (price (view (city t (askAccept side lent)) l theLoan) (.accept (deal side lent))) ≤ 10000000 := by
    simp only [price]; cases side <;> cases lent <;> decide
  have st : (deal side lent).stake side.other ≤ 990000000 := by cases side <;> cases lent <;> decide
  have b0 : borrowerOf (city t (askAccept side lent)) s (deal side lent) = a 1#u8 1#u8 := by
    cases side
    · have := congrArg Loan.borrower hr
      show bytes s 47 32 = _
      exact le_inj (by rw [bytes_len (by rw [S.len]; omega)]; simp) this
    · rfl
  have P := passes (least := fees) A.hist (city_loan t q0) hs hf.same hf.now hf.rent hd k1 sp
    ⟨rfl, rfl, rfl, .inr (by
        rw [k0, k3]; show match (deal side lent).coinOf side.other with | .sol => _ | .usdc => _
        split
        · exact ⟨p1, rfl, le_trans st p2⟩
        · exact ⟨p1, tok, p3, p5, rfl, by simp only [Token.mayTake, p6]; exact p4, le_trans st p7⟩),
      .inr ⟨by rw [b0]; cases lent <;> rfl, by cases lent <;> rfl⟩⟩
    (by
      intro H J w h h' d N e hd' R D
      have F' := Folk.after F D (fun _ => Q.signer _ rfl) city_len c1.1 c1.2
      refine accept_kept N (by rw [e]; exact hf.same.possible A.hist.good.1) (by rw [e, k1]; exact hs) (by rw [k1]; exact hf.same.stored S) hd' R ?_ |> fun K => by rwa [e] at K
      intro k hk; right
      have small : ∀ y : U8, y = 1#u8 ∨ y = 2#u8 ∨ y = 9#u8 → fees (a 1#u8 y) ≤ (w h').sol (a 1#u8 y) := by
        intro y hy; have := (F' y hy).2.1
        have : fees (a 1#u8 y) = 890880 := by simp [fees, a]
        omega
      rcases hk with rfl | rfl | rfl | rfl
      · rw [k0]; cases side
        · exact small _ (.inr (.inl rfl))
        · exact small _ (.inl rfl)
      · rw [k1]
        have : fees theLoan = 1788720 := by simp [fees]
        rw [this]
        obtain ⟨v, ms, s2, st2, hv, -, -⟩ := D.step
        have more : run (le (city t q0).treasury) (view (city t q0) l theLoan) [.call (le (person side.other)) (.accept (deal side lent))] =
            some (v, [(.call (le (person side.other)) (.accept (deal side lent)), ms)]) := by
          have : step (le (city t q0).treasury) (view (city t q0) l theLoan) (le (person side.other)) (.accept (deal side lent)) = some (v, ms) := st2
          simp only [run, next, this]
        obtain ⟨r, g1, g2, -⟩ := always_solvent (life_more lf more)
        obtain ⟨m1, m2, -⟩ := accept_writes vl st2
        obtain ⟨-, -, r', m3, m4, -⟩ := accept_writes vl st2
        rw [g1] at m3; cases m3
        have solvent := g2 (by
          intro g; have := (always_solvent (life_more lf more)); obtain ⟨r2, x1, -, -, x4⟩ := this
          rw [g1] at x1; cases x1; have := (x4 (by rw [m4]; rfl)).2; rw [g.2] at this; cases this)
        have r0 : w0.rent = 1788720 := by
          obtain ⟨e, e1, -, e3, -, e5⟩ := T.born
          obtain ⟨t', q', -, -, -, -, g, -⟩ := A.runs e e1 (by rw [e3]; simp)
          rw [e5, g]; rfl
        have : (w h').sol theLoan = v.sol := by
          have : (w h').sol theLoan = (view (city t (askAccept side lent)) (w h') theLoan).sol := rfl
          rw [this, hv]; unfold tidy; split <;> rfl
        rw [this]; have i : v.has .loan .sol = v.sol := rfl
        omega
      · rw [b0]; exact small _ (.inl rfl)
      · exact small _ (.inr (.inr rfl)))
  obtain ⟨l', b, -, hb, D, A'⟩ := A.play Q (by cases side <;> cases lent <;> decide) P (by
    intro b l' hb; rw [hd] at hb; cases hb
    exact ⟨by simp, fun _ => by cases side <;> rfl, by simp⟩)
  rw [hd] at hb; cases hb
  have D : Did (city t (askAccept side lent)) l l' theLoan _ _ (.accept (deal side lent)) := D
  obtain ⟨s', ms, h1, h2, h3⟩ := did_loan D
  refine ⟨l', _, s', A', h1, Folk.after F D (fun _ => Q.signer _ rfl) city_len c1.1 c1.2, h3 Fr, ?_⟩
  have vl' : (view (city t (askAccept side lent)) l theLoan).loan = some (offer side lent) := by simp only [view, hs, hr]
  simp only [rule, vl', Loan.act] at h2; split at h2
  · simp only [Option.some.injEq, Prod.mk.injEq] at h2; rw [← h2.1]
    refine ⟨rfl, rfl, ?_, ?_, rfl, rfl⟩ <;> cases side <;> rfl
  · cases h2

/-- Person 1 repays. -/
theorem life_repay {side : Side} {lent : Coin} (A : Story t q0 l es) (hs : l.acc theLoan = .loan s) (F : Folk l 980000000) (Fr : Free l)
    (hp : (read s).phase = .active) (ht : (read s).terms = deal side lent) (hu : (read s).usdcPaid = false) :
    ∃ q l' es' s', Story t q l' es' ∧ l'.acc theLoan = .loan s' ∧ Folk l' 970000000 ∧ Free l' ∧ (read s').phase = .repaid ∧
      (read s').terms = deal side lent ∧ (read s').borrower = (read s).borrower ∧ (read s').lender = (read s).lender ∧ (read s').usdcPaid = false := by
  have S := (A.hist.at (city_loan t q0) hs).1
  have rich := A.rich hs (by simp [Loan.paid, hu])
  have f0 : fees theLoan = 1788720 := by simp [fees]
  have f1 : fees (a 1#u8 1#u8) = 890880 := by simp [fees, a]
  obtain ⟨p1, p2, tok, p3, p4, p5, p6, p7⟩ := F _ (.inl rfl)
  have R : (read s).terms.R = 1100000 := by rw [ht]; rfl
  have can := anybody_can_repay (least := fees) (payer := a 1#u8 1#u8) (source := a 100#u8 1#u8) A.hist (city_loan t q0) hs hp p1 (by rw [f1, R]; split <;> omega)
    (fun _ => ⟨tok, p3, p5, by simp only [Token.mayTake, p6]; exact p4, by rw [R]; omega⟩) (fun _ => Fr) (by rw [f0]; omega)
  set q := askRepay theLoan ((city t q0).ata theLoan) (a 1#u8 1#u8) (a 100#u8 1#u8) s with hq
  have hd : said (city t q) q.data = some (.repay (read s).terms (read s).borrower) := repay_said S _ _ _ _
  have Q : Sensible q := ⟨by simp [hq, askRepay], by simp [hq, askRepay, city], by simp [hq, askRepay]⟩
  obtain ⟨l', b, -, hb, D, A'⟩ := A.play Q (by rw [hq]; simp [askRepay, bytes]; omega) (can _ (city_fits t q0 q)) (by
    intro b l' hb; rw [hd] at hb; cases hb
    exact ⟨fun _ _ _ => rfl, fun _ => rfl, by simp⟩)
  rw [hd] at hb; cases hb
  have D : Did (city t q) l l' theLoan _ _ (.repay (read s).terms (read s).borrower) := D
  obtain ⟨s', ms, h1, h2, h3⟩ := did_loan D
  have c1 : costs .sol (price (view (city t q) l theLoan) (.repay (read s).terms (read s).borrower)) ≤ 10000000 ∧
      costs .usdc (price (view (city t q) l theLoan) (.repay (read s).terms (read s).borrower)) ≤ 10000000 := by
    simp only [price, ht]; cases side <;> cases lent <;> decide
  refine ⟨q, l', _, s', A', h1, Folk.after F D (fun _ => Q.signer _ rfl) city_len c1.1 c1.2, h3 Fr, ?_⟩
  have vl' : (view (city t q) l theLoan).loan = some (read s) := by simp only [view, hs]
  simp only [rule, vl', Loan.act, hp, and_self, ite_true, Option.some.injEq, Prod.mk.injEq] at h2
  rw [← h2.1]; exact ⟨rfl, ht, rfl, rfl, hu⟩

/-! ## To the end -/

/-- How a loan ends if nobody repays any more. -/
def ended : Phase → Phase | .opened => .cancelled | .active => .defaulted | p => p

theorem way_keeps {tre who : Key} {w : World} {x y : Loan} {b : Act} {ms : List Move} (hl : w.loan = some x) (h : rule tre w who b = some (y, ms))
    (hb : b = .cancel ∨ b = .claim ∨ (∃ coin, b = .payOut coin) ∨ b = .refund) :
    y.terms = x.terms ∧ y.borrower = x.borrower ∧ y.lender = x.lender ∧ ended y.phase = ended x.phase := by
  simp only [rule, hl] at h
  rcases hb with rfl | rfl | ⟨coin, rfl⟩ | rfl
  · simp only [Loan.act] at h; split at h
    · rename_i g; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; simp [ended, g.1]
    · cases h
  · simp only [Loan.act] at h; split at h
    · rename_i g; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; simp [ended, g.1]
    · cases h
  · cases coin <;> simp only [Loan.act] at h <;> (repeat' split at h) <;> cases h <;> exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [Loan.act] at h; split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; simp
    · cases h

/-- **The way out, walked on the model network.** -/
theorem walk_out {es0 : List Entry} {m1 m2 : Address} (hm1 : m1 = a 1#u8 1#u8 ∨ m1 = a 1#u8 2#u8) (hm2 : m2 = a 1#u8 1#u8 ∨ m2 = a 1#u8 2#u8) : ∀ (n : Nat) {q : Ask} {l : Ledger} {es : List Entry} {s : List U8}, Story t q l es → l.acc theLoan = .loan s →
    Out fees theLoan m1 m2 es0 n (city t q) l →
    ∃ q' l' es' s', Story t q' l' es' ∧ l'.acc theLoan = .loan s' ∧ (read s').phase = ended (read s).phase ∧ (read s').paid ∧ (∀ x, l'.acc (a 100#u8 50#u8) ≠ .usdc x) ∧
      l'.sol theLoan ≤ 1788720 ∧ (read s').terms = (read s).terms ∧ (read s').borrower = (read s).borrower ∧ (read s').lender = (read s).lender := by
  have done : ∀ {q : Ask} {l : Ledger} {es : List Entry} {s : List U8}, Story t q l es → l.acc theLoan = .loan s → AllDone theLoan es0 (city t q) l →
      ∃ q' l' es' s', Story t q' l' es' ∧ l'.acc theLoan = .loan s' ∧ (read s').phase = ended (read s).phase ∧ (read s').paid ∧ (∀ x, l'.acc (a 100#u8 50#u8) ≠ .usdc x) ∧
      l'.sol theLoan ≤ 1788720 ∧ (read s').terms = (read s).terms ∧ (read s').borrower = (read s).borrower ∧ (read s').lender = (read s).lender := by
    rintro q l es s A hs ⟨s1, h1, h2, h3, h4, h5, -⟩
    rw [hs] at h1; cases h1
    exact ⟨q, l, es, s, A, hs, by cases g : (read s).phase <;> simp [g, Phase.final] at h2 <;> rfl, h3, h4, h5, rfl, rfl, rfl⟩
  intro n
  induction n with
  | zero => intro q l es s A hs O; exact done A hs O
  | succ n ih =>
    intro q l es s A hs O
    rcases O with O | ⟨q1, ⟨m, hm, hq⟩, can⟩
    · exact done A hs O
    have P := can _ (city_fits t q q1)
    have hm : m = a 1#u8 1#u8 ∨ m = a 1#u8 2#u8 := by rcases hm with rfl | rfl <;> assumption
    have facts : Sensible q1 ∧ q1.data.length ≤ 100 ∧ ∃ b, said (city t q1) q1.data = some b ∧ loanOf (city t q1) b = theLoan ∧
        (b = .cancel ∨ b = .claim ∨ (∃ coin, b = .payOut coin) ∨ b = .refund) := by
      have lm : m.length = 32 := by rcases hm with rfl | rfl <;> simp
      have ks : m = a 1#u8 1#u8 ∨ m = a 1#u8 2#u8 ∨ m = a 1#u8 9#u8 := by rcases hm with h | h <;> simp [h]
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact ⟨⟨by simp [askCancel], by simp [askCancel, lm], by simpa [askCancel] using ks⟩, by simp [askCancel], .cancel, rfl, rfl, .inl rfl⟩
      · exact ⟨⟨by simp [askClaim], by simp [askClaim, lm], by simpa [askClaim] using ks⟩, by simp [askClaim], .claim, rfl, rfl, .inr (.inl rfl)⟩
      · exact ⟨⟨by simp [askUsdc], by simp [askUsdc, city, lm], by simp [askUsdc]⟩, by simp [askUsdc], .payOut .usdc, rfl, rfl, .inr (.inr (.inl ⟨_, rfl⟩))⟩
      · exact ⟨⟨by simp [askSol], by simp [askSol, lm], by simp [askSol]⟩, by simp [askSol], .payOut .sol, rfl, rfl, .inr (.inr (.inl ⟨_, rfl⟩))⟩
      · exact ⟨⟨by simp [askRefund], by simp [askRefund, lm], by simp [askRefund]⟩, by simp [askRefund], .refund, rfl, rfl, .inr (.inr (.inr rfl))⟩
    obtain ⟨Q, len, b, hd, hl, kind⟩ := facts
    obtain ⟨l1, b1, O1, hb, D, A1⟩ := A.play Q len P (by
      intro b' l' hb; rw [hd] at hb; cases hb
      rcases kind with rfl | rfl | ⟨coin, rfl⟩ | rfl <;> exact ⟨by simp, by simp [paidCoin], by simp⟩)
    rw [hd] at hb; cases hb
    rw [hl] at D
    obtain ⟨s1, ms, h1, h2, -⟩ := did_loan D
    have vl : (view (city t q1) l theLoan).loan = some (read s) := by simp only [view, hs]
    obtain ⟨k1, k2, k3, k4⟩ := way_keeps vl h2 kind
    obtain ⟨q', l', es', s', A', g1, g2, g3, g4, g5, g6, g7, g8⟩ := ih A1 h1 O1
    exact ⟨q', l', es', s', A', g1, g2.trans k4, g3, g4, g5, g6.trans k1, g7.trans k2, g8.trans k3⟩

/-- The condition of `always_a_way_out` in the town. -/
theorem town_out {x : Nat} (hx : 890880 ≤ x) (A : Story t q l es) (hs : l.acc theLoan = .loan s) (F : Folk l x) (Fr : Free l) (hu : (read s).usdcPaid = false)
    (hb : (read s).borrower = le (a 1#u8 1#u8) ∨ (read s).borrower = le (a 1#u8 2#u8)) (hl : (read s).lender = le (a 1#u8 1#u8) ∨ (read s).lender = le (a 1#u8 2#u8))
    (ht : (read s).phase = .active → (read s).deadline ≤ t.val) : ∃ m1 m2, (m1 = a 1#u8 1#u8 ∨ m1 = a 1#u8 2#u8) ∧ (m2 = a 1#u8 1#u8 ∨ m2 = a 1#u8 2#u8) ∧
      Out fees theLoan m1 m2 es 4 (city t q) l := by
  have S := (A.hist.at (city_loan t q) hs).1
  have b1 : borrowerIn s = a 1#u8 1#u8 ∨ borrowerIn s = a 1#u8 2#u8 :=
    hb.imp (fun g => le_inj (by rw [borrowerIn, bytes_len (by rw [S.len]; omega)]; simp) g) (fun g => le_inj (by rw [borrowerIn, bytes_len (by rw [S.len]; omega)]; simp) g)
  have b2 : lenderIn s = a 1#u8 1#u8 ∨ lenderIn s = a 1#u8 2#u8 :=
    hl.imp (fun g => le_inj (by rw [lenderIn, bytes_len (by rw [S.len]; omega)]; simp) g) (fun g => le_inj (by rw [lenderIn, bytes_len (by rw [S.len]; omega)]; simp) g)
  have ok : ∀ m, m = a 1#u8 1#u8 ∨ m = a 1#u8 2#u8 → UsdcWorks (city t q) l m ∧ fees m ≤ l.sol m := by
    rintro m (rfl | rfl)
    · exact ⟨folk_works F (.inl rfl), by have := (F _ (.inl rfl)).2.1; have : fees (a 1#u8 1#u8) = 890880 := by simp [fees, a]
                                         omega⟩
    · exact ⟨folk_works F (.inr (.inl rfl)), by have := (F _ (.inr (.inl rfl))).2.1; have : fees (a 1#u8 2#u8) = 890880 := by simp [fees, a]
                                                omega⟩
  exact ⟨_, _, b1, b2, always_a_way_out A.hist (city_loan t q) hs ht (ok _ b1).1 (ok _ b2).1 Fr (A.rich hs (by simp [Loan.paid, hu])) ⟨(ok _ b1).2, (ok _ b2).2⟩
    (by simp [fees, city])⟩

/-! ## The result -/

/-- What the persons 1 (borrower), 2 (lender) and 9 (treasury) have more or less at the end, in the coin that was lent and in the other one. -/
def share : Phase → Bool → U8 → Int
  | .repaid, true, y => if y = 1#u8 then -100000 else if y = 2#u8 then 90000 else 10000
  | .defaulted, true, y => if y = 1#u8 then 1000000 else if y = 2#u8 then -1010000 else 10000
  | .defaulted, false, y => if y = 1#u8 then -2000000 else if y = 2#u8 then 2000000 else 0
  | _, _, _ => 0

theorem le_persons : le (a 1#u8 1#u8) = 257 ∧ le (a 1#u8 2#u8) = 513 ∧ le (a 1#u8 9#u8) = 2305 := by decide

theorem story_share {r : Loan} {side : Side} {lent : Coin} (ht : r.terms = deal side lent)
    (hb : r.phase ≠ .cancelled → r.borrower = le (a 1#u8 1#u8) ∧ r.lender = le (a 1#u8 2#u8)) (hc : r.phase = .cancelled → r.borrower = r.lender)
    {payer : Key} (hp : r.phase = .repaid → payer = le (a 1#u8 1#u8)) (hf : r.phase.final) {y : U8} (hy : y = 1#u8 ∨ y = 2#u8 ∨ y = 9#u8) (coin : Coin) :
    net (le (a 1#u8 y)) coin (story (le (a 1#u8 9#u8)) payer r) = share r.phase (coin = lent) y := by
  obtain ⟨phase, terms, d1, d2, borrower, lender, id, bump, owed, paid⟩ := r
  simp only at ht hb hc hp hf ⊢; subst ht
  obtain ⟨n1, n2, n3⟩ := le_persons
  have f : SoloLoan.fee 1000000 = 10000 := by decide
  cases phase <;> simp only [Phase.final, Bool.false_eq_true] at hf
  · obtain ⟨rfl, rfl⟩ := hb (by simp); cases hp rfl
    rcases hy with rfl | rfl | rfl <;> cases side <;> cases lent <;> cases coin <;> simp only [n1, n2, n3] <;>
      simp [story, share, net, into, outOf, sum, deal, Coin.other, f]
  · obtain ⟨rfl, rfl⟩ := hb (by simp)
    rcases hy with rfl | rfl | rfl <;> cases side <;> cases lent <;> cases coin <;> simp only [n1, n2, n3] <;>
      simp [story, share, net, into, outOf, sum, deal, Coin.other, f]
  · simp only [story, share, net, into, outOf, sum, reduceCtorEq, false_and, ite_false]; omega

/-- **Four kinds of loans, three endings, twelve whole lives.** Whoever makes the offer and whichever coin is lent, and whether the loan is repaid, not repaid or cancelled:
there is a history that starts in the town, in which every call is a run of the translated Rust on the model network and is accepted by its rent rule (`Story`), and at the end
the loan has this ending and exactly the agreed terms, both sides are paid, U is gone, L holds at most the rent of the receipt, and everybody has more or less exactly what the
table `share` says. Only the maker's SOL is different by the deposit of U that he gets, less the rent that stays in L. -/
theorem every_life (side : Side) (lent : Coin) (ending : Phase) (hf : ending.final) : ∃ t q l es s, Story t q l es ∧ l.acc theLoan = .loan s ∧
    (read s).phase = ending ∧ (read s).terms = deal side lent ∧ (read s).paid ∧ (∀ x, l.acc (a 100#u8 50#u8) ≠ .usdc x) ∧ l.sol theLoan ≤ 1788720 ∧
    ∀ y : U8, y = 1#u8 ∨ y = 2#u8 ∨ y = 9#u8 →
      usdcGain theLoan (a 100#u8 y) es = share ending (.usdc = lent) y ∧
      solGain theLoan (a 1#u8 y) es = share ending (.sol = lent) y + (if a 1#u8 y = person side then (strays theLoan .sol es : Int) - l.sol theLoan else 0) := by
  -- the calls until nobody repays any more
  have before : ∃ t q l es s x, Story t q l es ∧ l.acc theLoan = .loan s ∧ Folk l x ∧ 890880 ≤ x ∧ Free l ∧ (read s).usdcPaid = false ∧ (read s).terms = deal side lent ∧
      ended (read s).phase = ending ∧ ((read s).phase = .active → (read s).deadline ≤ t.val) ∧
      (if ending = .cancelled then (read s).borrower = le (person side) ∧ (read s).lender = le (person side)
        else (read s).borrower = le (a 1#u8 1#u8) ∧ (read s).lender = le (a 1#u8 2#u8)) := by
    obtain ⟨l1, es1, s1, A1, h1, F1, Fr1, r1⟩ := life_create 1800000000#i64 side lent
    have ht : (1800000000#i64).val + 600 < 2 ^ 63 := by simp
    cases ending <;> simp only [Phase.final, Bool.false_eq_true] at hf
    · obtain ⟨l2, es2, s2, A2, h2, F2, Fr2, p1, p2, p3, p4, -, p6⟩ := life_accept ht A1 h1 F1 Fr1 r1
      obtain ⟨q3, l3, es3, s3, A3, h3, F3, Fr3, q1, q2, q3, q4, q5⟩ := life_repay A2 h2 F2 Fr2 p1 p2 p6
      exact ⟨_, _, l3, es3, s3, _, A3, h3, F3, by omega, Fr3, q5, q2, by rw [q1]; rfl, by rw [q1]; simp, by rw [ite_eq_right (by simp)]; exact ⟨q3.trans p3, q4.trans p4⟩⟩
    · obtain ⟨l2, es2, s2, A2, h2, F2, Fr2, p1, p2, p3, p4, p5, p6⟩ := life_accept ht A1 h1 F1 Fr1 r1
      exact ⟨1800000600#i64, _, l2, _, s2, _, A2.wait (by simp), h2, F2, by omega, Fr2, p6, p2, by rw [p1]; rfl, fun _ => by rw [p5]; simp, by rw [ite_eq_right (by simp)]; exact ⟨p3, p4⟩⟩
    · exact ⟨_, _, l1, es1, s1, _, A1, h1, F1, by omega, Fr1, by rw [r1]; rfl, by rw [r1]; rfl, by rw [r1]; rfl, by rw [r1]; simp [offer], by rw [r1]; exact ⟨rfl, rfl⟩⟩
  obtain ⟨t, q, l, es, s, x, A, hs, F, hx, Fr, hu, ht, he, hd, hk⟩ := before
  have two : ∀ z : Side, person z = a 1#u8 1#u8 ∨ person z = a 1#u8 2#u8 := by intro z; cases z <;> simp [person]
  obtain ⟨m1, m2, i1, i2, O⟩ := town_out hx A hs F Fr hu
    (by split at hk
        · exact (two side).imp (fun g => by rw [hk.1, g]) (fun g => by rw [hk.1, g])
        · exact .inl hk.1)
    (by split at hk
        · exact (two side).imp (fun g => by rw [hk.2, g]) (fun g => by rw [hk.2, g])
        · exact .inr hk.2) hd
  obtain ⟨q', l', es', s', A', g1, g2, g3, g4, g5, g6, g7, g8⟩ := walk_out i1 i2 4 A hs O
  rw [he] at g2
  refine ⟨t, q', l', es', s', A', g1, g2, g6.trans ht, g3, g4, g5, fun y hy => ?_⟩
  obtain ⟨payer, w1, w2⟩ := who_gets_what_really A'.hist (city_loan t q') g1 (by rw [g2]; exact hf) g3
  have pay : (read s').phase = .repaid → payer = le (a 1#u8 1#u8) := by
    intro g; obtain ⟨e, e1, -, ⟨t1, b1, e2⟩, e3⟩ := w1 g; rw [e3, (A'.own e e1).1 _ _ e2]
  have ss : ∀ coin, net (le (a 1#u8 y)) coin (story (le (a 1#u8 9#u8)) payer (read s')) = share (read s').phase (coin = lent) y := fun coin =>
    story_share (g6.trans ht) (fun g => by rw [ite_eq_right (by rw [← g2]; exact g)] at hk; exact ⟨g7.trans hk.1, g8.trans hk.2⟩)
      (fun g => by rw [ite_eq_left (by rw [← g2]; exact g)] at hk; exact (g7.trans hk.1).trans (g8.trans hk.2).symm) pay (by rw [g2]; exact hf) hy coin
  obtain ⟨v1, v2⟩ := w2 _ (city_person hy)
  have own : OwnMoney theLoan es' := fun e he _ g => (A'.own e he).2.1 g
  have v2 := v2 own (city_own hy)
  have u0 : l'.usdc ((city t q').ata theLoan) = 0 := by
    show l'.usdc (a 100#u8 50#u8) = 0
    unfold Ledger.usdc; split
    · rename_i z g; exact absurd g (g4 z)
    · rfl
  rw [A'.no_strays, u0] at v2
  have mk : le (a 1#u8 y) = (read s').maker ↔ a 1#u8 y = person side := by
    have : (read s').maker = le (person side) := by
      have t1 : (read s').terms.side = side := by rw [g6, ht]; rfl
      unfold Loan.maker; rw [t1, g7, g8]
      split at hk
      · cases side
        · exact hk.1
        · exact hk.2
      · cases side
        · exact hk.1
        · exact hk.2
    rw [this]; constructor
    · intro g; exact le_inj (by cases side <;> simp [person]) g
    · intro g; rw [g]
  constructor
  · rw [show usdcGain theLoan (a 100#u8 y) es' = usdcGain theLoan ((city t q').ata (a 1#u8 y)) es' from rfl, v2, show (city t q').treasury = a 1#u8 9#u8 from rfl, ss, g2]; simp
  · rw [v1, show (city t q').treasury = a 1#u8 9#u8 from rfl, ss, g2]; simp only [mk]

end Code
