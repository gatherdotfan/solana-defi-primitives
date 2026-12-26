import Gains
import Network
/-!
# Calls that succeed on the real ledger, and the way out

The words that `Main.lean` uses for its first question, and the proof of the way out.
-/
open Aeneas Aeneas.Std Result loan_core SoloLoan

namespace Code

variable {c c' : Call} {l l' : Ledger} {L k : Address} {a : Act} {s : List U8} {es es0 : List Entry} {least : Address → Nat}

/-! ## Words -/

/-- **The call passes**: on every network that behaves as `Solana` and `Live` say and has the accounts `l`, the program answers Ok to these data, the rent
rule of the network accepts the result, and `G` is true of the accounts after it. `Network.lean` shows that there are such networks. -/
def Passes (least : Address → Nat) (c : Call) (l : Ledger) (data : List U8) (G : Ledger → Prop) : Prop :=
  ∀ (H : Type) (J : actions.Host H) (w : H → Ledger) (early : H → Prop) (h : H) (d : Slice U8), Solana J c w → Live J c w early → early h → w h = l →
    d.val = data → ∃ h', actions.run J h d = ok (.Ok (), h') ∧ RentRule least l (w h') ∧ G (w h')

/-- "Every network" is not empty: on the network of `Network.lean`, for any sensible call and any accounts that fit, a call that passes really runs. -/
theorem Passes.real {d : Slice U8} {G : Ledger → Prop} (p : Passes least c l d.val G) (S : Sane c) (hl : Holds l) :
    ∃ h', actions.run (machine c S) ⟨l, true, hl⟩ d = ok (.Ok (), h') ∧ RentRule least l h'.ledger ∧ G h'.ledger :=
  p Machine (machine c S) Machine.ledger _ ⟨l, true, hl⟩ d (machine_solana c S) (machine_live c S) rfl rfl rfl

/-- What somebody sends: the data, who must sign, and the listed accounts (`none`: this place may be anything). -/
structure Ask where
  data : List U8
  signer : Option Address
  accounts : List (Option Address)

/-- `c'` is a call that sends `q` at the moment `c`. -/
structure Fits (q : Ask) (c c' : Call) : Prop where
  same : Same c c'
  now : c'.now = c.now
  rent : c'.rent = c.rent
  count : c'.count = q.accounts.length
  keys : ∀ i k, q.accounts[i]? = some (some k) → c'.keys i = k
  signed : ∀ k, q.signer = some k → c'.signed k

/-- **Whoever sends `q` now, it passes**, and then `G` is true. -/
def CanDo (least : Address → Nat) (c : Call) (l : Ledger) (q : Ask) (G : Call → Ledger → Prop) : Prop :=
  ∀ c', Fits q c c' → Passes least c' l q.data (G c')

def askCancel (L maker : Address) : Ask := ⟨[1#u8], some maker, [some maker, some L]⟩
def askClaim (L lender : Address) : Ask := ⟨[4#u8], some lender, [some lender, some L]⟩
def askSol (L receiver : Address) : Ask := ⟨[5#u8, 0#u8], none, [some L, some receiver]⟩
def askUsdc (L receiverUsdc U : Address) : Ask := ⟨[5#u8, 1#u8], none, [some L, some receiverUsdc, some U, none]⟩
def askRefund (L maker : Address) : Ask := ⟨[6#u8], none, [some L, some maker]⟩
/-- `s` are the bytes of the loan: the call names its terms and its borrower. -/
def askRepay (L U payer source : Address) (s : List U8) : Ask :=
  ⟨3#u8 :: (bytes s 1 30 ++ bytes s 47 32), some payer, [some payer, some L, some U, some source, none, none]⟩

/-- The two parties in the bytes of a loan. (`makerOf s` is the one who made the offer.) -/
def borrowerIn (s : List U8) : Address := bytes s 47 32
def lenderIn (s : List U8) : Address := bytes s 79 32

/-- The USDC account of the person `k` exists, is still his, and is not frozen. -/
def UsdcWorks (c : Call) (l : Ledger) (k : Address) : Prop := ∃ t, l.acc (c.ata k) = .usdc t ∧ t.holder = k ∧ t.frozen = false

/-- What a call did, and that the history goes on with it. -/
def Then (c : Call) (l : Ledger) (es : List Entry) (L : Address) (a : Act) (c' : Call) (l' : Ledger) : Prop :=
  Did c' l l' L (c'.keys 3) (c'.keys 0) a ∧ History c' l' (es ++ [⟨c, none, l, l⟩, ⟨c', some a, l, l'⟩])

/-- In these lines nobody but this program did anything. -/
def OnlyCalls (es : List Entry) : Prop := ∀ e ∈ es, e.act = none → e.after = e.before

/-- **Everything is out**: the loan has ended, both sides are paid, U is gone, L holds no more than the rent of the receipt. `more`: the calls since `es`. -/
def AllDone (L : Address) (es : List Entry) (c : Call) (l : Ledger) : Prop :=
  ∃ s, l.acc L = .loan s ∧ (read s).phase.final ∧ (read s).paid ∧ (∀ t, l.acc (c.ata L) ≠ .usdc t) ∧ l.sol L ≤ c.rent ∧ ∃ more, History c l (es ++ more) ∧ OnlyCalls more

/-- The calls of the way out: they concern only the loan and the persons `m1` and `m2`. Cancel and claim need the signature of the one of them who is named, the
others need no signature at all. -/
def WayAsk (c : Call) (L m1 m2 : Address) (q : Ask) : Prop :=
  ∃ m, (m = m1 ∨ m = m2) ∧ (q = askCancel L m ∨ q = askClaim L m ∨ q = askUsdc L (c.ata m) (c.ata L) ∨ q = askSol L m ∨ q = askRefund L m)

/-- **In at most `n` calls everything is out.** After each call the next one is chosen; whoever sends it, it passes. -/
def Out (least : Address → Nat) (L m1 m2 : Address) (es : List Entry) : Nat → Call → Ledger → Prop
  | 0, c, l => AllDone L es c l
  | n + 1, c, l => AllDone L es c l ∨ ∃ q, WayAsk c L m1 m2 q ∧ CanDo least c l q (Out least L m1 m2 es n)

/-! ## One call -/

theorem Same.view (S : Same c c') (h1 : c'.now = c.now) (h2 : c'.rent = c.rent) : Code.view c' l L = Code.view c l L := by
  cases c; cases c'; obtain ⟨a1, a2, a3, a4, a5⟩ := S; simp only at a1 a2 a3 a4 a5 h1 h2; subst a1 a2 a3 a4 a5 h1 h2; rfl

theorem Same.possible (S : Same c c') (P : Possible c l) : Possible c' l :=
  ⟨P.fits, fun k h => P.kind k (S.loans.mp h), fun k t h g => P.own k t (S.loans.mp h) (by rw [← S.ata]; exact g)⟩

theorem History.quiet (h : History c l es) (S : Same c c') (h1 : c'.now = c.now) (h2 : c'.rent = c.rent) : History c' l (es ++ [⟨c, none, l, l⟩]) := by
  obtain ⟨P, -, r, -⟩ := h.good
  exact .others h ⟨S, le_of_eq h1.symm, by rw [h2]; exact r, fun _ _ g _ => g, fun _ _ g => .inl g, fun _ _ g => g, fun _ _ => le_refl _,
    fun _ t _ g => ⟨le_refl _, t, g, le_refl _⟩, S.possible P⟩

/-- A loan in a history is well stored, and it has its life. -/
theorem History.at (h : History c l es) (hL : c.LoanAddress L) (hs : l.acc L = .loan s) :
    Stored c L s ∧ (view c l L).loan = some (read s) ∧ ∃ w0 o tr, Life (le c.treasury) w0 o (view c l L) tr ∧ Tells c L es w0 o tr := by
  rcases history_life h hL with ⟨g, -⟩ | ⟨s', w0, o, tr, h1, S, h2, T⟩
  · rw [hs] at g; cases g
  · rw [hs] at h1; cases h1; exact ⟨S, by simp only [view, hs], w0, o, tr, h2, T⟩

/-- **What the specification allows passes**, if the caller does his part and the rent rule has no objection. -/
theorem passes {data : List U8} (h : History c l es) (hL : c.LoanAddress L) (hs : l.acc L = .loan s) (S : Same c c') (h1 : c'.now = c.now) (h2 : c'.rent = c.rent)
    (hd : said c' data = some a) (hl : loanOf c' a = L) (sp : (step (le c.treasury) (view c l L) (le (c'.keys 0)) a).isSome) (pr : Proper c' l s a)
    (kept : ∀ (H : Type) (J : actions.Host H) (w : H → Ledger) (h h' : H) (d : Slice U8), Solana J c' w → w h = l → said c' d.val = some a →
      actions.run J h d = ok (.Ok (), h') → Did c' l (w h') L (c'.keys 3) (c'.keys 0) a → RentRule least l (w h')) :
    Passes least c' l data (Then c l es L a c') := by
  intro H J w early x d N V E e hdd
  subst e
  have Q := h.quiet S h1 h2
  obtain ⟨P, Cl, -⟩ := Q.good
  have hd' : said c' d.val = some a := by rw [hdd]; exact hd
  obtain ⟨h', R⟩ := step_runs (s := s) N V P E hd' (by rw [hl]; exact .inl ⟨hs, S.stored (h.at hL hs).1⟩) (by rw [hl, S.view h1 h2, S.treasury]; exact sp) pr
  obtain ⟨a', g1, D, -⟩ := run_is_step N P Cl R
  rw [hd'] at g1; cases g1; rw [hl] at D
  refine ⟨h', R, kept _ J w x h' d N rfl hd' R D, D, ?_⟩
  have := History.call Q N rfl R
  rw [hd'] at this; simpa using this

/-! ## The way out -/

/-- Where the way out stands. -/
structure Ready (least : Address → Nat) (c : Call) (l : Ledger) (es0 : List Entry) (L m1 m2 : Address) (s : List U8) : Prop where
  hist : ∃ more, History c l (es0 ++ more) ∧ OnlyCalls more
  loan : c.LoanAddress L
  data : l.acc L = .loan s
  parties : borrowerIn s = m1 ∧ lenderIn s = m2
  rich : (read s).solOwed + c.rent ≤ l.sol L
  works : (view c l L).works (le m1) ∧ (view c l L).works (le m2)
  free : (view c l L).frozen = false
  wallets : least m1 ≤ l.sol m1 ∧ least m2 ≤ l.sol m2
  small : least L ≤ c.rent

variable {m1 m2 : Address}

theorem Ready.stored (R : Ready least c l es0 L m1 m2 s) : Stored c L s := by obtain ⟨m, h, -⟩ := R.hist; exact (h.at R.loan R.data).1

theorem Ready.party (R : Ready least c l es0 L m1 m2 s) (x : Address) (hx : x = m1 ∨ x = m2) : Person c x ∧ least x ≤ l.sol x ∧ (view c l L).works (le x) := by
  have S := R.stored
  rcases hx with rfl | rfl
  · exact ⟨R.parties.1 ▸ S.borrower, R.wallets.1, R.works.1⟩
  · exact ⟨R.parties.2 ▸ S.lender, R.wallets.2, R.works.2⟩

/-- The receiver of each coin and the maker are the two parties, whatever the phase. -/
theorem receiver_in (s : List U8) (coin : Coin) : (bytes s (receiverAt s coin) 32 = borrowerIn s ∨ bytes s (receiverAt s coin) 32 = lenderIn s) := by
  unfold receiverAt borrowerIn lenderIn; (repeat' split) <;> simp

theorem maker_in (s : List U8) : makerOf s = borrowerIn s ∨ makerOf s = lenderIn s := by
  unfold makerOf partyAt; split <;> simp [borrowerIn, lenderIn]

/-- One step of the way: the call passes and the next state is known exactly. -/
theorem Ready.next (R : Ready least c l es0 L m1 m2 s) {q : Ask} (F : Fits q c c') (hd : said c' q.data = some a) (hl : loanOf c' a = L) {v : World} {ms : List Move}
    {t : Loan} (st : step (le c.treasury) (view c l L) (le (c'.keys 0)) a = some (v, ms)) (vl : v.loan = some t) (np : price (view c l L) a = [])
    (e1 : t.borrower = (read s).borrower) (e2 : t.lender = (read s).lender) (rich : t.solOwed + c.rent ≤ v.sol) (pr : Proper c' l s a)
    (kept : ∀ (H : Type) (J : actions.Host H) (w : H → Ledger) (h h' : H) (d : Slice U8), Solana J c' w → w h = l → said c' d.val = some a →
      actions.run J h d = ok (.Ok (), h') → (∀ x, x = m1 ∨ x = m2 → l.sol x ≤ (w h').sol x) → RentRule least l (w h'))
    {G : Ledger → Prop} (then' : ∀ l' s', Ready least c' l' es0 L m1 m2 s' → read s' = t → view c' l' L = v → G l') : Passes least c' l q.data G := by
  obtain ⟨more, h, oc⟩ := R.hist
  have S := R.stored
  have W : ∀ l', Did c' l l' L (c'.keys 3) (c'.keys 0) a → (∀ x, x = m1 ∨ x = m2 → l.sol x ≤ l'.sol x) ∧ view c' l' L = v := by
    intro l' D
    obtain ⟨v', ms', s', st', hv, -, Fl⟩ := D.step
    rw [F.same.view F.now F.rent, F.same.treasury, st] at st'; cases st'
    refine ⟨fun x hx => ?_, ?_⟩
    · have P := (R.party x hx).1
      have len := h.good.2.2.2 x P.1
      have f := Fl.sol x len (P.2 L R.loan).1 (by rw [F.same.ata]; exact (P.2 L R.loan).2)
      have z : outOf (.wallet (le x)) .sol ms = 0 := by
        have q := only_the_signer_pays st; rw [np] at q
        by_contra g
        obtain ⟨m, hm, i⟩ := sum_pos (Nat.pos_of_ne_zero g)
        split at i
        · rename_i j
          have : m ∈ ms.filter fun m => m.src ≠ .loan ∧ m.src ≠ .deposit := by simp [hm, j.1]
          rw [q] at this; simp at this
        · omega
      omega
    · rw [hv]; unfold tidy; split
      · obtain ⟨-, -, -, -, -, -, i, -⟩ := step_spec st
        rw [R.free] at i; cases v; simp only at i; subst i; rfl
      · rfl
  intro H J w early x d N V E e hdd
  obtain ⟨h', R', -, D, Hi⟩ := passes (least := fun _ => 0) h R.loan R.data F.same F.now F.rent hd hl (by rw [st]; rfl) pr
    (fun _ _ _ _ _ _ _ _ _ _ _ => fun k => .inr (.inl (Nat.zero_le _))) H J w early x d N V E e hdd
  obtain ⟨w1, w2⟩ := W _ D
  refine ⟨h', R', kept H J w x h' d N e (by rw [hdd]; exact hd) R' w1, ?_⟩
  obtain ⟨s', g1, S'⟩ := D.sound
  have hr : read s' = t := by
    have : (view c' (w h') L).loan = some (read s') := by simp only [view, g1]
    rw [w2, vl] at this; exact (Option.some.inj this).symm
  obtain ⟨-, -, -, -, -, i5, i6, -⟩ := step_spec st
  have hv : (w h').sol L = v.sol := by rw [← w2]; rfl
  refine then' _ s' ⟨⟨more ++ [⟨c, none, l, l⟩, ⟨c', some a, l, w h'⟩], by rw [← List.append_assoc]; exact Hi, by
    intro e he g; rcases List.mem_append.mp he with he | he
    · exact oc e he g
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl
      · rfl
      · cases g⟩, F.same.loans.mpr R.loan, g1, ?_, ?_, ?_, ?_, ?_, ?_⟩ hr w2
  · have p1 : (read s').borrower = (read s).borrower := by rw [hr, e1]
    have p2 : (read s').lender = (read s).lender := by rw [hr, e2]
    exact ⟨(le_inj (by rw [bytes_len (by rw [S'.len]; omega), bytes_len (by rw [S.len]; omega)]) p1).trans R.parties.1,
      (le_inj (by rw [bytes_len (by rw [S'.len]; omega), bytes_len (by rw [S.len]; omega)]) p2).trans R.parties.2⟩
  · rw [hr, hv, F.rent]; exact rich
  · rw [w2, i5]; exact R.works
  · rw [w2, i6]; exact R.free
  · exact ⟨le_trans R.wallets.1 (w1 _ (.inl rfl)), le_trans R.wallets.2 (w1 _ (.inr rfl))⟩
  · rw [F.rent]; exact R.small

theorem keys_of {q : Ask} (F : Fits q c c') (i : Nat) {k : Address} (h : q.accounts[i]? = some (some k)) : c'.keys i = k := F.keys i k h

theorem Out.more : ∀ {n : Nat} {c : Call} {l : Ledger}, Out least L m1 m2 es0 n c l → Out least L m1 m2 es0 (n + 1) c l
  | 0, _, _, h => .inl h
  | n + 1, c, l, h => by
    rcases h with h | ⟨q, h1, h2⟩
    · exact .inl h
    · refine .inr ⟨q, h1, fun c' F H J w early x d N V E e hd => ?_⟩
      obtain ⟨h', g1, g2, g3⟩ := h2 c' F H J w early x d N V E e hd
      exact ⟨h', g1, g2, g3.more⟩

theorem no_u {l : Ledger} (h : (view c l L).u = none) (t : Token) : l.acc (c.ata L) ≠ .usdc t := by
  intro e; simp [view, e] at h

theorem maker_eq (S : Stored c L s) : addr (read s).maker = makerOf s := maker_addr S.len

theorem out_refund (R : Ready least c l es0 L m1 m2 s) (hf : (read s).phase.final) (hp : (read s).paid) (hu : (view c l L).u = none) :
    Out least L m1 m2 es0 1 c l := by
  have S := R.stored
  have vl : (view c l L).loan = some (read s) := by simp only [view, R.data]
  refine .inr ⟨askRefund L (makerOf s), ⟨_, (maker_in s).imp (·.trans R.parties.1) (·.trans R.parties.2), .inr (.inr (.inr (.inr rfl)))⟩, fun c' F => ?_⟩
  have k0 : c'.keys 0 = L := F.keys 0 _ rfl
  have k1 : c'.keys 1 = makerOf s := F.keys 1 _ rfl
  have st := do_refund (tre := le c.treasury) (le (c'.keys 0)) vl hf hp
  have r1 : (view c l L).sol = l.sol L := rfl
  have r2 : (view c l L).rent = c.rent := rfl
  have rich := R.rich
  refine R.next F (a := .refund) (t := read s) rfl k0 st vl rfl rfl rfl (by simp only [r1, r2]; have := hp.1; omega) ⟨F.count, .inr (by rw [k1, maker_eq S])⟩ ?_ ?_
  · intro H J w h h' d N e hd run mono
    subst e
    refine refund_kept N (F.same.possible R.hist.choose_spec.1.good.1) (by rw [k0]; exact R.data) (by rw [k0]; exact F.same.stored S) hd run (by rw [k0, F.rent]; exact R.small) (.inr ?_)
    rw [maker_eq S]
    exact le_trans (R.party _ ((maker_in s).imp (·.trans R.parties.1) (·.trans R.parties.2))).2.1 (Nat.le_add_right _ _)
  · intro l' s' R' g1 g2
    refine ⟨s', R'.data, by rw [g1]; exact hf, by rw [g1]; exact hp, no_u (by rw [g2]; exact hu), ?_, R'.hist⟩
    have : l'.sol L = (view c' l' L).sol := rfl
    rw [this, g2, F.rent]; simp only [r1, r2]; omega

theorem out_sol (R : Ready least c l es0 L m1 m2 s) (hf : (read s).phase.final) (hp : (read s).usdcPaid = true) (hu : (view c l L).u = none) :
    Out least L m1 m2 es0 2 c l := by
  have S := R.stored
  obtain ⟨more, hist, -⟩ := R.hist
  obtain ⟨-, vl, w0, o, tr, lf, -⟩ := hist.at R.loan R.data
  obtain ⟨p, s1, G⟩ := life_good lf
  have := G.inv.loan; rw [vl] at this; cases this
  refine .inr ⟨askSol L (bytes s (receiverAt s .sol) 32), ⟨_, (receiver_in s .sol).imp (·.trans R.parties.1) (·.trans R.parties.2), .inr (.inr (.inr (.inl rfl)))⟩, fun c' F => ?_⟩
  have k0 : c'.keys 0 = L := F.keys 0 _ rfl
  have k1 : c'.keys 1 = bytes s (receiverAt s .sol) 32 := F.keys 1 _ rfl
  have st := do_sol (tre := le c.treasury) (le (c'.keys 0)) G.inv hf
  have r1 : (view c l L).sol = l.sol L := rfl
  have rich := R.rich
  have hd : said c' (askSol L (bytes s (receiverAt s .sol) 32)).data = some (.payOut .sol) := rfl
  refine R.next F hd k0 st rfl rfl rfl rfl (by simp only [r1]; omega) ⟨F.count, .inr (by rw [k1, receiver_addr S.len])⟩ ?_ ?_
  · intro H J w h h' d N e hd run mono
    subst e
    refine pay_out_sol_kept N (F.same.possible hist.good.1) (by rw [k0]; exact R.data) (by rw [k0]; exact F.same.stored S) hd run ?_ (.inr ?_)
    · rw [k0]; have := R.small; omega
    · rw [receiver_addr S.len]
      have hm := (receiver_in s .sol).imp (·.trans R.parties.1) (·.trans R.parties.2)
      exact le_trans (R.party _ hm).2.1 (Nat.le_add_right _ _)
  · intro l' s' R' g1 g2
    exact out_refund R' (by rw [g1]; exact hf) (by rw [g1]; exact ⟨rfl, hp⟩) (by rw [g2]; exact hu)

theorem out_usdc (R : Ready least c l es0 L m1 m2 s) (hf : (read s).phase.final) : Out least L m1 m2 es0 3 c l := by
  have S := R.stored
  obtain ⟨more, hist, -⟩ := R.hist
  obtain ⟨-, vl, w0, o, tr, lf, -⟩ := hist.at R.loan R.data
  obtain ⟨p, s1, G⟩ := life_good lf
  have := G.inv.loan; rw [vl] at this; cases this
  cases hu : (view c l L).u with
  | none =>
    refine (out_sol R hf ?_ hu).more
    rcases G.inv.usdc with g | g
    · exact g
    · rw [hu] at g; cases g.1
  | some b =>
    refine .inr ⟨askUsdc L (c.ata (bytes s (receiverAt s .usdc) 32)) (c.ata L),
      ⟨_, (receiver_in s .usdc).imp (·.trans R.parties.1) (·.trans R.parties.2), .inr (.inr (.inl rfl))⟩, fun c' F => ?_⟩
    have k0 : c'.keys 0 = L := F.keys 0 _ rfl
    have k1 : c'.keys 1 = c.ata (bytes s (receiverAt s .usdc) 32) := F.keys 1 _ rfl
    have k2 : c'.keys 2 = c.ata L := F.keys 2 _ rfl
    have hm := (receiver_in s .usdc).imp (·.trans R.parties.1) (·.trans R.parties.2)
    have st := do_usdc (tre := le c.treasury) (le (c'.keys 0)) vl hf hu (fun _ => ⟨R.free, by rw [receiver_le]; exact (R.party _ hm).2.2⟩)
    have r1 : (view c l L).sol = l.sol L := rfl
    have rich := R.rich
    have hd : said c' (askUsdc L (c.ata (bytes s (receiverAt s .usdc) 32)) (c.ata L)).data = some (.payOut .usdc) := rfl
    refine R.next F hd k0 st rfl rfl rfl rfl (by simp only [r1]; omega)
      ⟨F.count, by rw [k2, k0, F.same.ata], .inr (by rw [k1, receiver_addr S.len, F.same.ata])⟩ ?_ ?_
    · intro H J w h h' d N e hd run mono
      subst e
      exact pay_out_usdc_kept N (F.same.possible hist.good.1) (by rw [k0]; exact R.data) (by rw [k0]; exact F.same.stored S) hd run (by rw [k0]; have := R.small; omega)
    · intro l' s' R' g1 g2
      exact out_sol R' (by rw [g1]; exact hf) (by rw [g1]) (by rw [g2])

theorem out_all (R : Ready least c l es0 L m1 m2 s) (hd : (read s).phase = .active → (read s).deadline ≤ c.now) : Out least L m1 m2 es0 4 c l := by
  have S := R.stored
  obtain ⟨more, hist, -⟩ := R.hist
  have vl : (view c l L).loan = some (read s) := by simp only [view, R.data]
  by_cases hf : (read s).phase.final
  · exact (out_usdc R hf).more
  have rich := R.rich
  cases hp : (read s).phase <;> simp only [hp, Phase.final, Bool.false_eq_true, not_false_eq_true, not_true_eq_false] at hf
  · refine .inr ⟨askCancel L (makerOf s), ⟨_, (maker_in s).imp (·.trans R.parties.1) (·.trans R.parties.2), .inl rfl⟩, fun c' F => ?_⟩
    have k0 : c'.keys 0 = makerOf s := F.keys 0 _ rfl
    have k1 : c'.keys 1 = L := F.keys 1 _ rfl
    have st : step (le c.treasury) (view c l L) (le (c'.keys 0)) .cancel =
        some ({ view c l L with loan := some { read s with phase := .cancelled, endedAt := c.now } }, []) := by
      have : (view c l L).now = c.now := rfl
      simp only [step, rule, vl, Loan.act, hp, k0, maker_le, and_self, ite_true, World.moves, reduceCtorEq, ite_false, this]
    refine R.next F (a := .cancel) rfl k1 st rfl rfl rfl rfl rich ⟨F.count, by rw [k0]; exact F.signed _ rfl⟩ ?_ ?_
    · intro H J w h h' d N e hd run _
      subst e
      exact cancel_kept N (F.same.possible hist.good.1) ⟨s, by rw [k1]; exact R.data, by rw [k1]; exact F.same.stored S⟩ hd run
    · intro l' s' R' g1 g2; exact out_usdc R' (by rw [g1]; rfl)
  · refine .inr ⟨askClaim L (lenderIn s), ⟨_, .inr R.parties.2, .inr (.inl rfl)⟩, fun c' F => ?_⟩
    have k0 : c'.keys 0 = lenderIn s := F.keys 0 _ rfl
    have k1 : c'.keys 1 = L := F.keys 1 _ rfl
    have st : step (le c.treasury) (view c l L) (le (c'.keys 0)) .claim =
        some ({ view c l L with loan := some { read s with phase := .defaulted, endedAt := c.now } }, []) := by
      have : (view c l L).now = c.now := rfl
      have g : le (c'.keys 0) = (read s).lender := by rw [k0]; rfl
      simp only [step, rule, vl, Loan.act, hp, g, this, hd hp, and_self, ite_true, World.moves, reduceCtorEq, ite_false]
    refine R.next F (a := .claim) rfl k1 st rfl rfl rfl rfl rich ⟨F.count, by rw [k0]; exact F.signed _ rfl⟩ ?_ ?_
    · intro H J w h h' d N e hd run _
      subst e
      exact claim_kept N (F.same.possible hist.good.1) ⟨s, by rw [k1]; exact R.data, by rw [k1]; exact F.same.stored S⟩ hd run
    · intro l' s' R' g1 g2; exact out_usdc R' (by rw [g1]; rfl)

end Code
