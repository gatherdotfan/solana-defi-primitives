import View
/-!
# One proof for both directions

`Exact live m can post`: if the call `m` succeeds, `can` was true and `post` is true afterwards; and if `can` is true (and the call is made
properly, `live`), then it succeeds. So `can` is the exact condition of success, and `post` the exact effect.
`Reads live m can val e` is the same for a check that changes nothing; and if `can` is false the answer is exactly the error `e`.

A proof about an action goes through its code line by line with `Exact.check`, `Exact.call`, `Exact.pure`, and ends with `Exact.last`.
-/
open Aeneas Aeneas.Std Result loan_core SoloLoan

namespace Code

/-- `Ok` or an error code: the type `R` of the Rust. -/
abbrev Answer (α : Type) := core.result.Result α logic.Error

def Reads {α : Type} (live : Prop) (m : Result (Answer α)) (can : Prop) (val : α → Prop) (e : logic.Error) : Prop :=
  (∀ v, m = ok (.Ok v) → can ∧ val v) ∧ (live → can → ∃ v, m = ok (.Ok v)) ∧ (live → ¬ can → m = ok (.Err e))

def Exact {H : Type} (live : Prop) (m : Result (Answer Unit × H)) (can : Prop) (post : H → Prop) : Prop :=
  (∀ h', m = ok (.Ok (), h') → can ∧ post h') ∧ (live → can → ∃ h', m = ok (.Ok (), h'))

/-! ## The rules -/

theorem of_spec {α : Type} {m : Result α} {Q : α → Prop} {r : α} (h : m = ok r) (hs : m ⦃ Q ⦄) : Q r := by
  rw [h] at hs; exact (WP.spec_ok _).mp hs

theorem ok_of_spec {α : Type} {m : Result α} {p : α → Prop} (h : WP.spec m p) : ∃ v, m = ok v ∧ p v := by
  cases m with
  | ret v => exact ⟨v, rfl, (WP.spec_ok v).mp h⟩
  | vis e k => exact ((WP.spec_vis e k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

theorem bind_inv {α β : Type} {m : Result α} {f : α → Result β} {y : β} (h : (do let x ← m; f x) = ok y) :
    ∃ x, m = ok x ∧ f x = ok y := by
  cases m with
  | ret v => exact ⟨v, rfl, by simpa using h⟩
  | vis e k =>
    have h' : Aeneas.Std.bind (.vis e k) f = ok y := h
    rw [Aeneas.Std.bind_vis] at h'; simp at h'
  | div =>
    have h' : Aeneas.Std.bind .div f = ok y := h
    rw [Aeneas.Std.bind_div] at h'; simp at h'

@[simp] theorem branch_ok {T E : Type} (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok v : core.result.Result T E) = ok (.Continue v) := by
  simp [core.result.Result.Insts.CoreOpsTry.branch]
@[simp] theorem branch_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T E) = ok (.Break (.Err e)) := by
  simp [core.result.Result.Insts.CoreOpsTry.branch]
@[simp] theorem residual_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T (core.convert.FromSame E)
      (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

section
variable {H α : Type} {live can p : Prop} {post q : H → Prop}

/-- A line `check(h, ...)?;` or `let v = read(h, ...)?;`. -/
theorem Exact.check {m : Result (Answer α)} {g : Answer α → Result (Answer Unit × H)} {val : α → Prop} {e : logic.Error}
    (hm : Reads live m p val e) (he : ∀ e h', g (.Err e) ≠ ok (.Ok (), h')) (hp : can → p)
    (hk : ∀ v, p → val v → Exact live (g (.Ok v)) can post) : Exact live (do let r ← m; g r) can post := by
  constructor
  · intro h' h
    obtain ⟨r, h1, h2⟩ := bind_inv h
    cases r with
    | Ok v => obtain ⟨a, b⟩ := hm.1 v h1; exact (hk v a b).1 h' h2
    | Err e => exact absurd h2 (he e h')
  · intro l c
    obtain ⟨v, h1⟩ := hm.2.1 l (hp c)
    obtain ⟨a, b⟩ := hm.1 v h1
    obtain ⟨h', h2⟩ := (hk v a b).2 l c
    exact ⟨h', by rw [h1]; simpa using h2⟩

/-- A line `change(h, ...)?;`: a call to another program or a write. -/
theorem Exact.call {m : Result (Answer Unit × H)} {g : Answer Unit × H → Result (Answer Unit × H)} (hm : Exact live m p q)
    (he : ∀ e h1 h', g (.Err e, h1) ≠ ok (.Ok (), h')) (hp : can → p)
    (hk : ∀ h1, p → q h1 → Exact live (g (.Ok (), h1)) can post) : Exact live (do let r ← m; g r) can post := by
  constructor
  · intro h' h
    obtain ⟨⟨r, h1⟩, e1, e2⟩ := bind_inv h
    cases r with
    | Ok v => obtain ⟨a, b⟩ := hm.1 h1 e1; exact (hk h1 a b).1 h' e2
    | Err e => exact absurd e2 (he e h1 h')
  · intro l c
    obtain ⟨h1, e1⟩ := hm.2 l (hp c)
    obtain ⟨a, b⟩ := hm.1 h1 e1
    obtain ⟨h', e2⟩ := (hk h1 a b).2 l c
    exact ⟨h', by rw [e1]; simpa using e2⟩

/-- A line of plain computation. -/
theorem Exact.pure {m : Result α} {g : α → Result (Answer Unit × H)} {Q : α → Prop} (hm : m ⦃ Q ⦄)
    (hk : ∀ v, Q v → Exact live (g v) can post) : Exact live (do let r ← m; g r) can post := by
  obtain ⟨v, h1, h2⟩ := ok_of_spec hm
  rw [h1]; simpa using hk v h2

/-- A line that reads a value from the network. -/
theorem Exact.read {m : Result α} {g : α → Result (Answer Unit × H)} {Q : α → Prop} (hs : ∀ v, m = ok v → Q v) (hl : live → ∃ v, m = ok v)
    (hk : ∀ v, Q v → Exact live (g v) can post) : Exact live (do let r ← m; g r) can post := by
  constructor
  · intro h' h; obtain ⟨v, h1, h2⟩ := bind_inv h; exact (hk v (hs v h1)).1 h' h2
  · intro l c; obtain ⟨v, h1⟩ := hl l; obtain ⟨h', h2⟩ := (hk v (hs v h1)).2 l c
    exact ⟨h', by rw [h1]; simpa using h2⟩

/-- The last line. -/
theorem Exact.last {m : Result (Answer Unit × H)} (hm : Exact live m p q) (hp : can → p) (hq : ∀ h', p → q h' → can ∧ post h') :
    Exact live m can post :=
  ⟨fun h' h => hq h' (hm.1 h' h).1 (hm.1 h' h).2, fun l c => hm.2 l (hp c)⟩

/-- The code ends here with an error; `can` must be false. -/
theorem Exact.no {e : logic.Error} {h : H} (hc : live → can → False) : Exact live (ok (.Err e, h)) can post :=
  ⟨fun h' g => by simp at g, fun l c => (hc l c).elim⟩

/-- Nothing is left to do. -/
theorem Exact.done {h : H} (hc : can) (hp : post h) : Exact live (ok (.Ok (), h)) can post :=
  ⟨fun h' g => by simp at g; subst g; exact ⟨hc, hp⟩, fun _ _ => ⟨h, rfl⟩⟩

theorem Exact.iff {m : Result (Answer Unit × H)} (hm : Exact live m p post) (h : p ↔ can) : Exact live m can post :=
  ⟨fun h' g => ⟨h.mp (hm.1 h' g).1, (hm.1 h' g).2⟩, fun l c => hm.2 l (h.mpr c)⟩
end

/-- `check E` goes over one checked line. Two goals are left: the call's condition gives this check, and the rest of the code. -/
macro "check " e:term : tactic => `(tactic| (
  refine Exact.check $e (by intro e h'; simp) ?_ ?_ <;> [skip; simp only [branch_ok, ok_bind]]))
/-- `change E` goes over one line that changes something. The same two goals. -/
macro "act " e:term : tactic => `(tactic| (
  refine Exact.call $e (by intro e h1 h'; simp) ?_ ?_ <;> [skip; simp only [Std.uncurry, branch_ok, ok_bind]]))

/-! ## The checks of `actions.rs` -/

variable {H : Type} {J : actions.Host H} {c : Call} {w : H → Ledger} {early : H → Prop} {live : Prop}

theorem ne_spec (a b : Array U8 32#usize) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b ⦃ r => r = false ↔ a = b ⦄ := by
  unfold core.array.equality.PartialEqArray.ne
  have h := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 a.to_slice b.to_slice
    (by intro x y; simp [liftFun2])
  have h2 : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b =
      core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a.to_slice b.to_slice := by
    simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq, Array.to_slice, Slice.length]
  rw [h2]
  apply WP.spec_bind h; intro r hr
  have h3 : a.to_slice = b.to_slice ↔ a = b :=
    ⟨fun g => (Array.eq_iff a b).mpr (by simpa [Array.to_slice] using congrArg (fun z : Slice U8 => z.val) g), fun g => by rw [g]⟩
  rw [h3] at hr
  cases r <;> simp_all

/-- `count` accepts exactly the right number of accounts; else error 102. -/
theorem count_reads (N : Solana J c w) (V : live → Live J c w early) (h : H) (k : Usize) :
    Reads live (actions.count J h k) (c.count = k.val) (fun _ => True) logic.Error.ACCOUNT := by
  have key : ∀ x, J.count h = ok x → actions.count J h k = if c.count = k.val then ok (.Ok ()) else ok (.Err logic.Error.ACCOUNT) := by
    intro x h1
    have := N.count h x h1
    have e : x = k ↔ c.count = k.val := by rw [← this]; exact ⟨fun g => by rw [g], fun g => UScalar.eq_of_val_eq g⟩
    by_cases g : x = k
    · have g2 := e.mp g; simp [actions.count, h1, g, g2]
    · have g1 : ¬ x.val = k.val := fun q => g (UScalar.eq_of_val_eq q)
      have g2 : ¬ c.count = k.val := fun q => g (e.mpr q)
      simp [actions.count, h1, g1, g2]
  refine ⟨fun v g => ?_, fun l g => ?_, fun l g => ?_⟩
  · obtain ⟨x, h1, -⟩ := bind_inv g
    rw [key x h1] at g; split at g
    · exact ⟨by assumption, trivial⟩
    · simp at g
  · obtain ⟨x, h1⟩ := (V l).count h; exact ⟨(), by rw [key x h1, ite_eq_left g]⟩
  · obtain ⟨x, h1⟩ := (V l).count h; rw [key x h1, ite_eq_right g]

/-- `signed` accepts exactly an account that signed; else error 103. -/
theorem signed_reads (N : Solana J c w) (V : live → Live J c w early) (h : H) (i : Usize) (hi : i.val < c.count) :
    Reads live (actions.signed J h i) (c.signed (c.keys i.val)) (fun _ => True) logic.Error.SIGNER := by
  refine ⟨fun v g => ?_, fun l g => ?_, fun l g => ?_⟩
  · obtain ⟨b, h1, h2⟩ := bind_inv g
    have := N.is_signer h i b h1
    cases b
    · simp at h2
    · exact ⟨this.mp rfl, trivial⟩
  · obtain ⟨b, h1⟩ := (V l).is_signer h i hi
    have := (N.is_signer h i b h1).mpr g; subst this
    exact ⟨(), by simp [actions.signed, h1]⟩
  · obtain ⟨b, h1⟩ := (V l).is_signer h i hi
    have : b = false := by cases b with
      | false => rfl
      | true => exact absurd ((N.is_signer h i _ h1).mp rfl) g
    subst this; simp [actions.signed, h1]

/-- `is` accepts exactly the account with this address; else error 102. -/
theorem is_reads (N : Solana J c w) (V : live → Live J c w early) (h : H) (i : Usize) (hi : i.val < c.count) (k : Array U8 32#usize) :
    Reads live (actions.is J h i k) (c.keys i.val = k.val) (fun _ => True) logic.Error.ACCOUNT := by
  have key : ∀ a, J.key h i = ok a → actions.is J h i k = if c.keys i.val = k.val then ok (.Ok ()) else ok (.Err logic.Error.ACCOUNT) := by
    intro a h1
    obtain ⟨b, h2, h3⟩ := ok_of_spec (ne_spec a k)
    have e : a = k ↔ c.keys i.val = k.val := by rw [← N.key h i a h1]; exact Array.eq_iff a k
    simp only [actions.is, h1, ok_bind, h2]
    cases b
    · simp [e.mp (h3.mp rfl)]
    · have g : ¬ c.keys i.val = k.val := fun g => by have := h3.mpr (e.mpr g); simp at this
      simp [g]
  refine ⟨fun v g => ?_, fun l g => ?_, fun l g => ?_⟩
  · obtain ⟨a, h1, -⟩ := bind_inv g
    rw [key a h1] at g; split at g
    · exact ⟨by assumption, trivial⟩
    · simp at g
  · obtain ⟨a, h1⟩ := (V l).key h i hi; exact ⟨(), by rw [key a h1, ite_eq_left g]⟩
  · obtain ⟨a, h1⟩ := (V l).key h i hi; rw [key a h1, ite_eq_right g]

/-- `usdc_account` accepts exactly the USDC account of the account at `l`; else error 102. -/
theorem usdc_account_reads (N : Solana J c w) (V : live → Live J c w early) (h : H) (u l : Usize) (hu : u.val < c.count) (hl : l.val < c.count)
    (ho : live → c.Holder (c.keys l.val)) :
    Reads live (actions.usdc_account J h u l) (c.keys u.val = c.ata (c.keys l.val)) (fun _ => True) logic.Error.ACCOUNT := by
  have key : ∀ a b, J.key h l = ok a → J.ata h a = ok b → actions.usdc_account J h u l = actions.is J h u b ∧ b.val = c.ata (c.keys l.val) := by
    intro a b h1 h2
    exact ⟨by simp [actions.usdc_account, h1, h2], by rw [N.ata h a b h2, N.key h l a h1]⟩
  refine ⟨fun v g => ?_, fun lv g => ?_, fun lv g => ?_⟩
  · obtain ⟨a, h1, h3⟩ := bind_inv g; obtain ⟨b, h2, -⟩ := bind_inv h3
    obtain ⟨e1, e2⟩ := key a b h1 h2
    rw [e1] at g; rw [← e2]; exact (is_reads N V h u hu b).1 v g
  · obtain ⟨a, h1⟩ := (V lv).key h l hl; obtain ⟨b, h2⟩ := (V lv).ata h a (by rw [N.key h l a h1]; exact ho lv)
    obtain ⟨e1, e2⟩ := key a b h1 h2
    rw [e1]; exact (is_reads N V h u hu b).2.1 lv (g.trans e2.symm)
  · obtain ⟨a, h1⟩ := (V lv).key h l hl; obtain ⟨b, h2⟩ := (V lv).ata h a (by rw [N.key h l a h1]; exact ho lv)
    obtain ⟨e1, e2⟩ := key a b h1 h2
    rw [e1]; exact (is_reads N V h u hu b).2.2 lv (fun e => g (e.trans e2))

/-- `token` reads the owner and the amount of the USDC account at an ATA; if there is none, error 109. -/
theorem token_reads (N : Solana J c w) (V : live → Live J c w early) (h : H) (i : Usize) (hi : i.val < c.count) {o : Address}
    (hh : c.Holder o) (ho : c.keys i.val = c.ata o) :
    Reads live (actions.token J h i) (∃ t, (w h).acc (c.keys i.val) = .usdc t)
      (fun v => ∀ t, (w h).acc (c.keys i.val) = .usdc t → v.1.val = t.holder ∧ v.2.val = t.amount) logic.Error.TOKEN := by
  refine ⟨fun v g => ?_, fun l g => ?_, fun l g => ?_⟩
  · obtain ⟨r, h1, h2⟩ := bind_inv g
    have := N.token h i o r hh ho h1
    cases r with
    | none => simp at h2
    | some p =>
      simp at h2; subst h2
      obtain ⟨t, e1, e2, e3⟩ := this
      exact ⟨⟨t, e1⟩, fun t' e => by rw [e1] at e; cases e; exact ⟨e2, e3⟩⟩
  · obtain ⟨t, g⟩ := g
    obtain ⟨r, h1⟩ := (V l).token h i hi
    have := N.token h i o r hh ho h1
    cases r with
    | none => exact absurd g (this t)
    | some p => exact ⟨p, by simp [actions.token, h1]⟩
  · obtain ⟨r, h1⟩ := (V l).token h i hi
    have := N.token h i o r hh ho h1
    cases r with
    | none => simp [actions.token, h1]
    | some p => obtain ⟨t, e, -⟩ := this; exact absurd ⟨t, e⟩ g

/-- `load` reads an account of this program with exactly 129 bytes; any other gives error 104. -/
theorem load_reads (N : Solana J c w) (V : live → Live J c w early) (h : H) (l : Usize) (hl : l.val < c.count) :
    Reads live (actions.load J h l) (∃ s, (w h).acc (c.keys l.val) = .loan s ∧ s.length = 129)
      (fun st => (w h).acc (c.keys l.val) = .loan st.val) logic.Error.LOAN := by
  have hv : logic.LEN.val = 129 := by simp [logic.LEN]
  refine ⟨fun v g => ?_, fun lv g => ?_, fun lv g => ?_⟩
  · obtain ⟨b, h1, h2⟩ := bind_inv g
    cases b
    · simp at h2
    · obtain ⟨s, e⟩ := (N.is_ours h l _ h1).mp rfl
      simp only [ite_true] at h2
      obtain ⟨x, -, h4⟩ := bind_inv h2
      split at h4
      · simp at h4
      · have := N.data h l v s e h4
        exact ⟨⟨s, e, by rw [← this]; simp⟩, by show (w h).acc _ = .loan v.val; rw [e, this]⟩
  · obtain ⟨s, e, e2⟩ := g
    obtain ⟨b, h1⟩ := (V lv).is_ours h l hl
    have := (N.is_ours h l b h1).mpr ⟨s, e⟩; subst this
    obtain ⟨x, h3⟩ := (V lv).data_len h l hl
    have hx : x = logic.LEN := UScalar.eq_of_val_eq (by rw [N.data_len h l x s e h3, e2, hv])
    obtain ⟨st, h4⟩ := (V lv).data h l s hl e e2
    exact ⟨st, by simp [actions.load, h1, h3, hx, h4]⟩
  · obtain ⟨b, h1⟩ := (V lv).is_ours h l hl
    cases b
    · simp [actions.load, h1]
    · obtain ⟨s, e⟩ := (N.is_ours h l _ h1).mp rfl
      obtain ⟨x, h3⟩ := (V lv).data_len h l hl
      have hx : ¬ x.val = logic.LEN.val := fun hx => g ⟨s, e, by rw [← N.data_len h l x s e h3, hx, hv]⟩
      simp [actions.load, h1, h3, hx]

/-- The state is written into the loan account, which must be one already. -/
theorem save_exact (N : Solana J c w) (V : live → Live J c w early) (h : H) (l : Usize) (hl : l.val < c.count) (st : Array U8 129#usize) {s : List U8}
    (hs : (w h).acc (c.keys l.val) = .loan s) (h9 : s.length = 129) :
    Exact live (J.save h l st) True (fun h' => w h' = (w h).write (c.keys l.val) st.val ∧ (live → early h → early h')) :=
  ⟨fun h' e => ⟨trivial, N.save h l st h' s hs e, fun lv a => (V lv).keeps h h' a (.inr (.inr (.inr (.inr (.inr ⟨l, st, e⟩)))))⟩,
    fun lv _ => (V lv).save h l st s hl hs h9⟩

/-- `now` and `rent` answer the clock and the rent; the error code `e` never comes, so it may be anything. -/
theorem now_reads (N : Solana J c w) (V : live → Live J c w early) (h : H) (e : logic.Error) :
    Reads live (J.now h) True (fun t => t.val = c.now) e :=
  ⟨fun t g => ⟨trivial, N.now h t g⟩, fun lv _ => (V lv).now h, fun _ g => (g trivial).elim⟩
theorem rent_reads (N : Solana J c w) (V : live → Live J c w early) (h : H) (e : logic.Error) :
    Reads live (J.rent h) True (fun x => x.val = c.rent) e :=
  ⟨fun t g => ⟨trivial, N.rent h t g⟩, fun lv _ => (V lv).rent h, fun _ g => (g trivial).elim⟩

end Code
