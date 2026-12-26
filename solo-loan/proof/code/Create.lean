import Step
/-!
# Create, from the call data to the balances

`NewLoan` says what the 129 bytes of a new loan are, `create_spec` that `logic.rs` writes exactly these. Then the four parts, as for the payouts:
the exact answer of the code (`create_exact`), what a successful call did (`create`), that a call which the specification allows succeeds
(`create_works`), and that the network keeps the result (`create_kept`). At the end: an address is used only once (`create_once`).
-/
open Aeneas Aeneas.Std Result loan_core SoloLoan

namespace Code

/-! ## The bytes of a new loan -/

/-- **The bytes `s` of a new offer**, made from the call data `d`, the maker's address `k` and the bump `b`. -/
structure NewLoan (d k : List U8) (b : Nat) (s : List U8) : Prop where
  len : s.length = 129
  /-- open -/
  phase : number s 0 1 = 1
  /-- the terms are copied from the call data -/
  block : bytes s 1 30 = bytes d 9 30
  deadline : number s 31 8 = 0
  endedAt : number s 39 8 = 0
  /-- the maker stands at both places -/
  borrower : bytes s 47 32 = k
  lender : bytes s 79 32 = k
  id : number s 111 8 = number d 1 8
  bump : number s 119 1 = b
  /-- the SOL that the maker brings, if his side is in SOL -/
  owed : number s 120 8 = if (terms d 9).coinOf (terms d 9).side = .sol then (terms d 9).stake (terms d 9).side else 0
  unpaid : number s 128 1 = 0

theorem number_zeros (i n : Nat) : number (List.replicate 129 0#u8) i n = 0 := by
  have : ∀ m, le (List.replicate m 0#u8) = 0 := by intro m; induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ, le, ih]
  simp only [number, bytes, List.drop_replicate, List.take_replicate, this]

/-- `create` of `logic.rs`: if the principal and its fee fit in 64 bits, the bytes of the new offer and what the maker brings in; else error 108. -/
theorem create_spec (st : Array U8 129#usize) (d : Slice U8) (k : Array U8 32#usize) (b : U8) (hz : st.val = List.replicate 129 0#u8)
    (hd : d.val.length = 39) :
    let t := terms d.val 9
    logic.create st d k b ⦃ r => (t.P + SoloLoan.fee t.P < 2 ^ 64 ∧ ∃ p, r = (.Ok p, r.2) ∧ coinOf p.coin.val = t.coinOf t.side ∧
        p.amount.val = t.stake t.side ∧ NewLoan d.val k.val b.val r.2.val) ∨
      (¬ t.P + SoloLoan.fee t.P < 2 ^ 64 ∧ r = (.Err logic.Error.AMOUNT, r.2)) ⦄ := by
  intro t
  have k32 : k.val.length = 32 := by simp
  have hk : (Array.to_slice k).val = k.val := by simp [Array.to_slice]
  have kb : bytes k.val 0 32 = k.val := by have := bytes_all (s := k.val); rwa [k32] at this
  unfold logic.create
  simp only [lift, ok_bind]
  apply WP.spec_bind (update_spec st logic.PHASE logic.OPEN (by simp)); intro s1 h1
  apply WP.spec_bind (copy_spec s1 logic.TERMS d 9#usize 30#usize (by simp) (by simp [hd])); intro s2 h2
  apply WP.spec_bind (copy_spec s2 logic.BORROWER (Array.to_slice k) 0#usize 32#usize (by simp) (by rw [hk, k32]; simp)); intro s3 h3
  apply WP.spec_bind (copy_spec s3 logic.LENDER (Array.to_slice k) 0#usize 32#usize (by simp) (by rw [hk, k32]; simp)); intro s4 h4
  apply WP.spec_bind (copy_spec s4 logic.ID d 1#usize 8#usize (by simp) (by simp [hd])); intro s5 h5
  apply WP.spec_bind (update_spec s5 logic.BUMP b (by simp)); intro s6 h6
  have h1 : s1.val = splice st.val 0 [logic.OPEN] := by simpa using h1
  have h2 : s2.val = splice s1.val 1 (bytes d.val 9 30) := by simpa using h2
  have h3 : s3.val = splice s2.val 47 k.val := by rw [hk] at h3; rw [← kb]; simpa using h3
  have h4 : s4.val = splice s3.val 79 k.val := by rw [hk] at h4; rw [← kb]; simpa using h4
  have h5 : s5.val = splice s4.val 111 (bytes d.val 1 8) := by simpa using h5
  have h6 : s6.val = splice s5.val 119 [b] := by simpa using h6
  have d30 : (bytes d.val 9 30).length = 30 := bytes_len (by omega)
  have d8 : (bytes d.val 1 8).length = 8 := bytes_len (by omega)
  -- what each write leaves alone
  have o1 : ∀ i n, i + n ≤ 129 → 1 ≤ i → bytes s1.val i n = bytes st.val i n := fun i n a g => by
    rw [h1]; exact bytes_out (by simp) (by simpa using a) (.inr (by simpa using g))
  have o2 : ∀ i n, i + n ≤ 129 → i + n ≤ 1 ∨ 31 ≤ i → bytes s2.val i n = bytes s1.val i n := fun i n a g => by
    rw [h2]; exact bytes_out (by rw [d30]; simp) (by simpa using a) (by rw [d30]; exact g)
  have o3 : ∀ i n, i + n ≤ 129 → i + n ≤ 47 ∨ 79 ≤ i → bytes s3.val i n = bytes s2.val i n := fun i n a g => by
    rw [h3]; exact bytes_out (by rw [k32]; simp) (by simpa using a) (by rw [k32]; exact g)
  have o4 : ∀ i n, i + n ≤ 129 → i + n ≤ 79 ∨ 111 ≤ i → bytes s4.val i n = bytes s3.val i n := fun i n a g => by
    rw [h4]; exact bytes_out (by rw [k32]; simp) (by simpa using a) (by rw [k32]; exact g)
  have o5 : ∀ i n, i + n ≤ 129 → i + n ≤ 111 ∨ 119 ≤ i → bytes s5.val i n = bytes s4.val i n := fun i n a g => by
    rw [h5]; exact bytes_out (by rw [d8]; simp) (by simpa using a) (by rw [d8]; exact g)
  have o6 : ∀ i n, i + n ≤ 129 → i + n ≤ 119 ∨ 120 ≤ i → bytes s6.val i n = bytes s5.val i n := fun i n a g => by
    rw [h6]; exact bytes_out (by simp) (by simpa using a) (by simpa using g)
  have zero : ∀ i n, bytes s6.val i n = bytes st.val i n → number s6.val i n = 0 := fun i n g => by
    rw [number, g, hz]; exact number_zeros i n
  -- the six written fields, and the four that stay zero
  have f0 : number s6.val 0 1 = 1 := by
    rw [number, o6 _ _ (by omega) (by omega), o5 _ _ (by omega) (by omega), o4 _ _ (by omega) (by omega), o3 _ _ (by omega) (by omega),
      o2 _ _ (by omega) (by omega), h1]
    exact (number_set logic.OPEN (by simp)).trans (by simp [logic.OPEN])
  have f1 : bytes s6.val 1 30 = bytes d.val 9 30 := by
    rw [o6 _ _ (by omega) (by omega), o5 _ _ (by omega) (by omega), o4 _ _ (by omega) (by omega), o3 _ _ (by omega) (by omega), h2,
      bytes_in (by rw [d30]; simp) (le_refl _) (by rw [d30]), Nat.sub_self]
    have := bytes_all (s := bytes d.val 9 30); rwa [d30] at this
  have f47 : bytes s6.val 47 32 = k.val := by
    rw [o6 _ _ (by omega) (by omega), o5 _ _ (by omega) (by omega), o4 _ _ (by omega) (by omega), h3,
      bytes_in (by rw [k32]; simp) (le_refl _) (by rw [k32]), Nat.sub_self, kb]
  have f79 : bytes s6.val 79 32 = k.val := by
    rw [o6 _ _ (by omega) (by omega), o5 _ _ (by omega) (by omega), h4, bytes_in (by rw [k32]; simp) (le_refl _) (by rw [k32]), Nat.sub_self, kb]
  have f111 : number s6.val 111 8 = number d.val 1 8 := by
    rw [number, o6 _ _ (by omega) (by omega), h5, bytes_in (by rw [d8]; simp) (le_refl _) (by rw [d8]), Nat.sub_self]
    have := bytes_all (s := bytes d.val 1 8); rw [d8] at this; rw [this, number]
  have f119 : number s6.val 119 1 = b.val := by rw [h6]; exact number_set b (by simp)
  have f31 : number s6.val 31 8 = 0 := zero _ _ (by
    rw [o6 _ _ (by omega) (by omega), o5 _ _ (by omega) (by omega), o4 _ _ (by omega) (by omega), o3 _ _ (by omega) (by omega),
      o2 _ _ (by omega) (by omega), o1 _ _ (by omega) (by omega)])
  have f39 : number s6.val 39 8 = 0 := zero _ _ (by
    rw [o6 _ _ (by omega) (by omega), o5 _ _ (by omega) (by omega), o4 _ _ (by omega) (by omega), o3 _ _ (by omega) (by omega),
      o2 _ _ (by omega) (by omega), o1 _ _ (by omega) (by omega)])
  have f120 : number s6.val 120 8 = 0 := zero _ _ (by
    rw [o6 _ _ (by omega) (by omega), o5 _ _ (by omega) (by omega), o4 _ _ (by omega) (by omega), o3 _ _ (by omega) (by omega),
      o2 _ _ (by omega) (by omega), o1 _ _ (by omega) (by omega)])
  have f128 : number s6.val 128 1 = 0 := zero _ _ (by
    rw [o6 _ _ (by omega) (by omega), o5 _ _ (by omega) (by omega), o4 _ _ (by omega) (by omega), o3 _ _ (by omega) (by omega),
      o2 _ _ (by omega) (by omega), o1 _ _ (by omega) (by omega)])
  have ht : terms s6.val 1 = t := terms_congr f1
  -- the stake, and the SOL owed
  apply WP.spec_bind (index_spec s6 logic.SIDE (by simp)); intro x hx
  have hx : sideOf x.val = t.side := by rw [hx, SIDE_val, ← ht]; rfl
  apply WP.spec_bind (stake_spec s6 x); rw [ht, hx]
  rintro r (⟨g1, p, rfl, g2, g3⟩ | ⟨g1, rfl⟩)
  swap
  · simp only [branch_err, residual_err, ok_bind, WP.spec_ok]; exact .inr ⟨by omega, trivial⟩
  simp only [branch_ok, ok_bind]
  split
  · rename_i g
    have g := coinOf_sol.mp g
    apply WP.spec_bind (put_spec s6 logic.SOL_OWED p.amount (by simp)); intro s7 h7
    rw [SOL_OWED_val] at h7
    have o7 : ∀ i n, i + n ≤ 129 → i + n ≤ 120 ∨ 128 ≤ i → bytes s7.val i n = bytes s6.val i n := fun i n a q => by
      rw [h7]; exact bytes_out (by simp) (by simpa using a) (by simpa using q)
    have n7 : ∀ i n, i + n ≤ 129 → i + n ≤ 120 ∨ 128 ≤ i → number s7.val i n = number s6.val i n := fun i n a q => by
      rw [number, o7 i n a q, number]
    rw [WP.spec_ok]
    refine .inl ⟨g1, p, rfl, g2, g3, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [n7 _ _ (by omega) (by omega), f0]
    · rw [o7 _ _ (by omega) (by omega), f1]
    · rw [n7 _ _ (by omega) (by omega), f31]
    · rw [n7 _ _ (by omega) (by omega), f39]
    · rw [o7 _ _ (by omega) (by omega), f47]
    · rw [o7 _ _ (by omega) (by omega), f79]
    · rw [n7 _ _ (by omega) (by omega), f111]
    · rw [n7 _ _ (by omega) (by omega), f119]
    · rw [h7, number_put (by simp) (by scalar_tac), g3, ite_eq_left (g2.symm.trans g)]
    · rw [n7 _ _ (by omega) (by omega), f128]
  · rename_i g
    rw [WP.spec_ok]
    exact .inl ⟨g1, p, rfl, g2, g3, by simp, f0, f1, f31, f39, f47, f79, f111, f119,
      by rw [f120, ite_eq_right (fun q => g (coinOf_sol.mpr (g2.trans q)))], f128⟩

/-- The new bytes, as the specification reads them: an open offer with these terms, the maker at both places. -/
theorem read_new {d k s : List U8} {b : Nat} (O : NewLoan d k b s) :
    read s = { phase := .opened, terms := terms d 9, deadline := 0, endedAt := 0, borrower := le k, lender := le k, id := number d 1 8, bump := b,
               usdcPaid := false,
               solOwed := if (terms d 9).coinOf (terms d 9).side = .sol then (terms d 9).stake (terms d 9).side else 0 } := by
  have h1 : number s 47 32 = le k := by rw [number, O.borrower]
  have h2 : number s 79 32 = le k := by rw [number, O.lender]
  simp only [read, O.phase, terms_congr O.block, O.deadline, O.endedAt, h1, h2, O.id, O.bump, O.owed, O.unpaid]
  simp [phaseOf, signed]

/-- With the saved maker, id and bump the program signs for exactly the address that these seeds give. -/
theorem NewLoan.signs {c : Call} {d k s : List U8} {b : Nat} {L : Address} (O : NewLoan d k b s) (h : c.derive k (number d 1 8) b = some L) : c.Signs s L := by
  unfold Call.Signs; rw [O.id, O.bump]
  split
  · rw [O.borrower]; exact h
  · rw [O.lender]; exact h

/-- **The new bytes are a proper loan.** -/
theorem NewLoan.stored {c : Call} {d k s : List U8} {b : Nat} {L : Address} (O : NewLoan d k b s) (h : c.derive k (number d 1 8) b = some L)
    (pk : Person c k) (h1 : number d 9 1 ≤ 1) (h2 : number d 10 1 ≤ 1) (f : (terms d 9).P + SoloLoan.fee (terms d 9).P < 2 ^ 64) : Stored c L s where
  len := O.len
  phase := by rw [O.phase]; omega
  side := by
    have := number_bytes (s := s) (i := 1) (j := 0) (n := 30) (m := 1) (by omega); rw [← this, O.block, number_bytes (by omega)]; exact h1
  kind := by
    have := number_bytes (s := s) (i := 1) (j := 1) (n := 30) (m := 1) (by omega); rw [← this, O.block, number_bytes (by omega)]; exact h2
  fee := by rw [terms_congr O.block]; exact f
  signs := O.signs h
  address := ⟨_, _, _, pk.1, h⟩
  borrower := by rw [O.borrower]; exact pk
  lender := by rw [O.lender]; exact pk
  maker _ := by rw [O.borrower, O.lender]

/-! ## The code -/

variable {H : Type} {J : actions.Host H} {c : Call} {w : H → Ledger} {early : H → Prop} {live : Prop}
  {h h' : H} {d : Slice U8} {least : Address → Nat}

/-- The accounts after the first payment: the maker `S` added what `L` lacks for the rent. -/
noncomputable def Ledger.topUp (l : Ledger) (c : Call) (L S F : Address) : Ledger := l.bring c .sol L S F (c.rent - l.sol L)

/-- What the payments of the maker do to the lamports. -/
theorem bring_sol_other {l : Ledger} {coin : Coin} {L S F k : Address} {x : Nat} (h1 : k ≠ S) (h2 : k ≠ L) :
    (l.bring c coin L S F x).sol k = l.sol k := by
  unfold Ledger.bring; split
  · rfl
  · cases coin
    · exact move_ne _ _ h1 h2
    · simp
theorem bring_sol_to {l : Ledger} {L S F : Address} {x : Nat} (h : S ≠ L) : (l.bring c .sol L S F x).sol L = l.sol L + x := by
  unfold Ledger.bring; split
  · rename_i g; rw [g]; rfl
  · exact move_to _ _ h
theorem bring_sol_loan {l : Ledger} {coin : Coin} {L S F : Address} {x : Nat} (h : S ≠ L) : l.sol L ≤ (l.bring c coin L S F x).sol L := by
  cases coin
  · rw [bring_sol_to h]; omega
  · unfold Ledger.bring; split <;> simp
theorem topUp_acc (l : Ledger) (c : Call) (L S F : Address) : (l.topUp c L S F).acc = l.acc := by unfold Ledger.topUp Ledger.bring; split <;> rfl
theorem topUp_maker {l : Ledger} {L S F : Address} (h : S ≠ L) : (l.topUp c L S F).sol S = l.sol S - (c.rent - l.sol L) := by
  unfold Ledger.topUp Ledger.bring; split
  · rename_i g; rw [g]; rfl
  · exact move_from _ _ h

/-- The canonical address of a maker and an id is a loan address. -/
theorem canonical_loan (N : Solana J c w) (V : Live J c w early) (h : H) {m : Address} {id : Nat} (hk : c.known m) (hm : m.length = 32) (hi : id < 2 ^ 64) :
    c.LoanAddress (c.canonical m id).1 := by
  have e1 : (Array.make 32#usize m (by simpa using hm)).val = m := by simp [Array.make]
  obtain ⟨⟨k, b⟩, e⟩ := V.loan_address h (Array.make 32#usize m (by simpa using hm)) (UScalar.ofNatCore id hi) (by rw [e1]; exact hk)
  obtain ⟨h1, h2⟩ := N.loan_address h _ _ k b e
  have e2 : (UScalar.ofNatCore (ty := .U64) id hi).val = id := by simp
  rw [e1, e2] at h1 h2
  rw [← h1]; exact ⟨_, _, _, hk, h2⟩

/-- **When create succeeds, exactly.** Six accounts, the maker signed, L is the canonical address, U is its USDC account and exists, the fee fits, L is
unused, and the maker can pay the missing rent and then his side. -/
structure CanCreate (c : Call) (l : Ledger) (d : List U8) : Prop where
  count : c.count = 6
  signed : c.signed (c.keys 0)
  address : c.keys 1 = (c.canonical (c.keys 0) (number d 1 8)).1
  account : c.keys 2 = c.ata (c.keys 1)
  exists' : ∃ a, l.acc (c.ata (c.keys 1)) = .usdc a
  fee : (terms d 9).P + SoloLoan.fee (terms d 9).P < 2 ^ 64
  unused : l.acc (c.keys 1) = .wallet
  rent : Brings c l .sol (c.keys 1) (c.keys 0) (c.keys 3) (c.rent - l.sol (c.keys 1))
  stake : Brings c (l.topUp c (c.keys 1) (c.keys 0) (c.keys 3)) ((terms d 9).coinOf (terms d 9).side) (c.keys 1) (c.keys 0) (c.keys 3)
    ((terms d 9).stake (terms d 9).side)

/-- **The code, exactly.** Then the missing rent and the maker's side were paid, and L has the bytes of the new offer. -/
theorem create_exact (N : Solana J c w) (V : live → Live J c w early) (h : H) (P : Possible c (w h)) (E : live → early h)
    (W : live → (w h).acc (c.keys 0) = .wallet) (hd : d.val.length = 39) :
    let t := terms d.val 9
    Exact live (actions.create J h d) (CanCreate c (w h) d.val)
      (fun h' => ∃ s b, NewLoan d.val (c.keys 0) b s ∧ (c.keys 1, b) = c.canonical (c.keys 0) (number d.val 1 8) ∧
        c.derive (c.keys 0) (number d.val 1 8) b = some (c.keys 1) ∧
        w h' = (((w h).topUp c (c.keys 1) (c.keys 0) (c.keys 3)).bring c (t.coinOf t.side) (c.keys 1) (c.keys 0) (c.keys 3) (t.stake t.side)).write (c.keys 1) s) := by
  intro t
  unfold actions.create
  check count_reads N V h 6#usize
  · intro hc; simpa using hc.count
  rintro - hn -
  have hn : c.count = 6 := by simpa using hn
  check signed_reads N V h 0#usize (by simp [hn])
  · intro hc; simpa using hc.signed
  rintro - sg -
  rw [v0] at sg
  refine Exact.read (Q := fun k => k.val = c.keys 0) (fun k e => by simpa using N.key h 0#usize k e) (fun lv => (V lv).key h 0#usize (by simp [hn])) ?_
  intro k hk
  refine Exact.pure (num_spec d 1#usize 8#usize (by simp [hd]) (by simp)) ?_
  intro id hid
  have hid : id.val = number d.val 1 8 := by simpa using hid
  refine Exact.read (Q := fun r => (r.1.val, r.2.val) = c.canonical (c.keys 0) (number d.val 1 8) ∧
    c.derive (c.keys 0) (number d.val 1 8) r.2.val = some r.1.val) (fun r e => ?_) (fun lv => (V lv).loan_address h k id (by rw [hk]; exact N.signer_known _ sg)) ?_
  · have := N.loan_address h k id r.1 r.2 e; rwa [hk, hid] at this
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  simp only at ha hb
  simp only [Std.uncurry]
  check is_reads N V h 1#usize (by simp [hn]) a
  · intro hc; rw [v1, hc.address, ← ha]
  rintro - hL -
  rw [v1] at hL; rw [← hL] at ha hb
  have la : c.LoanAddress (c.keys 1) := ⟨_, _, _, N.signer_known _ sg, hb⟩
  check usdc_account_reads N V h 2#usize 1#usize (by simp [hn]) (by simp [hn]) (fun _ => .inr (by simpa using la))
  · intro hc; simpa using hc.account
  rintro - hU -
  have hU' : c.keys 2 = c.ata (c.keys 1) := by simpa using hU
  check token_reads N V h 2#usize (by simp [hn]) (o := c.keys 1) (.inr la) (by simpa using hU')
  · intro hc; rw [v2, hU']; exact hc.exists'
  rintro - hu -
  rw [v2, hU'] at hu
  refine Exact.pure (create_spec _ d k b (by simp [Array.repeat]) hd) ?_
  rintro ⟨r, st⟩ (⟨hf, p, e, p1, p2, O⟩ | ⟨hf, e⟩)
  swap
  · cases e; simp only [Std.uncurry, branch_err, residual_err, ok_bind]; exact Exact.no fun _ hc => hf hc.fee
  cases e; simp only [hk] at O
  simp only [Std.uncurry, branch_ok, ok_bind]
  have sL : c.keys 0 ≠ c.keys 1 := ((signer_person N sg).2 _ la).1
  act create_loan_exact N V h st 0#usize 1#usize (c.keys 3) (by simp [hn]) (by simp [hn]) P E (by rw [v1]; exact O.signs hb) (by simpa using la)
  · intro hc; rw [v0, v1]; exact ⟨hc.unused, hc.rent⟩
  rintro g1 hc ⟨w1, e1⟩
  rw [v0, v1] at hc w1
  obtain ⟨hw, hr⟩ := hc
  change w g1 = ((w h).topUp c (c.keys 1) (c.keys 0) (c.keys 3)).write (c.keys 1) _ at w1
  have P1 : Possible c ((w h).topUp c (c.keys 1) (c.keys 0) (c.keys 3)) := P.bring hr
  have nl := P1.no_token la
  have same := topUp_acc (w h) c (c.keys 1) (c.keys 0) (c.keys 3)
  act bring_exact N V g1 p 0#usize 3#usize 1#usize 2#usize (by simp [hn]) (by simp [hn]) (by simp [hn]) (by simp [hn]) (.inr (by simpa using la)) hU
    (by rw [w1]; exact (P1.write _).fits) e1 (fun lv _ _ => by rw [w1, v0]; simp only [Ledger.write, set_ne _ _ sL, same]; exact W lv)
  · intro hc; rw [v0, v1, v3, w1, p1, p2, brings_write nl sL]; exact hc.stake
  rintro g2 hs ⟨w2, -⟩
  rw [v0, v1, v3, w1, p1, p2, brings_write nl sL] at hs
  rw [v0, v1, v3, w1, p1, p2, write_bring nl] at w2
  refine Exact.last (save_exact N V g2 1#usize (by simp [hn]) st (s := List.replicate 129 0#u8) (by rw [w2, v1]; simp) (by simp)) (fun _ => trivial) ?_
  rintro g3 - ⟨w3, -⟩
  refine ⟨⟨hn, sg, by rw [← ha], hU', hu, hf, hw, hr, hs⟩, st.val, b.val, O, ha, hb, ?_⟩
  rw [w3, w2, v1, write_write]

/-! ## The four statements -/

/-- **(S)** The address was unused and is the canonical one for this maker and id; the maker signed, and paid the missing rent and his side. Now there is a proper loan. -/
theorem create (N : Solana J c w) {id b : Nat} {t : Terms} (P : Possible c (w h)) (hd : said c d.val = some (.create id b t))
    (e : actions.run J h d = ok (.Ok (), h')) :
    c.count = 6 ∧ c.signed (c.keys 0) ∧ c.keys 2 = c.ata (c.keys 1) ∧ (c.keys 1, b) = c.canonical (c.keys 0) id ∧
    (w h).acc (c.keys 1) = .wallet ∧ Did c (w h) (w h') (c.keys 1) (c.keys 3) (c.keys 0) (.create id b t) := by
  obtain ⟨D, h0, rfl, rfl, rfl⟩ := said_inv hd
  have hl : d.val.length = 39 := by rw [D.2.1, h0]; rfl
  rw [(run_action D).1 h0] at e
  obtain ⟨C, s, b, O, hb, hs, hw⟩ := (create_exact (live := False) (early := fun _ => True) N False.elim h P False.elim False.elim hl).1 h' e
  have eb : (c.canonical (c.keys 0) (number d.val 1 8)).2 = b := by rw [← hb]
  have hL : c.LoanAddress (c.keys 1) := ⟨_, _, _, N.signer_known _ C.signed, hs⟩
  have k32 : (c.keys 0).length = 32 := N.address 0 (by rw [C.count]; omega)
  rw [eb]
  refine ⟨C.count, C.signed, C.account, hb, C.unused, ?_⟩
  rw [hw]
  refine ((Moved.bring N P hL k32 C.signed C.rent).trans (Moved.bring N (P.bring C.rent) hL k32 C.signed C.stake)).did hL ?_ (by simp)
    (O.stored hs (signer_person N C.signed) (D.2.2.1 h0).1 (D.2.2.1 h0).2 C.fee)
  obtain ⟨a, ha⟩ := C.exists'
  simp only [rule, view, C.unused, ha, Option.isSome_some, C.fee, and_self, ite_true, read_new O]; rfl

/-- **(C)** The maker has the missing rent and his side; SOL that lies at L already counts for the rent, so nobody can block an offer by sending some. -/
theorem create_works (N : Solana J c w) (V : Live J c w early) {id b : Nat} {t : Terms} (P : Possible c (w h)) (E : early h)
    (hd : said c d.val = some (.create id b t)) (hL : c.keys 1 = (c.canonical (c.keys 0) id).1) (hn : (w h).acc (c.keys 1) = .wallet)
    (spec : (step (le c.treasury) (view c (w h) (c.keys 1)) (le (c.keys 0)) (.create id b t)).isSome)
    (hc : c.count = 6) (sg : c.signed (c.keys 0)) (hu : c.keys 2 = c.ata (c.keys 1)) (hm : (w h).acc (c.keys 0) = .wallet)
    (rent : c.rent - (w h).sol (c.keys 1) + (if t.coinOf t.side = .sol then t.stake t.side else 0) ≤ (w h).sol (c.keys 0))
    (pay : t.coinOf t.side = .usdc → CanPay c (w h) .usdc (c.keys 0) (c.keys 3) (t.stake t.side)) :
    ∃ h', actions.run J h d = ok (.Ok (), h') := by
  obtain ⟨D, h0, rfl, rfl, rfl⟩ := said_inv hd
  have hl : d.val.length = 39 := by rw [D.2.1, h0]; rfl
  rw [(run_action D).1 h0]
  refine (create_exact (live := True) N (fun _ => V) h P (fun _ => E) (fun _ => hm) hl).2 trivial ?_
  obtain ⟨s, ms, v, h2, h3⟩ := step_inv spec
  obtain ⟨a, ha⟩ : ∃ a, (w h).acc (c.ata (c.keys 1)) = .usdc a := by
    cases ha : (w h).acc (c.ata (c.keys 1)) with
    | usdc a => exact ⟨a, rfl⟩
    | _ => simp [rule, view, hn, ha] at h2
  simp only [rule, view, hn, ha] at h2
  split at h2
  swap
  · simp at h2
  rename_i hf
  simp only [Option.some.injEq, Prod.mk.injEq] at h2; obtain ⟨-, rfl⟩ := h2
  have la : c.LoanAddress (c.keys 1) := by rw [hL]; exact canonical_loan N V h (N.signer_known _ sg) (N.address 0 (by omega)) number_lt
  have sL : c.keys 0 ≠ c.keys 1 := ((signer_person N sg).2 _ la).1
  have r : Brings c (w h) .sol (c.keys 1) (c.keys 0) (c.keys 3) (c.rent - (w h).sol (c.keys 1)) := .inr ⟨hm, sg, by omega⟩
  obtain ⟨u, h4, h5⟩ := moves_cons h3
  have h6 := move_bring N P la (P.no_token la) sg r
  have h4 := (h6.symm.trans h4).symm
  simp only [Option.some.injEq] at h4; subst h4
  have acc1 := topUp_acc (w h) c (c.keys 1) (c.keys 0) (c.keys 3)
  refine ⟨hc, sg, hL, hu, ⟨a, ha⟩, hf.2, hn, r, brings_of_move (moves_head h5) ?_⟩
  cases hcoin : (terms d.val 9).coinOf (terms d.val 9).side with
  | usdc =>
    have pay := pay hcoin
    unfold CanPay at pay ⊢; rw [acc1]; exact pay
  | sol =>
    simp only [hcoin, ite_true] at rent
    refine .inr ⟨by rw [acc1]; exact hm, sg, ?_⟩
    rw [topUp_maker sL]; omega

/-- **(K)** L ends with at least the minimum; the maker ends empty or with the minimum of a wallet. -/
theorem create_kept (N : Solana J c w) {id b : Nat} {t : Terms} (P : Possible c (w h)) (hd : said c d.val = some (.create id b t))
    (e : actions.run J h d = ok (.Ok (), h')) (hL : least (c.keys 1) ≤ c.rent)
    (hS : (w h').sol (c.keys 0) = 0 ∨ least (c.keys 0) ≤ (w h').sol (c.keys 0)) : RentRule least (w h) (w h') := by
  obtain ⟨D, h0, -⟩ := said_inv hd
  have hl : d.val.length = 39 := by rw [D.2.1, h0]; rfl
  rw [(run_action D).1 h0] at e
  obtain ⟨C, s, b, -, -, hs, hw⟩ := (create_exact (live := False) (early := fun _ => True) N False.elim h P False.elim False.elim hl).1 h' e
  have sL : c.keys 0 ≠ c.keys 1 := ((signer_person N C.signed).2 _ ⟨_, _, _, N.signer_known _ C.signed, hs⟩).1
  intro k
  by_cases a : k = c.keys 0
  · subst a; exact hS.imp_right .inl
  rw [hw, write_sol]
  by_cases g : k = c.keys 1
  · subst g
    refine .inr (.inl (hL.trans (le_trans ?_ (bring_sol_loan sL))))
    rw [Ledger.topUp, bring_sol_to sL]; omega
  · exact .inr (.inr ((bring_sol_other a g).trans (bring_sol_other a g)))

/-- **Never twice at one address.** At an address that holds anything of this program (an open loan, one that ended, a receipt after all payouts, even
other data) no create succeeds, whoever signs and whatever the terms are. That it stays so is
part of `Did`: an action leaves a loan at its own address (`sound`) and does not touch any other loan (`others`). -/
theorem create_once (N : Solana J c w) (P : Possible c (w h)) (hd : number d.val 0 1 = 0) (used : (w h).acc (c.keys 1) ≠ .wallet) :
    actions.run J h d ≠ ok (.Ok (), h') := by
  intro e
  exact used (create N P ((said_of (run_decodes e)).1 hd) e).2.2.2.2.1

end Code
