import Extracted
open Aeneas Aeneas.Std

local macro "computeVault" : tactic => `(tactic|
  simp [solo_vault.balances, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, core.convert.FromSame.from, lift, core.option.Option.ok_or, *])

theorem boundary : solo_vault.balances 2#u64 0#u64 1#u64 1#u64 = .ok (.Ok (1#u64, 1#u64)) := by
  have hs : U64.checked_sub 2#u64 1#u64 = some 1#u64 := by
    have h := U64.checked_sub_bv_spec 2#u64 1#u64
    cases he : U64.checked_sub 2#u64 1#u64 <;> rw [he] at h <;> simp at h ⊢
    ext1; exact h.2
  have ha : U64.checked_add 0#u64 1#u64 = some 1#u64 := by
    have h := U64.checked_add_bv_spec 0#u64 1#u64
    cases he : U64.checked_add 0#u64 1#u64 <;> rw [he] at h <;> simp [U64.max_eq] at h ⊢
    ext1; exact h.2
  computeVault
#print axioms boundary
theorem precedence : solo_vault.balances 1#u64 18446744073709551615#u64 1#u64 0#u64 = .ok (.Err .Reserve) := by
  have hs : U64.checked_sub 1#u64 1#u64 = some 0#u64 := by
    have h := U64.checked_sub_bv_spec 1#u64 1#u64
    cases he : U64.checked_sub 1#u64 1#u64 <;> rw [he] at h <;> simp at h ⊢
    ext1; exact h.2
  have ha : U64.checked_add 18446744073709551615#u64 1#u64 = none := by
    have h := U64.checked_add_bv_spec 18446744073709551615#u64 1#u64
    cases he : U64.checked_add 18446744073709551615#u64 1#u64 <;> rw [he] at h; simp [U64.max_eq] at h ⊢
  computeVault
#print axioms precedence
