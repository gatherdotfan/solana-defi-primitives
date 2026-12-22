import Extracted

open Aeneas Aeneas.Std
namespace VaultRefinement

local macro "reduceVault" : tactic => `(tactic|
  simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, core.convert.FromSame.from, lift, core.option.Option.ok_or])

theorem balances_all (v r amount reserve : U64) :
    if amount.val = 0 then solo_vault.balances v r amount reserve = .ok (.Err .ZeroAmount)
    else if v.val < amount.val then solo_vault.balances v r amount reserve = .ok (.Err .InsufficientFunds)
    else if v.val - amount.val < reserve.val ∨ v.val - amount.val = 0 then
      solo_vault.balances v r amount reserve = .ok (.Err .Reserve)
    else if 18446744073709551615 < r.val + amount.val then
      solo_vault.balances v r amount reserve = .ok (.Err .Overflow)
    else ∃ debit credit : U64, solo_vault.balances v r amount reserve = .ok (.Ok (debit, credit)) ∧
      debit.val = v.val - amount.val ∧ credit.val = r.val + amount.val ∧
      0 < debit.val ∧ reserve.val ≤ debit.val ∧ debit.val + credit.val = v.val + r.val := by
  unfold solo_vault.balances
  by_cases hz : amount = 0#u64
  · subst amount
    rfl
  rw [ite_eq_right hz]
  have hn : amount.val ≠ 0 := by simpa using hz
  rw [ite_eq_right hn]
  have hs := U64.checked_sub_bv_spec v amount
  cases h : U64.checked_sub v amount <;> rw [h] at hs
  · change v.val < amount.val at hs
    rw [ite_eq_left hs]
    reduceVault
  · rename_i d
    have hl := hs.1
    have hd := hs.2.1
    rw [ite_eq_right (Nat.not_lt.mpr hl)]
    rw [← hd]
    split
    · rename_i guard
      reduceVault
      intros
      omega
    · rename_i guard
      have bound : ¬ d.val < reserve.val := by omega
      have pos : d.val ≠ 0 := by omega
      have ha := U64.checked_add_bv_spec r amount
      cases hc : U64.checked_add r amount <;> rw [hc] at ha
      · change U64.max < r.val + amount.val at ha
        rw [U64.max_eq] at ha
        rw [ite_eq_left ha]
        reduceVault
        simp [bound, pos]
      · rename_i c
        have hi := ha.1
        rw [U64.max_eq] at hi
        rw [ite_eq_right (Nat.not_lt.mpr hi)]
        have he := ha.2.1
        refine ⟨d, c, ?_, rfl, he, by omega, by omega, by omega⟩
        reduceVault
        simp [bound, pos]

theorem balances_total (v r amount reserve : U64) :
    ∃ outcome, solo_vault.balances v r amount reserve = .ok outcome := by
  have h := balances_all v r amount reserve
  repeat' first | split at h | exact ⟨_, h⟩
  obtain ⟨_, _, he, _⟩ := h
  exact ⟨_, he⟩

end VaultRefinement
#print axioms solo_vault.Error
#print axioms solo_vault.balances
#print axioms Aeneas.Std.U64.checked_sub_bv_spec
#print axioms Aeneas.Std.U64.checked_add_bv_spec
#print axioms VaultRefinement.balances_all
#print axioms VaultRefinement.balances_total
set_option pp.coercions true
set_option pp.fullNames true
#check @VaultRefinement.balances_all
#check @VaultRefinement.balances_total
