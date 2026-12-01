import OMAStatements.S_mo_415792
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_415792.main := by
  have h1 := (Asymptotics.IsEquivalent.refl (u := fun n : ℕ => (n : ℝ) ^ (n - 2))
    (l := Filter.atTop)).div Stirling.factorial_isEquivalent_stirling
  refine h1.congr_right ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hpow : (n : ℝ) ^ n = (n : ℝ) ^ (n - 2) * (n : ℝ) ^ 2 := by
    rw [← pow_add]; congr 1; omega
  have hr : (n : ℝ) ^ (-(5 / 2 : ℝ)) = 1 / ((n : ℝ) ^ 2 * Real.sqrt n) := by
    rw [Real.rpow_neg hnpos.le, Real.sqrt_eq_rpow, show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num,
      Real.rpow_add hnpos, Real.rpow_two]
    exact (one_div _).symm
  have hs : Real.sqrt (2 * n * Real.pi) = Real.sqrt (2 * Real.pi) * Real.sqrt n := by
    rw [show 2 * (n : ℝ) * Real.pi = 2 * Real.pi * n by ring,
      Real.sqrt_mul (by positivity)]
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
  have hsp : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have he : Real.exp n = Real.exp 1 ^ n := (Real.exp_one_pow n).symm
  simp only [Pi.div_apply]
  rw [hr, hs, he, div_pow, hpow]
  have hp : (0 : ℝ) < (n : ℝ) ^ (n - 2) := by positivity
  have hE : (0 : ℝ) < Real.exp 1 ^ n := by positivity
  field_simp
