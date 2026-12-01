import OMAStatements.S_mo_481875
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_481875.main := by
  set t : ℝ := (5 + Real.sqrt 29) / 2 with htdef
  have h29 : Real.sqrt 29 ^ 2 = 29 := Real.sq_sqrt (by norm_num)
  have htpos : 0 < t := by positivity
  have ht : t ^ 2 = 5 * t + 1 := by rw [htdef]; nlinarith
  have hg2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt htpos.le
  have h12 : Real.sqrt t ^ (12 : ℤ) = t ^ 6 := by
    rw [show (12 : ℤ) = ((12 : ℕ) : ℤ) by norm_num, zpow_natCast,
      show (12 : ℕ) = 2 * 6 by norm_num, pow_mul, hg2]
  have hm12 : Real.sqrt t ^ (-12 : ℤ) = (t - 5) ^ 6 := by
    rw [zpow_neg, h12, ← inv_pow]
    congr 1
    field_simp
    nlinarith [ht]
  rw [h12, hm12]
  have h6 : t ^ 6 + (t - 5) ^ 6 = 19602 := by
    linear_combination (2 * t ^ 4 - 20 * t ^ 3 + 277 * t ^ 2 - 1135 * t + 3977) * ht
  rw [h6]
  norm_num
