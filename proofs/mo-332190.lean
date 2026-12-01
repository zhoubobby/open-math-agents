import OMAStatements.S_mo_332190
import Mathlib

open Real in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_332190.main) := by
  rintro ⟨C, hCpos, h⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / C 5)
  set n : ℕ := N + 1 with hn
  have hn1 : (1 : ℝ) ≤ n := by rw [hn]; push_cast; linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
  have hnN : 1 / C 5 < n := by rw [hn]; push_cast; linarith
  have hφ := Real.goldenRatio_pos
  have hφ2 := Real.goldenRatio_sq
  set β : ℝ := n + Real.goldenRatio with hβ
  have hβpos : 0 < β := by linarith
  set α : ℝ := 1 / β with hα
  have hirr : Irrational α := by
    rw [hα, one_div]
    exact (Real.goldenRatio_irrational.natCast_add n).inv
  have heq : ((((n : ℤ) ^ 2 + n - 1 : ℤ)) : ℝ) * α ^ 2 + (((-(2 * (n : ℤ) + 1)) : ℤ) : ℝ) * α +
      ((1 : ℤ) : ℝ) = 0 := by
    rw [hα]
    push_cast
    field_simp
    rw [hβ]
    first
      | linear_combination hφ2
      | linear_combination (-1 : ℝ) * hφ2
  have ha : ((n : ℤ) ^ 2 + n - 1 : ℤ) ≠ 0 := by
    have : (1 : ℤ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith
  have key := h α ((n : ℤ) ^ 2 + n - 1) (-(2 * (n : ℤ) + 1)) 1 ha (by simp) hirr heq 0 1
    (by norm_num) (by norm_num)
  have hD : (-(2 * (n : ℤ) + 1)) ^ 2 - 4 * ((n : ℤ) ^ 2 + n - 1) * 1 = 5 := by ring
  rw [hD] at key
  simp only [Int.cast_zero, Int.cast_one, zero_div, sub_zero, one_pow, div_one] at key
  rw [abs_of_pos (by rw [hα]; positivity)] at key
  have hαlt : α < C 5 := by
    have h1 : α ≤ 1 / (n : ℝ) := by
      rw [hα]; exact one_div_le_one_div_of_le (by linarith) (by linarith)
    have h2 : 1 / (n : ℝ) < C 5 := by
      rw [div_lt_iff₀ (by linarith)]
      rw [div_lt_iff₀ (hCpos 5)] at hnN
      linarith
    linarith
  linarith
