import OMAStatements.S_mo_345726
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_345726.main := by
  set s := Real.sqrt 5 with hs
  have hs2 : s ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_gt : 2 < s := by
    rw [hs, show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs_lt : s < 3 := by nlinarith
  refine ⟨1 / 2 + 1 / 2 * s, ⟨1 / 2, 1 / 2, by push_cast; ring⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨X ^ 2 - X - 1, ?_, ?_⟩
    · exact Polynomial.Monic.def.mpr (by
        rw [show (X ^ 2 - X - 1 : ℤ[X]) = X ^ 2 - (X + 1) by ring]
        exact (monic_X_pow 2).sub_of_left (by
          rw [degree_X_pow]; compute_degree!) |>.leadingCoeff)
    · simp only [eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_one]
      nlinarith
  · have hinv : (1 / 2 + 1 / 2 * s)⁻¹ = -1 / 2 + 1 / 2 * s := by
      apply inv_eq_of_mul_eq_one_right
      nlinarith
    rw [hinv]
    refine ⟨X ^ 2 + X - 1, ?_, ?_⟩
    · exact Polynomial.Monic.def.mpr (by
        rw [show (X ^ 2 + X - 1 : ℤ[X]) = X ^ 2 + (X - 1) by ring]
        exact (monic_X_pow 2).add_of_left (by
          rw [degree_X_pow]; compute_degree!) |>.leadingCoeff)
    · simp only [eval₂_sub, eval₂_add, eval₂_X_pow, eval₂_X, eval₂_one]
      nlinarith
  · linarith
  · linarith
