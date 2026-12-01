import OMAStatements.S_mo_379712
import Mathlib

open OMA.S_mo_379712 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_379712.main := by
  intro b c k α z hα
  have hf : f b c k α z = C (α - 3) * X ^ 3 + C (α * b + 3 * z - 2 * b) * X ^ 2 +
      C (α * c + 2 * b * z - c) * X + C (α * k + c * z) := by
    simp only [f, P, derivative_add, derivative_X_pow, derivative_mul, derivative_C,
      derivative_X, zero_mul, zero_add, mul_one, map_add, map_sub, map_mul, map_ofNat]
    push_cast
    simp only [show (C (2:ℂ)) = (2 : ℂ[X]) from map_ofNat C 2,
      show (C (3:ℂ)) = (3 : ℂ[X]) from map_ofNat C 3]
    ring
  have hα' : α - 3 ≠ 0 := sub_ne_zero.mpr hα
  have hdeg : (f b c k α z).degree = 3 := by
    rw [hf]; compute_degree!
  rw [discr_of_degree_eq_three hdeg, hf]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num
  simp only [R]
  ring
