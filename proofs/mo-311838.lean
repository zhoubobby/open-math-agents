import OMAStatements.S_mo_311838
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_311838.main := by
  intro k _
  have hcp : ∀ a b : k, (Matrix.charpoly !![0, a; b, 0]) = X ^ 2 - C (a * b) := by
    intro a b
    rw [Matrix.charpoly_fin_two]
    simp [Matrix.trace_fin_two, Matrix.det_fin_two]
    ring
  constructor
  · rintro ⟨a, b, _, _, hsep⟩
    intro h2
    rw [hcp] at hsep
    have hd : derivative (X ^ 2 - C (a * b) : k[X]) = 0 := by
      rw [derivative_sub, derivative_C, sub_zero, derivative_X_pow]
      simp [h2]
    rw [Polynomial.Separable, hd, isCoprime_zero_right] at hsep
    have := Polynomial.natDegree_eq_zero_of_isUnit hsep
    rw [natDegree_sub_C, natDegree_X_pow] at this
    exact absurd this (by norm_num)
  · intro h2
    refine ⟨1, 1, one_ne_zero, one_ne_zero, ?_⟩
    rw [hcp, mul_one, map_one]
    refine ⟨-1, C (2⁻¹) * X, ?_⟩
    rw [derivative_sub, derivative_one, sub_zero, derivative_X_pow]
    have h3 : C (2⁻¹ : k) * C ((2 : ℕ) : k) = 1 := by
      rw [← C_mul, Nat.cast_ofNat, inv_mul_cancel₀ h2, C_1]
    linear_combination (X ^ 2 : k[X]) * h3
