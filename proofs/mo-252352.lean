import OMAStatements.S_mo_252352
import Mathlib

open Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_252352.main) := by
  intro h
  have hne1 : (X - C (1 : ℝ)) ≠ 0 := X_sub_C_ne_zero 1
  have hne2 : (X - C (-1 : ℝ)) ≠ 0 := X_sub_C_ne_zero (-1)
  have hprod : (X - C (1 : ℝ)) * (X - C (-1 : ℝ)) ≠ 0 := mul_ne_zero hne1 hne2
  have hdeg : ((X - C (1 : ℝ)) * (X - C (-1 : ℝ))).natDegree = 2 * 1 := by
    rw [natDegree_mul hne1 hne2, natDegree_X_sub_C, natDegree_X_sub_C]
  have hcomp : ((X - C (1 : ℝ)) * (X - C (-1 : ℝ))).comp (-X) =
      (X - C (1 : ℝ)) * (X - C (-1 : ℝ)) := by
    simp only [mul_comp, sub_comp, X_comp, C_comp, neg_comp, map_neg]
    ring
  have hroots : ((X - C (1 : ℝ)) * (X - C (-1 : ℝ))).roots.card =
      ((X - C (1 : ℝ)) * (X - C (-1 : ℝ))).natDegree := by
    rw [roots_mul hprod, roots_X_sub_C, roots_X_sub_C, hdeg]
    simp
  obtain ⟨q, hq1, _, hq⟩ := h 1 _ one_pos hdeg hcomp hroots
  obtain ⟨a, b, rfl⟩ : ∃ a b : ℝ, q = C a * X + C b :=
    ⟨q.coeff 1, q.coeff 0, eq_X_add_C_of_natDegree_le_one (by omega)⟩
  have e1 : (X - C (1 : ℝ)) * (X - C (-1 : ℝ)) = X ^ 2 - C 1 := by
    simp only [map_neg, map_one]; ring
  have hq' : (X ^ 2 - C 1 : ℝ[X]) = C (-(a * a)) * X ^ 2 + C (b * b) := by
    rw [← e1, hq]
    simp only [add_comp, mul_comp, C_comp, X_comp, map_neg, map_mul]
    ring
  have h2 := congrArg (fun r => coeff r 2) hq'
  simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C] at h2
  norm_num at h2
  clear * - h2
  nlinarith [mul_self_nonneg a]
