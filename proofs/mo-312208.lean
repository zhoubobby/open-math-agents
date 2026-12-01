import OMAStatements.S_mo_312208
import Mathlib

open OMA.S_mo_312208 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_312208.main := by
  intro a r₁ r₂ r₃ r₄
  set b := -a * (r₁ + r₂ + r₃ + r₄)
  set c := a * (r₁ * r₂ + r₁ * r₃ + r₁ * r₄ + r₂ * r₃ + r₂ * r₄ + r₃ * r₄)
  set d := -a * (r₁ * r₂ * r₃ + r₁ * r₂ * r₄ + r₁ * r₃ * r₄ + r₂ * r₃ * r₄)
  set e := a * (r₁ * r₂ * r₃ * r₄)
  have hdeg : (res a b c d e).degree = 3 := by
    unfold res; compute_degree!
  rw [discr_of_degree_eq_three hdeg]
  simp only [res, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num
  simp only [b, c, d, e]
  ring
