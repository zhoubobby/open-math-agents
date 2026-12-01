import OMAStatements.S_mo_435891
import Mathlib

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_mo_435891.main := by
  refine ⟨?_, ?_⟩
  · ext n
    rcases n with _ | n
    · simp
    · rw [coeff_succ_X_mul, coeff_derivative, coeff_succ_X_mul]
      simp [Nat.factorial_succ]
      ring
  · ext n
    rcases n with _ | n
    · simp [mul_assoc]
    · rw [mul_assoc, show (2 : PowerSeries ℚ) = C (2 : ℚ) from rfl, coeff_C_mul,
        coeff_succ_X_mul, coeff_rescale]
      rw [map_sub, coeff_mk, coeff_mk, coeff_one, if_neg (Nat.succ_ne_zero n), sub_zero]
      rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_succ']
      congr 1
      ring
