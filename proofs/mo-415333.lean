import OMAStatements.S_mo_415333
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_415333.main := by
  intro n
  have e1 : (2 : ℝ) ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
  have e2 : (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := by ring
  have hc : Real.cos ((2 : ℝ) ^ (n + 1)) = 1 - 2 * Real.sin ((2 : ℝ) ^ n) ^ 2 := by
    rw [e2, Real.cos_two_mul, Real.cos_sq']
    ring
  rw [e1, Real.sin_two_mul, hc]
