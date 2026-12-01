import OMAStatements.S_arxiv_1909_00459
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1909_00459.main) := by
  intro h
  have H := h 10 (by norm_num) 2 2 (by norm_num) (by norm_num)
  unfold OMA.S_arxiv_1909_00459.f at H
  have hL2 : Real.posLog 2 = Real.log 2 := max_eq_right (Real.log_nonneg (by norm_num))
  have hL4 : Real.posLog (2 + 2) = 2 * Real.log 2 := by
    rw [show (2 : ℝ) + 2 = 2 ^ 2 by norm_num]
    have : Real.posLog (2 ^ 2) = Real.log (2 ^ 2) :=
      max_eq_right (Real.log_nonneg (by norm_num))
    rw [this, Real.log_pow]; push_cast; ring
  have hr : ∀ x : ℝ, x ^ (10 : ℝ) = x ^ (10 : ℕ) := fun x => by
    exact_mod_cast Real.rpow_natCast x 10
  rw [hL2, hL4] at H
  simp only [hr] at H
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  set L := Real.log 2
  have ht1 : (0.69 : ℝ) ^ 10 ≤ L ^ 10 := pow_le_pow_left₀ (by norm_num) (by linarith) 10
  have ht2 : L ^ 10 ≤ (0.7 : ℝ) ^ 10 := pow_le_pow_left₀ (by linarith) (by linarith) 10
  have e : (2 * L) ^ 10 = 1024 * L ^ 10 := by ring
  rw [e] at H
  set t := L ^ 10
  norm_num at ht1 ht2 H
  nlinarith
