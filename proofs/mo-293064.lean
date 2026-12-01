import OMAStatements.S_mo_293064
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_293064.main := by
  intro k hk hev
  obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j + 2 := by
    obtain ⟨r, hr⟩ := hev; exact ⟨r - 1, by omega⟩
  simp only [show 2 * j + 2 - 1 = 2 * j + 1 by omega, show 2 * j + 2 - 2 = 2 * j by omega]
  push_cast
  have e3 : ((2 : ℤ) ^ (2 * j + 1) + 1) * ((2 * (j : ℤ) + 2) - 1) - 1 =
      2 * ((2 * j + 1) * 2 ^ (2 * j) + j) := by ring
  have e4 : (2 * (j : ℤ) + 2 - 2) = 2 * j := by ring
  have p3 : (((2 : ℤ) ^ (2 * j + 1) + 1) * ((2 * (j : ℤ) + 2) - 1) - 1) / 2 =
      ((2 * (j : ℤ) + 2) - 1) * 2 ^ (2 * j) + ((2 * (j : ℤ) + 2) - 2) / 2 := by
    rw [e3, e4, Int.mul_ediv_cancel_left _ two_ne_zero, Int.mul_ediv_cancel_left _ two_ne_zero]
    ring
  have p2 : ⌊((2 : ℝ) ^ (2 * j + 1) + 1) * ((2 * (j : ℝ) + 2) - 1) / 2⌋ =
      (((2 : ℤ) ^ (2 * j + 1) + 1) * ((2 * (j : ℤ) + 2) - 1) - 1) / 2 := by
    rw [e3, Int.mul_ediv_cancel_left _ two_ne_zero, Int.floor_eq_iff]
    push_cast
    constructor
    · ring_nf; nlinarith [pow_pos (two_pos : (0:ℝ) < 2) (2 * j)]
    · ring_nf; nlinarith [pow_pos (two_pos : (0:ℝ) < 2) (2 * j)]
  refine ⟨?_, p2, p3⟩
  apply Int.floor_mono
  have hM : (0 : ℝ) < (2 : ℝ) ^ (2 * j + 1) + 1 := by positivity
  have hlog : (2 * (j : ℝ) + 2) - 1 ≤ Real.logb 2 ((2 : ℝ) ^ (2 * j + 1) + 1) := by
    have h1 : Real.logb 2 ((2 : ℝ) ^ (2 * j + 1)) = 2 * (j : ℝ) + 1 := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; push_cast; ring
    have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity)
      (by linarith : (2 : ℝ) ^ (2 * j + 1) ≤ (2 : ℝ) ^ (2 * j + 1) + 1)
    linarith
  have := mul_le_mul_of_nonneg_left hlog hM.le
  linarith
