import OMAStatements.S_arxiv_2509_06152
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_06152.main := by
  refine ⟨?_, ?_⟩
  · intro s
    have hd := Complex.Gamma_mul_Gamma_add_half (s / 2)
    rw [show s / 2 + 1 / 2 = (s + 1) / 2 by ring, show 2 * (s / 2) = s by ring] at hd
    have h2pi : ((2 * Real.pi : ℝ) : ℂ) ^ (-s) = (2 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-s) := by
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by norm_num) Real.pi_pos.le]
      norm_num
    have h21 : (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num), Complex.cpow_one]
    push_cast at h2pi
    rw [mul_assoc, hd, h2pi, h21]
    ring
  · have := Real.Gamma_mul_Gamma_one_sub (1 / 3)
    rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, show Real.pi * (1 / 3) = Real.pi / 3 by ring,
      Real.sin_pi_div_three] at this
    rw [mul_comm, this]
    have hs : Real.sqrt 3 ≠ 0 := by positivity
    field_simp
