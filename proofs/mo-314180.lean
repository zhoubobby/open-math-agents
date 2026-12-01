import OMAStatements.S_mo_314180
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_314180.main := by
  rintro ⟨f, hf, hval⟩
  have h0 : f 0 = 1 := by
    have := hval 1 0 one_ne_zero isCoprime_one_left
    simpa using this
  obtain ⟨δ, hδ, H⟩ := Metric.continuous_iff.mp hf 0 1 one_pos
  obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / δ) 2)
  have hn2 : (2 : ℝ) < n := lt_of_le_of_lt (le_max_right _ _) hn
  have hnδ : 1 / δ < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hnz : (n : ℤ) ≠ 0 := by exact_mod_cast hnpos.ne'
  have hv := hval n 1 hnz isCoprime_one_right
  push_cast at hv
  rw [one_pow] at hv
  have hd : dist (1 / (n : ℝ)) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    rw [div_lt_iff₀ hnpos]
    rw [div_lt_iff₀ hδ] at hnδ
    linarith
  have := H _ hd
  rw [hv, h0, Real.dist_eq] at this
  have hs : (n : ℝ) ≤ Real.sqrt ((n : ℝ) ^ 2 + 1) := by
    apply Real.le_sqrt_of_sq_le
    linarith
  rw [abs_lt] at this
  linarith
