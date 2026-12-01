import OMAStatements.S_mo_319399
import Mathlib

open Set MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_319399.main := by
  constructor
  · intro K f lam hint
    have hsplit : ∀ x ∈ Ioo (0 : ℝ) 1, (∫ s in (0 : ℝ)..4, K s x * f s) =
        (∫ s in (0 : ℝ)..1, K s x * f s) + (∫ s in (1 : ℝ)..4, K s x * f s) := by
      intro x hx
      have h04 := hint x hx
      have s1 : uIcc (0 : ℝ) 1 ⊆ uIcc 0 4 := by
        rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
        exact Icc_subset_Icc le_rfl (by norm_num)
      have s2 : uIcc (1 : ℝ) 4 ⊆ uIcc 0 4 := by
        rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
        exact Icc_subset_Icc (by norm_num) le_rfl
      rw [intervalIntegral.integral_add_adjacent_intervals (h04.mono_set s1) (h04.mono_set s2)]
    constructor
    · intro h x hx
      have := h x hx
      rw [hsplit x hx] at this
      linarith
    · intro h x hx
      have := h x hx
      rw [hsplit x hx]
      linarith
  · let f : ℝ → ℝ := fun s => max (s - 1) 0 * (s - 3)
    have hfc : Continuous f := by fun_prop
    refine ⟨f, hfc, by norm_num [f], fun lam x hx => ?_⟩
    have hx0 : f x = 0 := by
      simp only [f]
      rw [max_eq_right (by linarith [hx.2])]; ring
    have hI : (∫ s in (0 : ℝ)..4, (1 : ℝ) * f s) = 0 := by
      simp only [one_mul]
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1)
        (hfc.intervalIntegrable _ _) (hfc.intervalIntegrable _ _)]
      have h01 : (∫ s in (0 : ℝ)..1, f s) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
        · simp
        · intro s hs
          rw [uIcc_of_le (by norm_num)] at hs
          simp only [f]
          rw [max_eq_right (by linarith [hs.2])]; ring
      have h14 : (∫ s in (1 : ℝ)..4, f s) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun s => s ^ 2 - 4 * s + 3)]
        · rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _),
            intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _)]
          have h4 : (∫ x in (1 : ℝ)..4, (4 : ℝ) * x) = 30 := by
            rw [intervalIntegral.integral_const_mul, integral_id]; norm_num
          simp only [integral_pow, intervalIntegral.integral_const_mul, h4]
          norm_num
        · intro s hs
          rw [uIcc_of_le (by norm_num)] at hs
          simp only [f]
          rw [max_eq_left (by linarith [hs.1])]; ring
      rw [h01, h14, add_zero]
    rw [hx0, hI]; ring
