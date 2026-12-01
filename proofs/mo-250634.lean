import OMAStatements.S_mo_250634
import Mathlib

open MeasureTheory Set Filter OMA.S_mo_250634 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_250634.main) := by
  intro h
  let f : ℝ → ℝ := fun t => Real.cos (2 * Real.pi * t)
  have hfc : Continuous f := by fun_prop
  have hfp : Function.Periodic f 1 := by
    intro t
    simp only [f]
    rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring, Real.cos_add_two_pi]
  obtain ⟨b, hb, hbound⟩ := h f hfc hfp 0
  have hint : ∫ t in (0 : ℝ)..1, f t = 0 := by
    simp only [f]
    rw [intervalIntegral.integral_comp_mul_left (fun t => Real.cos t)
      (by positivity : (2 * Real.pi) ≠ 0), integral_cos]
    simp
  obtain ⟨N, hN1, hNb⟩ : ∃ N : ℕ, 0 < N ∧ b N < 1 / 2 := by
    have h1 : ∀ᶠ N in atTop, b N < 1 / 2 := hb.eventually (gt_mem_nhds (by norm_num))
    have h2 : ∀ᶠ N : ℕ in atTop, 0 < N := eventually_gt_atTop 0
    obtain ⟨N, hN⟩ := (h1.and h2).exists
    exact ⟨N, hN.2, hN.1⟩
  have hae := hbound N hN1
  rw [ae_restrict_iff' measurableSet_Icc, Filter.Eventually, mem_ae_iff] at hae
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hsub : Ioo (0 : ℝ) (1 / (10 * N)) ⊆
      {θ | θ ∈ Icc (0 : ℝ) 1 → |rotationAverage f N θ 0 - ∫ t in (0 : ℝ)..1, f t| ≤ b N}ᶜ := by
    intro θ hθ hP
    have hθ1 : θ ≤ 1 := by
      have : 1 / (10 * (N : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
        linarith
      linarith [hθ.2]
    have hP' := hP ⟨hθ.1.le, hθ1⟩
    rw [hint, sub_zero] at hP'
    have hterm : ∀ j ∈ Finset.range N, (4 / 5 : ℝ) ≤ f (0 + j * θ) := by
      intro j hj
      have hj' : (j : ℝ) < N := by exact_mod_cast Finset.mem_range.mp hj
      have hjθ : (j : ℝ) * θ ≤ 1 / 10 := by
        have h1 : (j : ℝ) * θ ≤ N * θ := by
          exact mul_le_mul_of_nonneg_right hj'.le hθ.1.le
        have h2 : (N : ℝ) * θ < 1 / 10 := by
          have := hθ.2
          rw [lt_div_iff₀ (by positivity)] at this
          linarith
        linarith
      have hj0 : 0 ≤ (j : ℝ) * θ := mul_nonneg (Nat.cast_nonneg j) hθ.1.le
      simp only [f, zero_add]
      have hc := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * (j * θ))
      have hpi := Real.pi_lt_d2
      have hy : 2 * Real.pi * (j * θ) ≤ 2 * 3.15 * (1 / 10) := by
        have := Real.pi_pos
        nlinarith
      have hy0 : 0 ≤ 2 * Real.pi * (j * θ) := mul_nonneg (by positivity) hj0
      rw [show 2 * Real.pi * ((j : ℝ) * θ) = 2 * Real.pi * (j * θ) by ring]
      nlinarith
    have havg : (4 / 5 : ℝ) ≤ rotationAverage f N θ 0 := by
      unfold rotationAverage
      rw [le_div_iff₀ hNpos]
      have := Finset.sum_le_sum hterm
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
      linarith
    have := le_abs_self (rotationAverage f N θ 0)
    linarith
  have hnull := measure_mono_null hsub hae
  rw [Real.volume_Ioo] at hnull
  have : (0 : ℝ) < 1 / (10 * N) - 0 := by rw [sub_zero]; positivity
  rw [ENNReal.ofReal_eq_zero] at hnull
  linarith
