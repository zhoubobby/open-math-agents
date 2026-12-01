import OMAStatements.S_mo_496984
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_496984.main := by
  rintro ⟨F, g, hg, hsq⟩
  set R : ℝ := 1 + ∑ f ∈ F, ‖f‖ with hR
  have hRpos : 0 < R := by
    have : 0 ≤ ∑ f ∈ F, ‖f‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    linarith
  let c : ℝ → ℂ := fun θ => (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hcnorm : ∀ θ : ℝ, ‖c θ‖ = R := by
    intro θ
    simp only [c, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hRpos]
  have hcF : ∀ θ, c θ ∉ F := by
    intro θ hθ
    have h1 : ‖c θ‖ ≤ ∑ f ∈ F, ‖f‖ := Finset.single_le_sum (f := fun f => ‖f‖)
      (fun _ _ => norm_nonneg _) hθ
    rw [hcnorm] at h1
    linarith
  have hccont : Continuous c := by
    apply Continuous.mul continuous_const
    exact Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  have hgc : Continuous (fun θ => g (c θ)) :=
    hg.continuousOn.comp_continuous hccont (fun θ => hcF θ)
  let s : ℝ → ℂ := fun θ => (Real.sqrt R : ℂ) * Complex.exp ((θ / 2 : ℂ) * Complex.I)
  have hs0 : ∀ θ, s θ ≠ 0 := by
    intro θ
    apply mul_ne_zero
    · exact_mod_cast (Real.sqrt_pos.mpr hRpos).ne'
    · exact Complex.exp_ne_zero _
  have hscont : Continuous s := by
    apply Continuous.mul continuous_const
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.div_const 2).mul continuous_const)
  let h : ℝ → ℂ := fun θ => g (c θ) * (s θ)⁻¹
  have hcont : Continuous h := hgc.mul (hscont.inv₀ hs0)
  have hsq_s : ∀ θ, s θ ^ 2 = c θ := by
    intro θ
    simp only [s, c, mul_pow]
    rw [← Complex.exp_nat_mul]
    have : ((Real.sqrt R : ℝ) : ℂ) ^ 2 = (R : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hRpos.le]
    rw [this]
    congr 2
    push_cast; ring
  have hpm : ∀ θ, h θ = 1 ∨ h θ = -1 := by
    intro θ
    have : h θ ^ 2 = 1 := by
      simp only [h, mul_pow, inv_pow, hsq (c θ) (hcF θ), hsq_s θ]
      rw [mul_inv_cancel₀]
      simp only [c]
      apply mul_ne_zero
      · exact_mod_cast hRpos.ne'
      · exact Complex.exp_ne_zero _
    have h2 : (h θ - 1) * (h θ + 1) = 0 := by linear_combination this
    rcases mul_eq_zero.mp h2 with h3 | h3
    · left; linear_combination h3
    · right; linear_combination h3
  have hc2 : c (2 * Real.pi) = c 0 := by
    simp only [c]
    push_cast
    rw [Complex.exp_two_pi_mul_I]
    simp
  have hs2 : s (2 * Real.pi) = - s 0 := by
    simp only [s]
    push_cast
    have : (2 * (Real.pi : ℂ) / 2) * Complex.I = Real.pi * Complex.I := by ring
    rw [this, Complex.exp_pi_mul_I]
    simp
  have hh2 : h (2 * Real.pi) = - h 0 := by
    simp only [h]
    rw [hc2, hs2, inv_neg]
    ring
  have hre : Continuous (fun θ => (h θ).re) := Complex.continuous_re.comp hcont
  have hpos : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hnz : ∀ θ, (h θ).re ≠ 0 := by
    intro θ
    rcases hpm θ with e | e <;> rw [e] <;> norm_num
  rcases hpm 0 with e0 | e0
  · have he2 : h (2 * Real.pi) = -1 := by rw [hh2, e0]
    obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc' hpos hre.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (h (2 * Real.pi)).re (h 0).re by rw [he2, e0]; norm_num)
    exact hnz θ hθ
  · have he2 : h (2 * Real.pi) = 1 := by rw [hh2, e0]; norm_num
    obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc hpos hre.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (h 0).re (h (2 * Real.pi)).re by rw [he2, e0]; norm_num)
    exact hnz θ hθ
