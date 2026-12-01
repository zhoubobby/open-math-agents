import OMAStatements.S_mo_402560
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_402560.main := by
  refine ⟨Ideal.span {X - C 1}, ?_, ?_⟩
  · rw [Ne, Ideal.span_singleton_eq_top]
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [natDegree_X_sub_C] at this
    exact one_ne_zero this
  · intro f hf hper hJ
    have hmem : (X - C (1 : ℂ)) ∈ Ideal.span {X - C (1 : ℂ)} := Ideal.subset_span rfl
    have hode : ∀ t, deriv f t = f t := by
      intro t
      have h := hJ _ hmem t
      rw [natDegree_X_sub_C] at h
      simp [Finset.sum_range_succ, coeff_X, coeff_C, coeff_one, iteratedDeriv_one] at h
      linear_combination h
    have hd : Differentiable ℝ f := (hf 1).differentiable (by norm_num)
    let g : ℝ → ℂ := fun t => Real.exp (-t) • f t
    have hg : ∀ t, HasDerivAt g 0 t := by
      intro t
      have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-t) * -1) t :=
        (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      have h2 := h1.smul (hd t).hasDerivAt
      refine h2.congr_deriv ?_
      rw [hode t, mul_neg_one, neg_smul, add_neg_cancel]
    have hconst : ∀ t, g t = g 0 := by
      intro t
      exact is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt)
        (fun t => (hg t).deriv) t 0
    have h0 : f 0 = 0 := by
      have h := hconst 1
      have hp : f 1 = f 0 := by simpa using hper 0
      simp only [g, neg_zero, Real.exp_zero, one_smul, hp] at h
      have hne : Real.exp (-1) ≠ 1 := by
        intro h'; have := Real.exp_lt_one_iff.mpr (show (-1 : ℝ) < 0 by norm_num); linarith
      by_contra hf0
      apply hne
      have : ((Real.exp (-1) : ℝ) : ℂ) * f 0 = 1 * f 0 := by
        rw [one_mul, ← Complex.real_smul]; exact h
      exact_mod_cast mul_right_cancel₀ hf0 this
    funext t
    have h := hconst t
    simp only [g, neg_zero, Real.exp_zero, one_smul, h0] at h
    have hne : Real.exp (-t) ≠ 0 := (Real.exp_pos _).ne'
    simpa [hne] using h
