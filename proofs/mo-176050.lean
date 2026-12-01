import OMAStatements.S_mo_176050
import Mathlib

open Real OMA.S_mo_176050 in
theorem OMA.solution : type_of% @OMA.S_mo_176050.main := by
  have hlin : ∀ x : ℝ, HasDerivAt (fun x : ℝ => π * x) π x := fun x => by
    simpa using (hasDerivAt_id x).const_mul π
  let u : ℝ → ℝ := fun x => Real.sin (π * x)
  have hu1 : ∀ x, HasDerivAt u (Real.cos (π * x) * π) x := fun x => (hlin x).sin
  have hdu : deriv u = fun x => Real.cos (π * x) * π := funext fun x => (hu1 x).deriv
  have hu2 : ∀ x, HasDerivAt (fun x => Real.cos (π * x) * π) (-Real.sin (π * x) * π * π) x :=
    fun x => ((hlin x).cos).mul_const π
  have hcd : ContDiff ℝ 2 u := Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hEu : IsDirichletEigenfunction u := by
    refine ⟨hcd, by simp [u], by simp [u], ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩,
      ⟨-(π ^ 2), fun x _ => ?_⟩⟩
    · show Real.sin (π * (1 / 2)) ≠ 0
      rw [mul_one_div, Real.sin_pi_div_two]; norm_num
    · rw [hdu, (hu2 x).deriv]
      show -Real.sin (π * x) * π * π = -(π ^ 2) * Real.sin (π * x)
      ring
  refine ⟨u, u, hEu, hEu, ?_⟩
  rintro ⟨_, _, _, _, μ, hμ⟩
  let g : ℝ → ℝ := fun y => 2 * π * Real.sin (π * y) * Real.cos (π * y)
  have hw1 : ∀ x, HasDerivAt (fun x => u x * u x) (g x) x := by
    intro x
    refine ((hu1 x).mul (hu1 x)).congr_deriv ?_
    show Real.cos (π * x) * π * Real.sin (π * x) + Real.sin (π * x) * (Real.cos (π * x) * π) =
      2 * π * Real.sin (π * x) * Real.cos (π * x)
    ring
  have hdw : deriv (fun x => u x * u x) = g := funext fun x => (hw1 x).deriv
  have hw2 : ∀ x, HasDerivAt g
      (2 * π * (Real.cos (π * x) * π) * Real.cos (π * x) +
        2 * π * Real.sin (π * x) * (-Real.sin (π * x) * π)) x := by
    intro x
    exact (((hlin x).sin).const_mul (2 * π)).mul ((hlin x).cos)
  have key : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      2 * π * (Real.cos (π * x) * π) * Real.cos (π * x) +
        2 * π * Real.sin (π * x) * (-Real.sin (π * x) * π) =
      μ * (Real.sin (π * x) * Real.sin (π * x)) := by
    intro x hx
    have := hμ x hx
    rw [hdw, (hw2 x).deriv] at this
    exact this
  have k1 := key (1 / 2) ⟨by norm_num, by norm_num⟩
  have k2 := key (1 / 4) ⟨by norm_num, by norm_num⟩
  rw [mul_one_div, Real.cos_pi_div_two, Real.sin_pi_div_two] at k1
  rw [mul_one_div, Real.cos_pi_div_four, Real.sin_pi_div_four] at k2
  have hs2 : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by
    rw [← sq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hμ0 : μ = 0 := by
    have e : 2 * π * (Real.sqrt 2 / 2 * π) * (Real.sqrt 2 / 2) +
        2 * π * (Real.sqrt 2 / 2) * (-(Real.sqrt 2 / 2) * π) = 0 := by ring
    rw [e, hs2] at k2
    linarith
  rw [hμ0] at k1
  have : 0 < π ^ 2 := by positivity
  nlinarith
