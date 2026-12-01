import OMAStatements.S_mo_445428
import Mathlib

open OMA.S_mo_445428 in
theorem OMA.solution : type_of% @OMA.S_mo_445428.main := by
  have L : ∀ s : ℂ, s ≠ 0 → s ≠ 1 → V s * Bplus s =
      -2 * (Real.pi : ℂ) ^ (1 / 2 : ℂ) * completedRiemannZeta (1 - s) /
        (Complex.Gamma (s / 2) * Complex.Gamma ((1 - s) / 2)) := by
    intro s h0 h1
    have h1' : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    have hs2 : s / 2 ≠ 0 := div_ne_zero h0 two_ne_zero
    simp only [V, Bplus]
    rw [riemannZeta_def_of_ne_zero h1', Complex.Gammaℝ_def, Complex.Gamma_add_one _ hs2,
      neg_div, Complex.cpow_neg]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hab : (Real.pi : ℂ) ^ (s / 2) * (Real.pi : ℂ) ^ ((1 - s) / 2) =
        (Real.pi : ℂ) ^ (1 / 2 : ℂ) := by
      rw [← Complex.cpow_add _ _ hpi]
      ring_nf
    have hb : (Real.pi : ℂ) ^ ((1 - s) / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hpi)
    rw [← hab]
    generalize (Real.pi : ℂ) ^ (s / 2) = a at *
    generalize (Real.pi : ℂ) ^ ((1 - s) / 2) = b at *
    generalize Complex.Gamma (s / 2) = g1
    generalize Complex.Gamma ((1 - s) / 2) = g2
    by_cases hg1 : g1 = 0
    · simp [hg1]
    by_cases hg2 : g2 = 0
    · simp [hg2]
    field_simp
  intro s h0 h1
  have h0' : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have h1' : 1 - s ≠ 1 := by
    intro h
    apply h0
    linear_combination -h
  rw [L s h0 h1, L (1 - s) h0' h1', sub_sub_cancel, completedRiemannZeta_one_sub, mul_comm (Complex.Gamma (s / 2))]
