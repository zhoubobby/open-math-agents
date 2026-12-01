import OMAStatements.S_mo_444183
import Mathlib

open MeasureTheory Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_444183.main) := by
  intro h
  let ψ : ℝ → ℂ := fun x => ((Real.exp x : ℝ) : ℂ)
  have hd : ∀ x, HasDerivAt ψ (ψ x) x := fun x => (Real.hasDerivAt_exp x).ofReal_comp
  have hd1 : deriv ψ = ψ := funext fun x => (hd x).deriv
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := Complex.ofRealCLM.contDiff.comp Real.contDiff_exp
  have hne : ψ ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp [ψ] at this
  have hint := h (fun _ => 0) ψ (-1) contDiff_const hψ tendsto_const_nhds tendsto_const_nhds hne
    (by intro x; rw [hd1, hd1]; push_cast; ring) (by norm_num)
  have hI : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioi 0) := by
    refine (hint.integrableOn (s := Ioi 0)).mono' aestronglyMeasurable_const ?_
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine Filter.Eventually.of_forall fun x hx => ?_
      simp only [ψ, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos x), norm_one]
      have : 1 ≤ Real.exp x := Real.one_le_exp (le_of_lt hx)
      nlinarith
  rw [IntegrableOn, integrable_const_iff] at hI
  rcases hI with h1 | h1
  · norm_num at h1
  · have := h1.measure_univ_lt_top
    rw [Measure.restrict_apply_univ, Real.volume_Ioi] at this
    exact lt_irrefl _ this
