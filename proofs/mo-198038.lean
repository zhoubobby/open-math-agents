import OMAStatements.S_mo_198038
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_198038.main := by
  classical
  intro Ω _ μ _ A hA c d U V hU hV hV0
  have hcU : Integrable (fun x => c * U x) μ := hU.const_mul c
  have hdV : Integrable (fun x => d * V x) μ := hV.const_mul d
  have h1 : OMA.S_mo_198038.payoff μ A c d U V = ∫ ω in A, c * U ω - d * V ω ∂μ := by
    unfold OMA.S_mo_198038.payoff
    rw [integral_piecewise hA hcU.integrableOn hdV.integrableOn, setIntegral_compl hA hdV,
      integral_sub hcU.integrableOn hdV.integrableOn]
    simp only [integral_const_mul, hV0]
    ring
  refine ⟨h1, ?_, ?_⟩
  · intro hUV
    rw [h1, integral_sub hcU.integrableOn hdV.integrableOn]
    simp only [integral_const_mul]
    rw [hUV]
    ring
  · intro Z z hZm hZ hmeas
    have hB : MeasurableSet {ω | z ≤ Z ω} := measurableSet_le measurable_const hZm
    have hg : Integrable (fun ω => Z ω - z) μ := hZ.sub (integrable_const z)
    have hle : ∫ ω, A.indicator (fun ω => Z ω - z) ω ∂μ ≤
        ∫ ω, {ω | z ≤ Z ω}.indicator (fun ω => Z ω - z) ω ∂μ := by
      apply integral_mono (hg.indicator hA) (hg.indicator hB)
      intro x
      by_cases hx : z ≤ Z x
      · have hxB : x ∈ {ω | z ≤ Z ω} := hx
        rw [Set.indicator_of_mem hxB]
        by_cases hxA : x ∈ A
        · rw [Set.indicator_of_mem hxA]
        · rw [Set.indicator_of_notMem hxA]; linarith
      · have hxB : x ∉ {ω | z ≤ Z ω} := hx
        rw [Set.indicator_of_notMem hxB]
        by_cases hxA : x ∈ A
        · rw [Set.indicator_of_mem hxA]; push Not at hx; linarith
        · rw [Set.indicator_of_notMem hxA]
    rw [integral_indicator hA, integral_indicator hB,
      integral_sub hZ.integrableOn (integrable_const z).integrableOn,
      integral_sub hZ.integrableOn (integrable_const z).integrableOn,
      setIntegral_const, setIntegral_const, hmeas] at hle
    linarith
