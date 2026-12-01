import OMAStatements.S_mo_153004
import Mathlib

open MeasureTheory Set
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_153004.main := by
  constructor
  · intro x y hy
    have hA : HasDerivAt (fun t : ℝ => x ^ 2 + (y + t) ^ 2) (2 * y) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).const_add y).pow 2).const_add (x ^ 2)
      simpa using this
    have hB : HasDerivAt (fun t : ℝ => x ^ 2 + (y - t) ^ 2) (-(2 * y)) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).const_sub y).pow 2).const_add (x ^ 2)
      simpa using this
    have hpos : (0 : ℝ) < x ^ 2 + y ^ 2 := by positivity
    have hA0 : x ^ 2 + (y + 0) ^ 2 ≠ 0 := by simpa using hpos.ne'
    have hB0 : x ^ 2 + (y - 0) ^ 2 ≠ 0 := by simpa using hpos.ne'
    have h1 := (hA.log hA0).sub (hB.log hB0)
    have h2 := h1.div_const (4 * Real.pi)
    unfold OMA.S_mo_153004.green
    have hp : Real.pi ≠ 0 := Real.pi_ne_zero
    have hv : (2 * y / (x ^ 2 + (y + 0) ^ 2) - (-(2 * y)) / (x ^ 2 + (y - 0) ^ 2)) / (4 * Real.pi)
        = y / (Real.pi * (x ^ 2 + y ^ 2)) := by
      simp only [add_zero, sub_zero]
      field_simp
      ring
    rw [← hv]
    exact h2
  · have hmeas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (p.1 / (Real.pi * (p.2 ^ 2 + p.1 ^ 2)))) := by
      apply Measurable.ennreal_ofReal
      fun_prop
    have hmu : (volume : Measure (ℝ × ℝ)).restrict (Ioi 0 ×ˢ (univ : Set ℝ)) =
        (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (univ : Set ℝ)) := by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    rw [hmu, lintegral_prod _ hmeas.aemeasurable]
    have hin : ∀ h ∈ Ioi (0 : ℝ),
        ∫⁻ y, ENNReal.ofReal (h / (Real.pi * (y ^ 2 + h ^ 2))) ∂(volume.restrict (univ : Set ℝ)) = 1 := by
      intro h hh
      have hh' : (0 : ℝ) < h := hh
      rw [Measure.restrict_univ]
      have hne : h.toNNReal ≠ 0 := by
        intro h0
        have := Real.toNNReal_eq_zero.1 h0
        linarith
      have := ProbabilityTheory.lintegral_cauchyPDF_eq_one 0 hne
      rw [← this]
      apply lintegral_congr
      intro y
      unfold ProbabilityTheory.cauchyPDF ProbabilityTheory.cauchyPDFReal
      rw [Real.coe_toNNReal h hh'.le]
      congr 1
      have hp : Real.pi ≠ 0 := Real.pi_ne_zero
      have : y ^ 2 + h ^ 2 ≠ 0 := by positivity
      simp only [sub_zero]
      field_simp
    rw [setLIntegral_congr_fun measurableSet_Ioi hin]
    simp
