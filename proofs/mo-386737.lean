import OMAStatements.S_mo_386737
import Mathlib

open MeasureTheory Set Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_386737.main := by
  intro ν k α p hα hint
  let h : ℝ → ℝ := fun v => (v + 1) ^ ν * (2 * v + 1) ^ k * Real.exp (-p * v)
  have hc : ContinuousAt h 0 := by
    apply ContinuousAt.mul
    apply ContinuousAt.mul
    · exact (continuousAt_id.add continuousAt_const).zpow₀ ν (Or.inl (by norm_num))
    · exact ((continuousAt_const.mul continuousAt_id).add continuousAt_const).zpow₀ k
        (Or.inl (by norm_num))
    · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt
  have h0 : h 0 = 1 := by simp [h]
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hc (1 / 2) (by norm_num)
  set t := min δ 1 with ht
  have ht0 : 0 < t := lt_min hδ one_pos
  have hlow : ∀ v ∈ Ioo (0 : ℝ) t, 1 / 2 ≤ h v := by
    intro v hv
    have := hball (show dist v 0 < δ by
      rw [Real.dist_eq, sub_zero, abs_of_pos hv.1]; exact lt_of_lt_of_le hv.2 (min_le_left _ _))
    rw [h0, Real.dist_eq] at this
    have := (abs_lt.mp this).1
    linarith
  have hsub : IntegrableOn (fun v : ℝ => (v + 1) ^ ν * (2 * v + 1) ^ k * v ^ α * Real.exp (-p * v))
      (Ioo 0 t) := hint.mono_set (fun v hv => hv.1)
  have hbound : IntegrableOn (fun v : ℝ => v ^ (-1 : ℝ)) (Ioo 0 t) := by
    refine Integrable.mono' (hsub.const_mul 2)
      ((measurable_id.pow_const _).aestronglyMeasurable) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioo (fun v hv => ?_)
    obtain ⟨hv0, hvt⟩ := hv
    have hv1 : v ≤ 1 := le_trans hvt.le (min_le_right _ _)
    have hpow : v ^ (-1 : ℤ) ≤ v ^ α := zpow_le_zpow_right_of_le_one₀ hv0 hv1 hα
    have hlo := hlow v ⟨hv0, hvt⟩
    have hvα : 0 < v ^ α := zpow_pos hv0 α
    rw [Real.rpow_neg_one, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv0)]
    rw [zpow_neg_one] at hpow
    have e : (v + 1) ^ ν * (2 * v + 1) ^ k * v ^ α * Real.exp (-p * v) = h v * v ^ α := by
      simp only [h]; ring
    rw [e]
    nlinarith
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff ht0] at hbound
  norm_num at hbound
