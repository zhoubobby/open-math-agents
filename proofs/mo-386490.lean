import OMAStatements.S_mo_386490
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_386490.main := by
  intro p hp
  refine ⟨Measure.dirac (1 / 2), Measure.dirac 0, fun x => min |x| 1, inferInstance, inferInstance,
    ?_, ?_, ?_, ?_⟩
  · intro x y
    have h1 : |min |x| 1 - min |y| 1| ≤ |x - y| := by
      have := abs_min_sub_min_le_max |x| 1 |y| 1
      simp only [sub_self, abs_zero] at this
      refine this.trans ?_
      rw [max_le_iff]
      exact ⟨abs_abs_sub_abs_le_abs_sub x y, abs_nonneg _⟩
    have h2 : |min |x| 1 - min |y| 1| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [min_le_right |x| 1, min_le_right |y| 1,
        le_min (abs_nonneg x) zero_le_one, le_min (abs_nonneg y) zero_le_one]
    rw [Real.dist_eq]
    have hp0 : 0 < 1 / p := by positivity
    rcases le_total |x - y| 1 with h | h
    · rcases eq_or_lt_of_le (abs_nonneg (x - y)) with h0 | h0
      · rw [← h0] at h1 ⊢
        rw [Real.zero_rpow hp0.ne']
        exact h1
      · refine h1.trans ?_
        have := Real.rpow_le_rpow_of_exponent_ge h0 h (show 1 / p ≤ 1 by
          rw [div_le_one (by linarith)]; linarith)
        simpa using this
    · exact h2.trans (Real.one_le_rpow h hp0.le)
  · apply integrable_dirac
    simp
  · apply integrable_dirac
    simp
  · have hle : OMA.S_mo_386490.WpPow p (Measure.dirac (1 / 2)) (Measure.dirac 0)
        ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ p) := by
      unfold OMA.S_mo_386490.WpPow
      refine (iInf_le _ (Measure.dirac ((1 / 2 : ℝ), (0 : ℝ)))).trans ?_
      refine (iInf_le _ ⟨by rw [Measure.map_dirac' measurable_fst],
        by rw [Measure.map_dirac' measurable_snd]⟩).trans ?_
      rw [lintegral_dirac]
      simp [Real.dist_eq]
    refine lt_of_le_of_lt hle ?_
    simp only [integral_dirac]
    rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    have := Real.rpow_lt_rpow_of_exponent_gt (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hp
    norm_num at this ⊢
    exact this
