import OMAStatements.S_mo_398305
import Mathlib

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_398305.main := by
  refine ⟨?_, ?_⟩
  · intro p q t hq ht ht1
    set s := t ^ ((p : ℝ) / q) with hs
    have hs0 : 0 ≤ s := Real.rpow_nonneg ht.le _
    have hs1 : s ≤ 1 := Real.rpow_le_one ht.le ht1 (by positivity)
    have hsq : s ^ q = t ^ p := by
      rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul ht.le, div_mul_cancel₀ _ (by exact_mod_cast hq.ne'),
        Real.rpow_natCast]
    have hset : {x : ℝ | x ∈ Icc 0 1 ∧ 0 ≤ t ^ p - x ^ q} = Icc 0 s := by
      ext x
      simp only [mem_ofPred_eq, mem_Icc, sub_nonneg]
      constructor
      · rintro ⟨⟨h0, -⟩, h⟩
        refine ⟨h0, ?_⟩
        rw [← hsq] at h
        exact le_of_pow_le_pow_left₀ hq.ne' hs0 h
      · rintro ⟨h0, h⟩
        refine ⟨⟨h0, h.trans hs1⟩, ?_⟩
        rw [← hsq]
        exact pow_le_pow_left₀ h0 h q
    rw [hset, Real.volume_Icc, sub_zero]
  · intro t ht ht1
    set S := {z : ℝ × ℝ | z.1 ∈ Icc 0 1 ∧ z.2 ∈ Icc 0 1 ∧ z.1 * z.2 ≤ t}
    have hSm : MeasurableSet S := by
      apply MeasurableSet.inter (measurable_fst measurableSet_Icc)
      apply MeasurableSet.inter (measurable_snd measurableSet_Icc)
      exact measurableSet_le (f := fun z : ℝ × ℝ => z.1 * z.2) (g := fun _ => t) (by fun_prop)
        measurable_const
    rw [Measure.volume_eq_prod, Measure.prod_apply hSm]
    have hfib : ∀ x : ℝ, volume (Prod.mk x ⁻¹' S) =
        (Icc 0 t).indicator (fun _ => (1 : ENNReal)) x +
          (Ioc t 1).indicator (fun x => ENNReal.ofReal (t / x)) x := by
      intro x
      by_cases hx0 : 0 ≤ x
      · by_cases hxt : x ≤ t
        · have hfx : Prod.mk x ⁻¹' S = Icc 0 1 := by
            ext y
            simp only [S, mem_preimage, mem_ofPred_eq, mem_Icc]
            constructor
            · rintro ⟨-, h, -⟩; exact h
            · rintro ⟨h0, h1⟩
              refine ⟨⟨hx0, by linarith⟩, ⟨h0, h1⟩, ?_⟩
              nlinarith
          rw [hfx, Real.volume_Icc, indicator_of_mem (show x ∈ Icc 0 t from ⟨hx0, hxt⟩),
            indicator_of_notMem (show x ∉ Ioc t 1 from fun h => by linarith [h.1])]
          simp
        · push Not at hxt
          have hxpos : 0 < x := lt_of_le_of_lt ht.le hxt
          by_cases hx1 : x ≤ 1
          · have hfx : Prod.mk x ⁻¹' S = Icc 0 (t / x) := by
              ext y
              simp only [S, mem_preimage, mem_ofPred_eq, mem_Icc]
              constructor
              · rintro ⟨-, ⟨h0, -⟩, h⟩
                refine ⟨h0, ?_⟩
                rw [le_div_iff₀ hxpos]; linarith
              · rintro ⟨h0, h1⟩
                rw [le_div_iff₀ hxpos] at h1
                have : t / x ≤ 1 := by rw [div_le_one hxpos]; linarith
                refine ⟨⟨hx0, hx1⟩, ⟨h0, ?_⟩, by linarith⟩
                nlinarith
            rw [hfx, Real.volume_Icc, sub_zero,
              indicator_of_notMem (show x ∉ Icc 0 t from fun h => by linarith [h.2]),
              indicator_of_mem (show x ∈ Ioc t 1 from ⟨hxt, hx1⟩), zero_add]
          · push Not at hx1
            have hfx : Prod.mk x ⁻¹' S = ∅ := by
              ext y; simp only [S, mem_preimage, mem_ofPred_eq, mem_Icc, mem_empty_iff_false,
                iff_false]
              rintro ⟨⟨-, h⟩, -⟩; linarith
            rw [hfx, measure_empty,
              indicator_of_notMem (show x ∉ Icc 0 t from fun h => by linarith [h.2]),
              indicator_of_notMem (show x ∉ Ioc t 1 from fun h => by linarith [h.2])]
            simp
      · push Not at hx0
        have hfx : Prod.mk x ⁻¹' S = ∅ := by
          ext y; simp only [S, mem_preimage, mem_ofPred_eq, mem_Icc, mem_empty_iff_false, iff_false]
          rintro ⟨⟨h, -⟩, -⟩; linarith
        rw [hfx, measure_empty,
          indicator_of_notMem (show x ∉ Icc 0 t from fun h => by linarith [h.1]),
          indicator_of_notMem (show x ∉ Ioc t 1 from fun h => by linarith [h.1])]
        simp
    simp_rw [hfib]
    rw [lintegral_add_left (measurable_const.indicator measurableSet_Icc),
      lintegral_indicator measurableSet_Icc, lintegral_indicator measurableSet_Ioc,
      setLIntegral_const, Real.volume_Icc, sub_zero, one_mul]
    have hint : IntegrableOn (fun x : ℝ => t / x) (Ioc t 1) := by
      have : ContinuousOn (fun x : ℝ => t / x) (Icc t 1) :=
        continuousOn_const.div continuousOn_id (fun x hx => by linarith [hx.1])
      exact (this.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall
        fun x hx => div_nonneg ht.le (by linarith [hx.1])))]
    have hval : ∫ x in Ioc t 1, t / x = t * Real.log (1 / t) := by
      rw [← intervalIntegral.integral_of_le ht1]
      simp_rw [div_eq_mul_inv]
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ht one_pos]
      simp
    rw [hval, ← ENNReal.ofReal_add ht.le]
    have : 0 ≤ Real.log (1 / t) := Real.log_nonneg (by rw [le_div_iff₀ ht]; linarith)
    positivity
