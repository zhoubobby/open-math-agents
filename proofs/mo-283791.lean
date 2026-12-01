import OMAStatements.S_mo_283791
import Mathlib

open MeasureTheory Set OMA.S_mo_283791 in
theorem OMA.solution : type_of% @OMA.S_mo_283791.main := by
  let R : Set (ℝ × ℝ) := regionBetween (fun _ => (1 / 2 : ℝ)) (fun x => x + 1 / 2) (Ioo 0 (1 / 2))
  have hR : volume R = ENNReal.ofReal (1 / 8) := by
    rw [Measure.volume_eq_prod]
    have hg : Continuous fun x : ℝ => x + 1 / 2 := by fun_prop
    rw [volume_regionBetween_eq_integral (f := fun _ => (1 / 2 : ℝ)) (g := fun x => x + 1 / 2)
      (continuous_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (hg.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      measurableSet_Ioo (fun x hx => by linarith [hx.1])]
    congr 1
    simp only [Pi.sub_apply, add_sub_cancel_right]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
      integral_id]
    norm_num
  have hRm : MeasurableSet R :=
    measurableSet_regionBetween measurable_const (measurable_id.add measurable_const)
      measurableSet_Ioo
  have hset : triangleCuts = R ∪ Prod.swap ⁻¹' R := by
    ext ⟨x, y⟩
    simp only [triangleCuts, R, regionBetween, mem_ofPred_eq, mem_union, mem_preimage,
      Prod.swap_prod_mk, mem_Ioo, mem_Icc]
    rcases le_total x y with h | h
    · rw [min_eq_left h, max_eq_right h]
      constructor
      · rintro ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩, h1, h2, h3⟩
        left; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
      · rintro (⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩)
        · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith
        · exfalso; linarith
    · rw [min_eq_right h, max_eq_left h]
      constructor
      · rintro ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩, h1, h2, h3⟩
        right; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
      · rintro (⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩)
        · exfalso; linarith
        · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith
  have hdisj : Disjoint R (Prod.swap ⁻¹' R) := by
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨⟨h1, h2⟩, h3, h4⟩ ⟨⟨h5, h6⟩, h7, h8⟩
    simp only [Prod.swap_prod_mk] at h5 h6 h7 h8
    linarith
  have hswap : volume (Prod.swap ⁻¹' R) = volume R := by
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).measure_preimage hRm.nullMeasurableSet
  rw [hset, measure_union hdisj (measurable_swap hRm), hswap, hR, ← ENNReal.ofReal_add
    (by norm_num) (by norm_num)]
  norm_num
  rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
  simp
