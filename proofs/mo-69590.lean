import OMAStatements.S_mo_69590
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_69590.main := by
  refine ⟨Measure.dirac 0, inferInstance, ?_⟩
  rintro ⟨f, ν, hf, hν, hmap⟩
  have h1 : Measure.map f (Measure.dirac (0:ℝ)) = Measure.dirac (hf.mk f 0) := by
    rw [Measure.map_congr hf.ae_eq_mk, Measure.map_dirac' hf.measurable_mk]
  rw [h1] at hmap
  have hemb : MeasurableEmbedding (Subtype.val : Set.Icc (0:ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have h0 : (volume : Measure ℝ).comap Subtype.val {hf.mk f 0} = 0 := by
    rw [hemb.comap_apply]
    simp
  have h2 : ν {hf.mk f 0} = 0 := hν h0
  rw [← hmap, Measure.dirac_apply_of_mem (Set.mem_singleton _)] at h2
  exact one_ne_zero h2
