import OMAStatements.S_mo_322136
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_322136.main := by
  intro n hn
  have hmp := MeasureTheory.Measure.measurePreserving_zsmul (volume : Measure (AddCircle (1 : ℝ))) hn
  have hf : Measurable (fun x : AddCircle (1 : ℝ) => ((AddCircle.toCircle x : Circle) : ℂ)) := by
    apply Continuous.measurable
    exact continuous_subtype_val.comp AddCircle.continuous_toCircle
  have e : (fun x : AddCircle (1 : ℝ) => ((AddCircle.toCircle x ^ n : Circle) : ℂ)) =
      (fun x : AddCircle (1 : ℝ) => ((AddCircle.toCircle x : Circle) : ℂ)) ∘ (fun x => n • x) := by
    funext x
    simp [AddCircle.toCircle_zsmul]
  rw [e, ← Measure.map_map hf hmp.measurable, hmp.map_eq]
