import OMAStatements.S_mo_352708
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_352708.main := by
  intro X _ _ _ _ _ μ
  constructor
  · intro hμ
    refine ⟨CompactlySupportedContinuousMap.integralPositiveLinearMap μ, RealRMK.rieszMeasure_integralPositiveLinearMap, ?_⟩
    intro Λ hΛ
    subst hΛ
    exact (RealRMK.integralPositiveLinearMap_rieszMeasure Λ).symm
  · rintro ⟨Λ, hΛ, _⟩
    rw [← hΛ]
    infer_instance
