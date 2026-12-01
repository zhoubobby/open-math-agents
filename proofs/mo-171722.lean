import OMAStatements.S_mo_171722
import Mathlib

open MulAction in
theorem OMA.solution : type_of% @OMA.S_mo_171722.main := by
  refine ⟨?_, ?_⟩
  · intro G X _ _ _ _ _ _ _ x
    let f := (orbitEquivQuotientStabilizer G x).symm
    have hc : Continuous f := by
      apply isQuotientMap_quotient_mk'.continuous_iff.mpr
      apply continuous_induced_rng.mpr
      exact continuous_id.smul continuous_const
    exact ⟨hc.homeoOfEquivCompactToT2, fun g => rfl⟩
  · intro M X _ _ _ _ _ _ _ x
    let f := Setoid.quotientKerEquivRange (fun m : M => m • x)
    have hc : Continuous f := by
      apply isQuotientMap_quotient_mk'.continuous_iff.mpr
      apply continuous_induced_rng.mpr
      exact continuous_id.smul continuous_const
    exact ⟨hc.homeoOfEquivCompactToT2, fun m => rfl⟩
