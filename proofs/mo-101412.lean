import OMAStatements.S_mo_101412
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_101412.main := by
  refine ⟨isOpen_Ioo.locallyCompactSpace, inferInstance, ?_⟩
  rintro ⟨n, Y, hY, ⟨e⟩⟩
  haveI : CompleteSpace Y := hY.completeSpace_coe
  haveI : CompleteSpace (Set.Ioo (0 : ℝ) 1) := e.completeSpace_iff.mpr inferInstance
  have hc : IsComplete (Set.Ioo (0 : ℝ) 1) := completeSpace_coe_iff_isComplete.mp inferInstance
  have hcl : IsClosed (Set.Ioo (0 : ℝ) 1) := hc.isClosed
  have h0 : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num)]; simp
  rw [hcl.closure_eq] at h0
  simp at h0
