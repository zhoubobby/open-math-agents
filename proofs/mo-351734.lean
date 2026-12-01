import OMAStatements.S_mo_351734
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_351734.main := by
  intro F E _ _ _ _ α
  have hα : IsIntegral F α := Algebra.IsIntegral.isIntegral α
  exact ⟨minpoly.natDegree_le α, minpoly.degree_dvd hα⟩
