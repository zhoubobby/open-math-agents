import OMAStatements.S_mo_415854
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_415854.main := by
  intro n w
  exact geom_sum_mul w n
