import OMAStatements.S_mo_500718
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_500718.main := by
  intro n v
  exact Matrix.det_vandermonde v
