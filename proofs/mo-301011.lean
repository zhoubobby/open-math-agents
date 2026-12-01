import OMAStatements.S_mo_301011
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_301011.main := by
  intro n
  exact Nat.sum_four_squares n
