import OMAStatements.S_mo_439145
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_439145.main := by
  intro d hd hsq
  exact Pell.exists_of_not_isSquare hd hsq
