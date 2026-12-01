import OMAStatements.S_mo_437117
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_437117.main := by
  intro a b f hab hf
  exact intermediate_value_Icc hab hf
