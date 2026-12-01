import OMAStatements.S_mo_513991
import Mathlib

open OMA.S_mo_513991

theorem OMA.solution : type_of% @OMA.S_mo_513991.main := by
  intro k hk1 hk7
  interval_cases k <;> decide +kernel
