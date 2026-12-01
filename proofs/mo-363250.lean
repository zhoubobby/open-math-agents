import OMAStatements.S_mo_363250
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_363250.main := by
  intro E _ _ _ _ _ mu _ L _ F s hF hsym hconv h
  exact exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure hF hsym hconv h
