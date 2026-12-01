import OMAStatements.S_mo_315624
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_315624.main := by
  intro mu nu _ _ h
  exact Measure.withDensity_rnDeriv_eq mu nu h
