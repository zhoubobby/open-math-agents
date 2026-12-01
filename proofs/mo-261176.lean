import OMAStatements.S_mo_261176
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_261176.main := by
  intro f hf hmono
  exact lintegral_iSup hf hmono
