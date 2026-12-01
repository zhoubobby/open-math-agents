import OMAStatements.S_mo_488218
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_488218.main := by
  intro K _ A _
  let A' : LocalSubring K := LocalSubring.mk A
  obtain ⟨B, h, hloc⟩ := A'.exists_le_valuationSubring
  exact ⟨B, h, hloc⟩
