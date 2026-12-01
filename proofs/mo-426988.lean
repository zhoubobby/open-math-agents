import OMAStatements.S_mo_426988
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_426988.main := by
  intro n φ rows hrows hcov assignment
  constructor
  · rintro ⟨row, hrow, hh⟩
    exact (hrows row hrow).2.1 assignment hh
  · rintro ⟨col, hcol, hh⟩
    obtain ⟨row, hrow, hsub⟩ := hcov col hcol
    exact ⟨row, hrow, fun lit hlit => hh lit (hsub hlit)⟩
