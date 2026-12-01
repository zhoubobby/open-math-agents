import OMAStatements.S_mo_317368
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_317368.main := by
  intro p _ F a hnorm
  obtain ⟨z, hz, hza, _⟩ := hensels_lemma (F := F) (a := a) hnorm
  exact ⟨z, hz, hza⟩
