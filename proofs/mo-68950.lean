import OMAStatements.S_mo_68950
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_68950.main := by
  intro K V _ _ _
  first
    | exact ⟨Module.Basis.ofVectorSpaceIndex K V, ⟨Module.Basis.ofVectorSpace K V⟩⟩
    | exact ⟨Basis.ofVectorSpaceIndex K V, ⟨Basis.ofVectorSpace K V⟩⟩
