import OMAStatements.S_mo_316415
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_316415.main := by
  intro a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃ x₂ x₃ y₂ y₃ hdet h1 h2 h3 _ _
  have key : (a₁₂ * a₂₃ * a₃₁ - a₁₃ * a₂₁ * a₃₂) * x₂ = 0 := by
    linear_combination a₂₃ * a₃₁ * h1 - a₁₃ * a₃₂ * h2 - a₁₃ * a₂₃ * h3
  have hx2 : x₂ = 0 := (mul_eq_zero.mp key).resolve_left hdet
  exact ⟨hx2, fun h => h.1 hx2⟩
