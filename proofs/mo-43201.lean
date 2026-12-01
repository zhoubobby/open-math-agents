import OMAStatements.S_mo_43201
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_43201.main := by
  intro G A _ _ f hf
  have P2 : ∀ g₁ g₂ h : G, f (g₁ + g₂) h - f h (g₁ + g₂) =
      (f g₁ h - f h g₁) + (f g₂ h - f h g₂) := by
    intro g₁ g₂ h
    have e1 := hf g₁ g₂ h
    have e2 := hf h g₁ g₂
    have e3 := hf g₁ h g₂
    rw [add_comm h g₁] at e2
    rw [add_comm h g₂] at e3
    rw [← sub_eq_zero]
    have key : f (g₁ + g₂) h - f h (g₁ + g₂) - ((f g₁ h - f h g₁) + (f g₂ h - f h g₂)) =
        -((f g₁ (g₂ + h) + f g₂ h) - (f (g₁ + g₂) h + f g₁ g₂)) -
          ((f h (g₁ + g₂) + f g₁ g₂) - (f (g₁ + h) g₂ + f h g₁)) +
          ((f g₁ (g₂ + h) + f h g₂) - (f (g₁ + h) g₂ + f g₁ h)) := by
      abel
    rw [key, sub_eq_zero.mpr e1, sub_eq_zero.mpr e2, sub_eq_zero.mpr e3]
    abel
  refine ⟨fun g => sub_self _, P2, ?_⟩
  intro g h₁ h₂
  have := P2 h₁ h₂ g
  rw [show f g (h₁ + h₂) - f (h₁ + h₂) g = -(f (h₁ + h₂) g - f g (h₁ + h₂)) by abel, this]
  abel
