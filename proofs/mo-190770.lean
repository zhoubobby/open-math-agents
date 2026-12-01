import OMAStatements.S_mo_190770
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_190770.main := by
  have hcomm : ∀ g h : Equiv.Perm (Fin 3), Equiv.Perm.sign (g * h * g⁻¹ * h⁻¹) = 1 := by
    intro g h
    simp only [map_mul, map_inv]
    rw [mul_comm (Equiv.Perm.sign g) (Equiv.Perm.sign h)]
    group
  have hcube : ∀ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ = 1 → σ ^ 3 = 1 := by decide
  refine ⟨?_, ?_⟩
  · intro g h hord
    have h3 := orderOf_dvd_of_pow_eq_one (hcube _ (hcomm g h))
    rw [hord] at h3
    omega
  · intro σ
    constructor
    · rintro ⟨g, h, rfl⟩
      exact hcomm g h
    · revert σ
      decide
