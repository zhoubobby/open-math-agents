import OMAStatements.S_mo_490873
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_490873.main := by
  intro G _ _
  have key : ∀ (f g : MonoidAlgebra ℤ G) (y : G),
      (f * g).coeff y = ∑ h : G, f.coeff h * g.coeff (h⁻¹ * y) := by
    intro f g y
    rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype]
    intro h; simp
  refine ⟨?_, ?_⟩
  · intro A f g hf hg a ha x
    rw [key, key]
    refine Fintype.sum_equiv a.toEquiv.symm _ _ ?_
    intro h
    have hs : a.toEquiv.symm h = a.symm h := rfl
    rw [hs]
    have e1 : f.coeff h = f.coeff (a.symm h) := by
      have := hf a ha (a.symm h)
      rwa [MulEquiv.apply_symm_apply] at this
    have e2 : g.coeff (h⁻¹ * a x) = g.coeff ((a.symm h)⁻¹ * x) := by
      have := hg a ha ((a.symm h)⁻¹ * x)
      rwa [map_mul, map_inv, MulEquiv.apply_symm_apply] at this
    rw [e1, e2]
  · intro H f g hf hg h₁ hh₁ h₂ hh₂ x
    rw [key, key]
    refine Fintype.sum_equiv (Equiv.mulLeft h₁⁻¹) _ _ ?_
    intro h
    have e1 : f.coeff h = f.coeff (h₁⁻¹ * h) := by
      have := hf h₁⁻¹ (H.inv_mem hh₁) 1 H.one_mem h
      rw [mul_one] at this; exact this.symm
    have e2 : g.coeff (h⁻¹ * (h₁ * x * h₂)) = g.coeff ((h₁⁻¹ * h)⁻¹ * x) := by
      have := hg 1 H.one_mem h₂ hh₂ ((h₁⁻¹ * h)⁻¹ * x)
      rw [← this]
      congr 1
      group
    simp only [Equiv.coe_mulLeft]
    rw [e1, e2]
