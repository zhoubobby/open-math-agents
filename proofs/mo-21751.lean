import OMAStatements.S_mo_21751
import Mathlib

open TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_21751.main := by
  intro hinj
  let f₁ : ℂ ⊗[ℝ] ℂ →ₐ[ℝ] ℂ := Algebra.TensorProduct.lmul' ℝ
  let f₂ : ℂ ⊗[ℝ] ℂ →ₐ[ℝ] ℂ :=
    Algebra.TensorProduct.productMap (AlgHom.id ℝ ℂ) Complex.conjAe.toAlgHom
  let P₁ : PrimeSpectrum (ℂ ⊗[ℝ] ℂ) := ⟨RingHom.ker f₁.toRingHom, RingHom.ker_isPrime _⟩
  let P₂ : PrimeSpectrum (ℂ ⊗[ℝ] ℂ) := ⟨RingHom.ker f₂.toRingHom, RingHom.ker_isPrime _⟩
  have hsub : Subsingleton (PrimeSpectrum ℂ) := by
    constructor
    intro p q
    ext1
    rw [Ideal.eq_bot_of_prime p.asIdeal, Ideal.eq_bot_of_prime q.asIdeal]
  have heq := hinj (a₁ := P₁) (a₂ := P₂) (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  have hx1 : (Complex.I ⊗ₜ[ℝ] (1 : ℂ) - (1 : ℂ) ⊗ₜ[ℝ] Complex.I) ∈ P₁.asIdeal := by
    show f₁ _ = 0
    simp [f₁]
  have hx2 : (Complex.I ⊗ₜ[ℝ] (1 : ℂ) - (1 : ℂ) ⊗ₜ[ℝ] Complex.I) ∉ P₂.asIdeal := by
    show f₂ _ ≠ 0
    simp [f₂]
  rw [heq] at hx1
  exact hx2 hx1
