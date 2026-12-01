import OMAStatements.S_mo_304315
import Mathlib

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_304315.main := by
  classical
  intro k σ _ q₁ q₂ h1 h2 hI a b u v hu hv hu0 hv0 heq
  have key : ∀ w : MvPolynomial σ k, w.IsHomogeneous 1 →
      w ∈ Ideal.span ({q₁, q₂} : Set (MvPolynomial σ k)) → w = 0 := by
    intro w hw hwI
    obtain ⟨f1, f2, rfl⟩ := Ideal.mem_span_pair.mp hwI
    ext m
    rw [coeff_zero]
    by_cases hm : Finsupp.weight (1 : σ → ℕ) m = 1
    · have hz : ∀ (f q : MvPolynomial σ k), q.IsHomogeneous 2 → coeff m (f * q) = 0 := by
        intro f q hq
        rw [coeff_mul]
        apply Finset.sum_eq_zero
        intro x hx
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        by_cases hc : coeff x.2 q = 0
        · simp [hc]
        have h3 := hq hc
        have h4 : Finsupp.weight (1 : σ → ℕ) m = Finsupp.weight (1 : σ → ℕ) x.1 + Finsupp.weight (1 : σ → ℕ) x.2 := by
          rw [← hx, map_add]
        omega
      rw [coeff_add, hz f1 q₁ h1, hz f2 q₂ h2, add_zero]
    · by_contra hc
      exact hm (hw hc)
  have hmem : u * v ∈ Ideal.span ({q₁, q₂} : Set (MvPolynomial σ k)) := by
    rw [← heq]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  rcases hI.mem_or_mem hmem with h | h
  · exact hu0 (key u hu h)
  · exact hv0 (key v hv h)
