import OMAStatements.S_mo_472989
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_472989.main := by
  intro n a c B hB
  let w : Fin n → (Fin n → ℝ) := fun i => (hB.eigenvectorBasis i : Fin n → ℝ)
  have hw : ∀ i, B *ᵥ w i = hB.eigenvalues i • w i := fun i => hB.mulVec_eigenvectorBasis i
  have hon := orthonormal_iff_ite.mp hB.eigenvectorBasis.orthonormal
  refine ⟨hB.eigenvalues, fun i => Sum.elim (fun _ : Unit => (0 : ℝ)) (w i), fun i => ?_, fun i j => ?_⟩
  · have e1 : (Sum.elim (fun _ : Unit => (0 : ℝ)) (w i)) ∘ Sum.inl = (0 : Unit → ℝ) := by
      funext x; rfl
    have e2 : (Sum.elim (fun _ : Unit => (0 : ℝ)) (w i)) ∘ Sum.inr = w i := by funext x; rfl
    rw [fromBlocks_mulVec, e1, e2, Matrix.mulVec_zero, Matrix.mulVec_zero, zero_add, zero_add,
      hw i]
    ext k
    rcases k with k | k <;> simp
  · rw [dotProduct, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, zero_add]
    have := hon i j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at this
    rw [← this]
    simp [dotProduct, w, mul_comm]
