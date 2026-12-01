import OMAStatements.S_mo_141970
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_141970.main := by
  intro n A hsym hZ hcol
  have hrow : ∀ i, ∑ j, A i j = 1 := by
    intro i
    have := congrFun hcol i
    simp only [Matrix.vecMul, dotProduct, one_mul] at this
    rw [← this]
    apply Finset.sum_congr rfl
    intro j _
    exact (congrFun (congrFun hsym j) i).symm ▸ rfl
  have mono : ∀ x : Fin n → ℝ, (∀ i, 0 ≤ (A *ᵥ x) i) → ∀ i, 0 ≤ x i := by
    intro x hx i0
    by_contra hneg
    push Not at hneg
    obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ x ⟨i0, Finset.mem_univ _⟩
    have hxk : x k < 0 := lt_of_le_of_lt (hk i0 (Finset.mem_univ _)) hneg
    have hle : (A *ᵥ x) k ≤ x k := by
      simp only [Matrix.mulVec, dotProduct]
      calc ∑ j, A k j * x j ≤ ∑ j, A k j * x k := by
            apply Finset.sum_le_sum
            intro j _
            by_cases hj : j = k
            · rw [hj]
            · exact mul_le_mul_of_nonpos_left (hk j (Finset.mem_univ _)) (hZ k j (Ne.symm hj))
        _ = x k := by rw [← Finset.sum_mul, hrow k, one_mul]
    linarith [hx k]
  have hinj : Function.Injective (A *ᵥ ·) := by
    intro x y hxy
    have h0 : A *ᵥ (x - y) = 0 := by
      simp only at hxy
      rw [Matrix.mulVec_sub, hxy, sub_self]
    have h1 := mono (x - y) (fun i => by rw [h0]; rfl)
    have h2 := mono (y - x) (fun i => by
      rw [show y - x = -(x - y) by abel, Matrix.mulVec_neg, h0, neg_zero]; rfl)
    funext i
    have a1 := h1 i
    have a2 := h2 i
    simp only [Pi.sub_apply] at a1 a2
    linarith
  have hunit : IsUnit A := Matrix.mulVec_injective_iff_isUnit.mp hinj
  refine ⟨hZ, hunit, ?_⟩
  intro i j
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hunit
  have hcolj : A *ᵥ (A⁻¹ *ᵥ Pi.single j 1) = Pi.single j 1 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  have := mono (A⁻¹ *ᵥ Pi.single j 1) (fun k => by
    rw [hcolj]
    by_cases hk : k = j
    · subst hk; simp
    · simp [Pi.single_apply, hk])
  have e : (A⁻¹ *ᵥ Pi.single j 1) i = A⁻¹ i j := by
    simp [Matrix.mulVec_single]
  rw [← e]
  exact this i
