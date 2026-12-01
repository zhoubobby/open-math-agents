import OMAStatements.S_mo_215733
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_215733.main := by
  intro n A hdet
  dsimp only
  intro x
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨k, -, rfl⟩, hx⟩
    exact ⟨hx, k, rfl⟩
  · rintro ⟨hx, k, rfl⟩
    refine ⟨⟨k, ?_, rfl⟩, hx⟩
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (by rw [hdet]; exact isUnit_one)
    have hk : (fun i => (k i : ℝ)) = A⁻¹ *ᵥ (A *ᵥ fun i => (k i : ℝ)) := by
      rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
    have hb : |(k i : ℝ)| ≤ ∑ j, |A⁻¹ i j| := by
      have h1 : (k i : ℝ) = (A⁻¹ *ᵥ (A *ᵥ fun i => (k i : ℝ))) i := congrFun hk i
      rw [h1]
      simp only [Matrix.mulVec, dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hx j)
    have h2 : |k i| ≤ ⌊∑ j, |A⁻¹ i j|⌋ := Int.le_floor.mpr (by push_cast; exact hb)
    constructor
    · linarith [neg_abs_le (k i)]
    · linarith [le_abs_self (k i)]
