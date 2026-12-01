import OMAStatements.S_mo_114530
import Mathlib

open OMA.S_mo_114530 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_114530.main := by
  intro n hn m S heq
  let i0 : Fin n := ⟨0, hn⟩
  let x1 : Fin n → ℝ := Pi.single i0 1
  let x2 : Fin n → ℝ := Pi.single i0 (-1)
  have hx : ∀ c : ℝ, |c| = 1 → (Pi.single i0 c : Fin n → ℝ) ∈ AbsSumOne n := by
    intro c hc
    show ∑ i, |(Pi.single i0 c : Fin n → ℝ) i| = 1
    rw [Finset.sum_eq_single i0]
    · simpa using hc
    · intro j _ hj; simp [hj]
    · simp
  have h1 : x1 ∈ S.feasibleX := heq ▸ hx 1 (by simp)
  have h2 : x2 ∈ S.feasibleX := heq ▸ hx (-1) (by simp)
  obtain ⟨y1, hA1, hE1⟩ := h1
  obtain ⟨y2, hA2, hE2⟩ := h2
  have hsum : x1 + x2 = 0 := by
    funext j
    by_cases hj : j = i0
    · subst hj; simp [x1, x2]
    · simp [x1, x2, hj]
  have h0 : (0 : Fin n → ℝ) ∈ S.feasibleX := by
    refine ⟨(1 / 2 : ℝ) • (y1 + y2), fun i => ?_, fun j => ?_⟩
    · have e : (S.A *ᵥ (0 : Fin n → ℝ)) i + (S.B *ᵥ ((1 / 2 : ℝ) • (y1 + y2))) i =
          (1 / 2) * (((S.A *ᵥ x1) i + (S.B *ᵥ y1) i) + ((S.A *ᵥ x2) i + (S.B *ᵥ y2) i)) := by
        rw [show (0 : Fin n → ℝ) = (1 / 2 : ℝ) • (x1 + x2) by rw [hsum, smul_zero]]
        simp only [mulVec_smul, mulVec_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        ring
      rw [e]
      linarith [hA1 i, hA2 i]
    · have e : (S.E *ᵥ (0 : Fin n → ℝ)) j + (S.F *ᵥ ((1 / 2 : ℝ) • (y1 + y2))) j =
          (1 / 2) * (((S.E *ᵥ x1) j + (S.F *ᵥ y1) j) + ((S.E *ᵥ x2) j + (S.F *ᵥ y2) j)) := by
        rw [show (0 : Fin n → ℝ) = (1 / 2 : ℝ) • (x1 + x2) by rw [hsum, smul_zero]]
        simp only [mulVec_smul, mulVec_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        ring
      rw [e, hE1 j, hE2 j]
      ring
  rw [heq] at h0
  have : ∑ i, |(0 : Fin n → ℝ) i| = 1 := h0
  simp at this
