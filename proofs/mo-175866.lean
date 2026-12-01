import OMAStatements.S_mo_175866
import Mathlib

open Matrix OMA.S_mo_175866 in
theorem OMA.solution : type_of% @OMA.S_mo_175866.main := by
  intro d n P
  have hnn : ∀ v : Fin n → ℝ, 0 ≤ v ⬝ᵥ v := by
    intro v; simp only [dotProduct]; exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨l, hl⟩
    by_cases h : ∀ j, l j = 0
    · refine ⟨0, 0, fun i k => ?_⟩
      have h0 : P i ⬝ᵥ P i = 0 := by
        have := hl i i; simp only [covariance] at this; rw [this, h i, zero_mul]
      have := dotProduct_self_eq_zero.mp h0
      simp [this]
    · push Not at h
      obtain ⟨j, hj⟩ := h
      refine ⟨l, (1 / l j) • P j, fun i k => ?_⟩
      have hv : (P i - l i • ((1 / l j) • P j)) ⬝ᵥ (P i - l i • ((1 / l j) • P j)) = 0 := by
        simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
          smul_eq_mul]
        have h1 := hl i i
        have h2 := hl i j
        have h3 := hl j i
        have h4 := hl j j
        simp only [covariance] at h1 h2 h3 h4
        rw [h1, h2, h3, h4]
        field_simp
        ring
      have := congrFun (dotProduct_self_eq_zero.mp hv) k
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      simp only [Pi.smul_apply, smul_eq_mul]
      linarith
  · rintro ⟨a, u, hP⟩
    refine ⟨fun i => a i * Real.sqrt (u ⬝ᵥ u), fun i j => ?_⟩
    have hs : Real.sqrt (u ⬝ᵥ u) * Real.sqrt (u ⬝ᵥ u) = u ⬝ᵥ u := Real.mul_self_sqrt (hnn u)
    simp only [covariance, dotProduct, hP]
    have : ∑ k, a i * u k * (a j * u k) = a i * a j * ∑ k, u k * u k := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
    rw [this]
    have hs' : Real.sqrt (∑ k, u k * u k) * Real.sqrt (∑ k, u k * u k) = ∑ k, u k * u k := hs
    linear_combination (-(a i * a j)) * hs'
  · intro j hj ⟨l, hl⟩ i k
    rw [hl i k, hl i j, hl k j]
    have hjj := hl j j
    rw [hjj] at hj ⊢
    have hsq : Real.sqrt (l j * l j) = |l j| := Real.sqrt_mul_self_eq_abs (l j)
    rw [hsq]
    have hne : l j ≠ 0 := by intro h0; rw [h0] at hj; simp at hj
    have habs : |l j| * |l j| = l j * l j := abs_mul_abs_self (l j)
    have hapos : 0 < |l j| := abs_pos.mpr hne
    field_simp
    rw [show (|l j|) ^ 2 = l j * l j by rw [sq, habs]]
    ring
