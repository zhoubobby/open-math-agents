import OMAStatements.S_mo_52355
import Mathlib

open OMA.S_mo_52355

theorem OMA.solution : type_of% @OMA.S_mo_52355.main := by
  intro q h0 h1 hm1
  have hq2 : q ^ 2 ≠ 1 := by
    intro h; rcases sq_eq_one_iff.mp h with h | h
    · exact h1 h
    · exact hm1 h
  have hsq : ∀ k : ℕ, k ≠ 0 → (q ^ 2) ^ k ≠ 1 := by
    intro k hk h
    exact hq2 ((pow_eq_one_iff_of_nonneg (sq_nonneg q) hk).mp h)
  have hA : q - q⁻¹ ≠ 0 := by
    intro h
    have : q ^ 2 = 1 := by field_simp at h; linarith
    exact hq2 this
  have hB : q ^ 6 - (q ^ 6)⁻¹ ≠ 0 := by
    intro h
    have : q ^ 12 = 1 := by
      have h6 : q ^ 6 ≠ 0 := pow_ne_zero 6 h0
      field_simp at h
      nlinarith [h]
    exact hsq 6 (by norm_num) (by rw [← pow_mul]; exact this)
  have hC : 1 - q ^ 2 + q ^ 4 ≠ 0 := by nlinarith [sq_nonneg (q ^ 2 - 1 / 2)]
  have h12 : q ^ 12 ≠ 1 := fun h => hsq 6 (by norm_num) (by rw [← pow_mul]; exact h)
  have h12a : q ^ 12 - 1 ≠ 0 := sub_ne_zero.mpr h12
  have h12b : -1 + q ^ 12 ≠ 0 := by intro h; apply h12; linarith
  unfold qint
  field_simp
  ring_nf
