import OMAStatements.S_mo_487465
import Mathlib

open OMA.S_mo_487465 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_487465.main := by
  intro R _ y₁ y₂ d hd
  have hS : ∑ i ∈ Finset.range (d + 1), (-1 : ℤ) ^ i * ((d.choose i : ℤ)) ^ 2 = 0 := by
    set S := ∑ i ∈ Finset.range (d + 1), (-1 : ℤ) ^ i * ((d.choose i : ℤ)) ^ 2 with hSdef
    have h1 : S = -S := by
      conv_lhs => rw [hSdef, ← Finset.sum_range_reflect]
      rw [hSdef, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub : d + 1 - 1 - i = d - i := by omega
      rw [hsub, Nat.choose_symm hi']
      have h := Odd.neg_one_pow (α := ℤ) hd
      rw [← Nat.sub_add_cancel hi', pow_add] at h
      rcases neg_one_pow_eq_or ℤ i with h' | h' <;> rw [h'] at h ⊢ <;>
        nlinarith [sq_nonneg ((d.choose i : ℤ))]
    linarith
  have key : ∀ y : R, (∑ i ∈ Finset.range (d + 1),
      C (((d.choose i * d.choose i : ℕ) : R) * y ^ (d - i)) * X ^ i).IsRoot (-y) := by
    intro y
    rw [IsRoot, eval_finsetSum]
    have e : ∀ i ∈ Finset.range (d + 1),
        eval (-y) (C (((d.choose i * d.choose i : ℕ) : R) * y ^ (d - i)) * X ^ i) =
          (((-1 : ℤ) ^ i * ((d.choose i : ℤ)) ^ 2 : ℤ) : R) * y ^ d := by
      intro i hi
      have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [eval_mul, eval_C, eval_pow, eval_X, neg_pow, ← pow_sub_mul_pow y hi']
      push_cast
      ring
    rw [Finset.sum_congr rfl e, ← Finset.sum_mul, ← Int.cast_sum, hS, Int.cast_zero, zero_mul]
  have hdvd : ∀ y : R, ∀ p : R[X], p.IsRoot (-y) → X + C y ∣ p := by
    intro y p hp
    have : X + C y = X - C (-y) := by rw [C_neg, sub_neg_eq_add]
    rw [this]
    exact dvd_iff_isRoot.mpr hp
  constructor
  · apply hdvd
    have hP : P 0 d y₁ y₂ = ∑ i ∈ Finset.range (d + 1),
        C (((d.choose i * d.choose i : ℕ) : R) * y₂ ^ (d - i)) * X ^ i := by
      simp [P]
    rw [hP]
    exact key y₂
  · apply hdvd
    have hP : P d 0 y₁ y₂ = ∑ i ∈ Finset.range (d + 1),
        C (((d.choose i * d.choose i : ℕ) : R) * y₁ ^ (d - i)) * X ^ i := by
      simp [P]
    rw [hP]
    exact key y₁
