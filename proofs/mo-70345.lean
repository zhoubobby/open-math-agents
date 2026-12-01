import OMAStatements.S_mo_70345
import Mathlib

open OMA.S_mo_70345 in
theorem OMA.solution : type_of% @OMA.S_mo_70345.main := by
  intro x n
  have hS : ∀ n : ℕ, S x n = (∑ i ∈ Finset.Icc 1 n, x i ^ 2) - (∑ i ∈ Finset.Icc 1 n, x i) ^ 2 / n := by
    intro n
    simp only [S, mean]
    set A := ∑ i ∈ Finset.Icc 1 n, x i with hA
    have e : ∀ i ∈ Finset.Icc 1 n, (x i - A / n) ^ 2 = x i ^ 2 - 2 * (A / n) * x i + (A / n) ^ 2 :=
      fun i _ => by ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← hA, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    simp only [add_tsub_cancel_right]
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp
    · have hn : (n : ℝ) ≠ 0 := by positivity
      field_simp
      ring
  rw [hS, hS]
  simp only [mean]
  rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
  set A := ∑ i ∈ Finset.Icc 1 n, x i
  set Q := ∑ i ∈ Finset.Icc 1 n, x i ^ 2
  set y := x (n + 1)
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp [A, Q]
  · have hn : (n : ℝ) ≠ 0 := by positivity
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
