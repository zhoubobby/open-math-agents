import OMAStatements.S_oeis_a285388
import Mathlib

open OMA.S_oeis_a285388 in
theorem OMA.solution : type_of% @OMA.S_oeis_a285388.main := by
  have hS : ∀ m : ℕ, ∑ k ∈ Finset.range m, (Nat.cast (Nat.choose (2 * k) k) : ℚ) / (4 : ℚ) ^ k =
      2 * m * (Nat.choose (2 * m) m : ℚ) / 4 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have hc := Nat.succ_mul_centralBinom_succ m
      rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at hc
      have hc' : ((m : ℚ) + 1) * (Nat.choose (2 * (m + 1)) (m + 1) : ℚ) =
          2 * (2 * m + 1) * (Nat.choose (2 * m) m : ℚ) := by exact_mod_cast hc
      push_cast
      have key : 2 * ((m : ℚ) + 1) * (Nat.choose (2 * (m + 1)) (m + 1) : ℚ) / 4 ^ (m + 1) =
          (2 * m + 1) * (Nat.choose (2 * m) m : ℚ) / 4 ^ m := by
        rw [show 2 * ((m : ℚ) + 1) * (Nat.choose (2 * (m + 1)) (m + 1) : ℚ) =
            2 * (2 * (2 * m + 1) * (Nat.choose (2 * m) m : ℚ)) by rw [← hc']; ring, pow_succ]
        field_simp
        ring
      rw [key]
      ring
  intro n hn
  unfold sumA
  rw [hS]
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have h4 : (4 : ℚ) ^ (n ^ 2) = 2 * 2 ^ (2 * n ^ 2 - 1) := by
    rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_succ']
    congr 1
    have : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
    omega
  rw [h4]
  push_cast
  field_simp
