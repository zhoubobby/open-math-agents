import OMAStatements.S_mo_235369
import Mathlib

open OMA.S_mo_235369 in
theorem OMA.solution : type_of% @OMA.S_mo_235369.main := by
  intro n x y hxy
  have hd : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  have rec2 : ∀ (k : ℕ) (t : ℝ), H (k + 2) t = 2 * t * H (k + 1) t - 2 * ((k : ℝ) + 1) * H k t :=
    fun k t => rfl
  induction n with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one,
      mul_one, div_one]
    rw [rec2 0 x, rec2 0 y]
    simp only [H, Nat.cast_zero, zero_add]
    norm_num
    field_simp
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rw [show n + 1 + 2 = (n + 1) + 2 from rfl, rec2 (n + 1) x, rec2 (n + 1) y]
    rw [show n + 1 + 1 = n + 2 from rfl, rec2 n x, rec2 n y]
    rw [Nat.factorial_succ (n + 1), Nat.factorial_succ n]
    push_cast
    field_simp
    ring
