import OMAStatements.S_mo_354390
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_354390.main := by
  intro α hα hroot n
  set c : ℤ := ⌊α ^ (n + 3)⌋ - 2 * ⌊α ^ (n + 2)⌋ + ⌊α ^ (n + 1)⌋ - ⌊α ^ n⌋ with hc
  have key : α ^ (n + 3) - 2 * α ^ (n + 2) + α ^ (n + 1) - α ^ n = 0 := by
    have : α ^ (n + 3) - 2 * α ^ (n + 2) + α ^ (n + 1) - α ^ n = α ^ n * (α ^ 3 - 2 * α ^ 2 + α - 1) := by
      ring
    rw [this, hroot, mul_zero]
  have f3 := Int.floor_le (α ^ (n + 3))
  have f3' := Int.lt_floor_add_one (α ^ (n + 3))
  have f2 := Int.floor_le (α ^ (n + 2))
  have f2' := Int.lt_floor_add_one (α ^ (n + 2))
  have f1 := Int.floor_le (α ^ (n + 1))
  have f1' := Int.lt_floor_add_one (α ^ (n + 1))
  have f0 := Int.floor_le (α ^ n)
  have f0' := Int.lt_floor_add_one (α ^ n)
  have hcr : (c : ℝ) = (⌊α ^ (n + 3)⌋ : ℝ) - 2 * ⌊α ^ (n + 2)⌋ + ⌊α ^ (n + 1)⌋ - ⌊α ^ n⌋ := by
    rw [hc]
    push_cast
    ring
  have hlo : (-2 : ℝ) < c := by rw [hcr]; linarith
  have hhi : (c : ℝ) < 3 := by rw [hcr]; linarith
  have hlo' : -2 < c := by exact_mod_cast hlo
  have hhi' : c < 3 := by exact_mod_cast hhi
  apply Finset.prod_eq_zero (i := c)
  · rw [Finset.mem_Icc]
    omega
  · exact sub_self c
