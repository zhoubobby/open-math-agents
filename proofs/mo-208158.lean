import OMAStatements.S_mo_208158
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_208158.main := by
  intro a b x₀ y₀ z₀ hb hab hne h
  have hz : z₀ ≠ 0 := by
    intro hz0
    rw [hz0] at h
    have hx : x₀ = 0 := by nlinarith [sq_nonneg x₀, sq_nonneg y₀]
    have hy : y₀ = 0 := by nlinarith [sq_nonneg x₀, sq_nonneg y₀]
    exact hne ⟨hx, hy, hz0⟩
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  refine ⟨?_, ?_, ?_⟩
  · have : a * b * z₀ ^ 2 ≠ 0 := by positivity
    exact neg_ne_zero.mpr this
  · rw [Matrix.det_fin_three]
    simp
    have e : -(a * b * (a * x₀)) * (a * b * x₀) * z₀ - -(a * b * (a * x₀)) * 0 * (b * y₀) -
        -(a * b * (b * y₀)) * -(a * b * y₀) * z₀ + -(a * b * (b * y₀)) * 0 * (a * x₀) +
        a * b * z₀ * -(a * b * y₀) * (b * y₀) - a * b * z₀ * (a * b * x₀) * (a * x₀) =
        -2 * (a * b) ^ 2 * z₀ ^ 3 := by
      linear_combination (-2 * (a * b) ^ 2 * z₀) * h
    first
      | (rw [e]; positivity)
      | (intro h'; apply (show -2 * (a * b) ^ 2 * z₀ ^ 3 ≠ 0 by positivity); linear_combination h' - (-2 * (a * b) ^ 2 * z₀) * h)
      | (intro h'; apply (show -2 * (a * b) ^ 2 * z₀ ^ 3 ≠ 0 by positivity); linear_combination -h' - (-2 * (a * b) ^ 2 * z₀) * h)
  · intro x y z
    simp [OMA.S_mo_208158.f₀, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    linear_combination (a * b * (a * x ^ 2 + b * y ^ 2)) * h
