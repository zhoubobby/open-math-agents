import OMAStatements.S_mo_134131
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_134131.main := by
  intro x y h hx
  have hx1 : 1 + x ≠ 0 := by
    intro h1
    apply hx
    linarith
  refine ⟨y / (1 + x), ?_⟩
  set t := y / (1 + x) with htdef
  have hy : y = t * (1 + x) := by rw [htdef, div_mul_cancel₀ y hx1]
  clear_value t
  subst hy
  have hpos : 1 + t ^ 2 ≠ 0 := by positivity
  have key : x * (1 + t ^ 2) = 1 - t ^ 2 := by
    have h0 : (1 + x) * (x * (1 + t ^ 2) - (1 - t ^ 2)) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact absurd h1 hx1
    · linarith
  constructor
  · rw [eq_div_iff hpos]
    exact key
  · rw [eq_div_iff hpos]
    linear_combination t * key
