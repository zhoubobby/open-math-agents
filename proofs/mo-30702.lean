import OMAStatements.S_mo_30702
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_30702.main := by
  intro a b c ha hb hc
  have key : b * c * (1 - (a / (b + c)) ^ 2) - a * b * (1 - (c / (a + b)) ^ 2) =
      b * (a + b + c) * ((c - a) * (a * c ^ 2 + (a ^ 2 + 3 * a * b + b ^ 2) * c + b ^ 2 * (a + b)))
        / ((b + c) ^ 2 * (a + b) ^ 2) := by
    field_simp
    ring
  have hiff : b * c * (1 - (a / (b + c)) ^ 2) = a * b * (1 - (c / (a + b)) ^ 2) ↔
      (c - a) * (a * c ^ 2 + (a ^ 2 + 3 * a * b + b ^ 2) * c + b ^ 2 * (a + b)) = 0 := by
    rw [← sub_eq_zero, key, div_eq_zero_iff]
    have h1 : b * (a + b + c) ≠ 0 := by positivity
    have h2 : (b + c) ^ 2 * (a + b) ^ 2 ≠ 0 := by positivity
    constructor
    · rintro (h | h)
      · exact (mul_eq_zero.mp h).resolve_left h1
      · exact absurd h h2
    · intro h; left; rw [h, mul_zero]
  refine ⟨hiff, fun h => ?_⟩
  have h0 := hiff.mp h
  have hQ : 0 < a * c ^ 2 + (a ^ 2 + 3 * a * b + b ^ 2) * c + b ^ 2 * (a + b) := by positivity
  rcases mul_eq_zero.mp h0 with h' | h'
  · linarith
  · linarith
