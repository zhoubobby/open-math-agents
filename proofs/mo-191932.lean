import OMAStatements.S_mo_191932
import Mathlib

open OMA.S_mo_191932 in
theorem OMA.solution : type_of% @OMA.S_mo_191932.main := by
  have e1 : ∀ a b c : ℤ, S 1 a b c = 0 := by intro a b c; simp only [S]; ring
  have e3 : ∀ a b c : ℤ, S 3 a b c = 24 * (a * b * c) := by intro a b c; simp only [S]; ring
  have e7 : ∀ a b c : ℤ, S 7 a b c = -56 * (a * b * c) * Q a b c := by
    intro a b c; simp only [S, Q]; ring
  refine ⟨fun a b c d e f => ⟨by rw [e1, e1], fun h1 h2 => ⟨by rw [e3, e3, h1], by rw [e7, e7, h1, h2]⟩⟩, ?_⟩
  decide +kernel
