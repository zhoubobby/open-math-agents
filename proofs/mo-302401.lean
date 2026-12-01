import OMAStatements.S_mo_302401
import Mathlib

open OMA.S_mo_302401 in
theorem OMA.solution : type_of% @OMA.S_mo_302401.main := by
  intro x hx0 hxs
  have key : ∀ s > 0, ∀ y, x s ≤ y → betValue s (x s) y = 1 - (1 + s) * x s := by
    intro s hs y hy
    unfold betValue
    rw [max_eq_left (by linarith), min_eq_left hy]
    ring
  refine ⟨?_, ?_⟩
  · constructor
    · intro h s hs
      have h1 := h s hs
      rw [key s hs (x 0) (hxs s hs).2] at h1
      unfold checkValue at h1
      rw [eq_div_iff (by linarith)]
      linarith
    · intro h s hs
      rw [key s hs (x 0) (hxs s hs).2, h s hs]
      unfold checkValue
      field_simp
  · intro h y hy s hs
    rw [key s hs y ((hxs s hs).2.trans hy.1), h s hs]
    unfold checkValue
    field_simp
    ring
