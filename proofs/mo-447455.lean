import OMAStatements.S_mo_447455
import Mathlib

open OMA.S_mo_447455 in
theorem OMA.solution : type_of% @OMA.S_mo_447455.main := by
  intro n
  have ha : ∀ m : ℚ, 0 ≤ m → alpha m = m ^ 2 - m + 1 := by
    intro m hm
    unfold alpha
    rw [div_eq_iff (by linarith)]
    ring
  have h0 : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  rw [ha _ (by linarith), ha _ (by linarith), ha _ h0]
  refine ⟨by ring, by unfold beta; ring, by unfold gamma; ring⟩
