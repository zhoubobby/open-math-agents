import OMAStatements.S_mo_65664
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_65664.main := by
  intro n
  constructor
  · intro hn
    obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares n.toNat
    refine ⟨a, b, c, d, ?_⟩
    have h2 : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn
    rw [← h2, ← h]
    push_cast
    ring
  · rintro ⟨a, b, c, d, rfl⟩
    positivity
