import OMAStatements.S_mo_368023
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_368023.main := by
  refine ⟨fun a b c => if a = 1 ∧ b = 1 ∧ c = 1 then -1 else 1, ?_, ?_, ?_⟩
  · have hz : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := rfl
    intro a b c x
    rcases hz a with rfl | rfl <;> rcases hz b with rfl | rfl <;> rcases hz c with rfl | rfl <;>
      rcases hz x with rfl | rfl <;> simp [h11]
  · have hz : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    intro a b c
    rcases hz a with rfl | rfl <;> rcases hz b with rfl | rfl <;> rcases hz c with rfl | rfl <;>
      simp
  · rintro ⟨e, he⟩
    have h1 := he 1 0 1
    have h2 := he 1 1 1
    simp only [add_zero, zero_add] at h1 h2
    have h11 : (1 : ZMod 2) + 1 = 0 := rfl
    rw [h11] at h2
    simp at h1 h2
    have h1' := congrArg Units.val h1
    have h2' := congrArg Units.val h2
    push_cast at h1' h2'
    have u1 := (e 0 1).ne_zero
    have u2 := (e 1 0).ne_zero
    have u3 := (e 1 1).ne_zero
    field_simp at h1' h2'
    have : (e 0 1 : ℂ) = e 1 0 := by linear_combination -h1'
    rw [this] at h2'
    exact u2 (by linear_combination (-1/2 : ℂ) * h2')
