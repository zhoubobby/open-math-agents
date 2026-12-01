import OMAStatements.S_mo_441379
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_441379.main := by
  intro r C
  obtain ⟨a, ha, b, c, h⟩ := Combinatorics.exists_mono_homothetic_copy
    ({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ℕ × ℕ)) C
  have h00 := h (0, 0) (by simp)
  have h10 := h (1, 0) (by simp)
  have h01 := h (0, 1) (by simp)
  have h11 := h (1, 1) (by simp)
  refine ⟨b.1, b.2, a, ha, ?_, ?_, ?_⟩
  · have e1 : a • ((0 : ℕ), (0 : ℕ)) + b = (b.1, b.2) := by ext <;> simp
    have e2 : a • ((1 : ℕ), (0 : ℕ)) + b = (b.1 + a, b.2) := by ext <;> simp [add_comm]
    rw [e1] at h00; rw [e2] at h10; rw [h00, h10]
  · have e1 : a • ((0 : ℕ), (0 : ℕ)) + b = (b.1, b.2) := by ext <;> simp
    have e2 : a • ((0 : ℕ), (1 : ℕ)) + b = (b.1, b.2 + a) := by ext <;> simp [add_comm]
    rw [e1] at h00; rw [e2] at h01; rw [h00, h01]
  · have e1 : a • ((0 : ℕ), (0 : ℕ)) + b = (b.1, b.2) := by ext <;> simp
    have e2 : a • ((1 : ℕ), (1 : ℕ)) + b = (b.1 + a, b.2 + a) := by ext <;> simp [add_comm]
    rw [e1] at h00; rw [e2] at h11; rw [h00, h11]
