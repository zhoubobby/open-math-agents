import OMAStatements.S_mo_321550
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_321550.main := by
  rintro f hf ⟨C, hC⟩ z w
  apply hf.apply_eq_apply_of_bounded
  rw [isBounded_iff_forall_norm_le]
  exact ⟨C, by rintro _ ⟨x, rfl⟩; exact hC x⟩
