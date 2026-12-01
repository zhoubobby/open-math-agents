import OMAStatements.S_mo_510869
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_510869.main := by
  refine ⟨2, -2, -1, by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩, by norm_num, ?_, ?_⟩
  · rintro ⟨r, hr⟩
    nlinarith [mul_self_nonneg r]
  · rintro ⟨r, hr⟩
    nlinarith [mul_self_nonneg r]
