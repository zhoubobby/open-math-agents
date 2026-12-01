import OMAStatements.S_mo_312145
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_312145.main := by
  intro A _ _
  refine ⟨PowerSeries.mk fun _ => 1, ⟨1 - Polynomial.X, ?_⟩, ?_⟩
  · rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]
    exact PowerSeries.mk_one_mul_one_sub_eq_one A
  · intro h
    have := h 1 le_rfl
    simp at this
    exact not_isNilpotent_one this
