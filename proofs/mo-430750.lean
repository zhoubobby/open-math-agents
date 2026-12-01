import OMAStatements.S_mo_430750
import Mathlib

open OMA.S_mo_430750 in
theorem OMA.solution : type_of% @OMA.S_mo_430750.main := by
  refine ⟨?_, ?_⟩
  · intro W X Y _ _ f g h hh ⟨C, hC⟩
    obtain ⟨_, A, B, hA, hB, hlow⟩ := hh
    refine ⟨A * C + B, fun w => ?_⟩
    have h1 := hlow (f w) (g w)
    have h2 := hC w
    simp only [Function.comp_apply] at h2
    nlinarith
  · refine ⟨id, fun _ => 0, fun _ => 0, ⟨1, 0, le_rfl, le_rfl, fun x y => by simp⟩,
      ⟨1, 0, le_rfl, le_rfl, fun x y => by simp [dist_nonneg]⟩,
      ⟨1, 0, le_rfl, le_rfl, fun x y => by simp [dist_nonneg]⟩, ⟨0, fun x => by simp⟩, ?_⟩
    rintro ⟨C, hC⟩
    have := hC (|C| + 1)
    simp only [id, Real.dist_eq, sub_zero] at this
    rw [abs_of_nonneg (by positivity)] at this
    have := le_abs_self C
    linarith
