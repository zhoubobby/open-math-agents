import OMAStatements.S_mo_371030
import Mathlib

open OMA.S_mo_371030 in
theorem OMA.solution : type_of% @OMA.S_mo_371030.main := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x; simp [S]
  · intro x y h
    simp only [S] at h
    exact (ENat.add_left_injective_of_ne_top ENat.one_ne_top) h
  · intro x
    induction x using ENat.recTopCoe with
    | top => right; exact ⟨⊤, by simp [S]⟩
    | coe n =>
      rcases n with _ | n
      · left; rfl
      · right; exact ⟨n, by simp [S]⟩
  · intro x; simp
  · intro x y; simp [S, add_assoc]
  · intro x; simp
  · intro x y; simp [S, mul_add]
  · intro a; exact ⟨⊤, by simp [S]⟩
