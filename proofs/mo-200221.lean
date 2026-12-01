import OMAStatements.S_mo_200221
import Mathlib

open Metric in
theorem OMA.solution : type_of% @OMA.S_mo_200221.main := by
  intro R _ _ _ U B
  have hsub : closure U ⊆ B := closure_ball_subset_closedBall
  have hmul : ∀ a : R, ‖a‖ ≤ 1 → ∀ y ∈ closure U, a * y ∈ closure U := by
    intro a ha y hy
    refine map_mem_closure (continuous_mul_left a) hy fun z hz => ?_
    simp only [U, mem_ball_zero_iff] at hz ⊢
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ha) hz
  have part1 : closure U = B ↔ (1 : R) ∈ closure U := by
    constructor
    · intro h
      rw [h]
      simp [B]
    · intro h1
      refine Set.Subset.antisymm hsub fun x hx => ?_
      have := hmul x (mem_closedBall_zero_iff.mp hx) 1 h1
      simpa using this
  refine ⟨part1, fun hu => ⟨?_, ?_⟩⟩
  · intro h hc
    have h1 : (1 : R) ∈ U := by
      rw [← hc.closure_eq, h]
      simp [B]
    simp [U] at h1
  · intro hnc
    rw [part1]
    have hns : ¬ closure U ⊆ U := fun h => hnc (isClosed_of_closure_subset h)
    obtain ⟨x, hx, hxU⟩ := Set.not_subset.mp hns
    have hx1 : ‖x‖ = 1 := by
      have a1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp (hsub hx)
      have a2 : ¬ ‖x‖ < 1 := fun h => hxU (mem_ball_zero_iff.mpr h)
      linarith [not_lt.mp a2]
    obtain ⟨y, hy⟩ := (hu x hx1).exists_left_inv
    have hy1 : ‖y‖ = 1 := by
      have := congrArg norm hy
      rw [norm_mul, hx1, mul_one, norm_one] at this
      exact this
    have := hmul y hy1.le x hx
    rwa [hy] at this
