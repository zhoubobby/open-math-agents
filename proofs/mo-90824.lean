import OMAStatements.S_mo_90824
import Mathlib

open OMA.S_mo_90824

theorem OMA.solution : type_of% @OMA.S_mo_90824.main := by
  unfold Phi4
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨![(0, 0), (1, 0), (1, 1), (0, 1)], ?_, ?_⟩
    · simp [IsConvexQuad, cross]
    · simp [maxTri, triArea, area4, cross]
  · rintro r ⟨p, ⟨h1, h2, h3, h4⟩, rfl⟩
    have harea : area4 p = (cross (p 0) (p 1) (p 2) + cross (p 2) (p 3) (p 0)) / 2 := by
      simp only [area4, cross]; ring
    have hc : cross (p 0) (p 2) (p 3) = cross (p 2) (p 3) (p 0) := by
      simp only [cross]; ring
    have m1 : cross (p 0) (p 1) (p 2) / 2 ≤ maxTri p := by
      have : triArea (p 0) (p 1) (p 2) = cross (p 0) (p 1) (p 2) / 2 := by
        simp only [triArea, abs_of_pos h1]
      rw [← this]
      exact le_trans (le_max_left _ _) (le_max_left _ _)
    have m2 : cross (p 2) (p 3) (p 0) / 2 ≤ maxTri p := by
      have : triArea (p 0) (p 2) (p 3) = cross (p 2) (p 3) (p 0) / 2 := by
        simp only [triArea, hc, abs_of_pos h3]
      rw [← this]
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    have hpos : 0 < area4 p := by rw [harea]; linarith
    rw [le_div_iff₀ hpos, harea]
    linarith
