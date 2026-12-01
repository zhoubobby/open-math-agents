import OMAStatements.S_mo_265387
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_265387.main := by
  intro V _ _ f h
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp (h Set.univ)
  ext v
  by_contra hv
  simp only [LinearMap.zero_apply] at hv
  have hmem : f (((|C| + 1) / f v) • v) ∈ f '' Set.univ := ⟨_, Set.mem_univ _, rfl⟩
  have := hC hmem
  rw [Metric.mem_closedBall, dist_zero_right, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv,
    Real.norm_eq_abs] at this
  have h1 : |(|C| + 1)| = |C| + 1 := abs_of_pos (by positivity)
  rw [h1] at this
  linarith [le_abs_self C]
