import OMAStatements.S_mo_209974
import Mathlib

open OMA.S_mo_209974 in
theorem OMA.solution : type_of% @OMA.S_mo_209974.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    simp only [pow_zero, mul_one]
    have h : ‖(2 / 3 : ℂ)‖ < 1 := by
      rw [norm_div]; simp; norm_num
    have := hasSum_geometric_of_norm_lt_one h
    have h3 : (1 - 2 / 3 : ℂ)⁻¹ = 3 := by norm_num
    rw [h3] at this
    exact this
  · intro z hz
    exact hasSum_geometric_of_norm_lt_one hz
  · intro z hz
    apply AnalyticAt.inv (by fun_prop)
    exact sub_ne_zero.mpr (Ne.symm hz)
  · intro hs
    have hrow : ∀ k, row k (1 / 2 : ℂ) = 1 := by
      intro k
      unfold row
      have : ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * (1 / 2 : ℂ) ^ j = (1 / 2 + 1) ^ k := by
        rw [add_pow]
        apply Finset.sum_congr rfl
        intro j _
        rw [one_pow, mul_one, mul_comm]
      rw [this, ← mul_pow]
      norm_num
    have := hs.tendsto_atTop_zero
    simp only [hrow] at this
    have h1 := tendsto_nhds_unique this tendsto_const_nhds
    norm_num at h1
