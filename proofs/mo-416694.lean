import OMAStatements.S_mo_416694
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_416694.main := by
  rintro ⟨H, hc, h0, h1, hinj⟩
  let d : ℝ → ℝ := fun t => H t 1 - H t 0
  have hd : ContinuousOn d (Set.Icc 0 1) := (hc 1).sub (hc 0)
  have hd0 : d 0 = 1 := by simp [d, h0]
  have hd1 : d 1 = -1 := by simp [d, h1]
  have hivt := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num) hd
  obtain ⟨t, ht, hzero⟩ := hivt (show (0 : ℝ) ∈ Set.Icc (d 1) (d 0) by rw [hd0, hd1]; norm_num)
  have := hinj t ht (show H t 0 = H t 1 by simp only [d] at hzero; linarith)
  exact absurd this (by decide)
