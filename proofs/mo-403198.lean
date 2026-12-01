import OMAStatements.S_mo_403198
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_403198.main := by
  refine ⟨1, one_pos, ?_, by norm_num⟩
  have h : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2 : (1 : ℝ) < Real.log 3 := (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 3)).mpr h
  simpa using h2
