import OMAStatements.S_arxiv_2610_19585
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_19585.main := by
  intro a b c t
  have hslo : (1.14827527 : ℝ) < Real.sqrt (4 * a ^ 2 - 1) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num [a]
  have hshi : Real.sqrt (4 * a ^ 2 - 1) < 1.14827528 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num [a]
  have hrlo : (1.41421356 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hrhi : Real.sqrt 2 < 1.41421357 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hab : (0 : ℝ) < a - b := by norm_num [a, b]
  have htlo : (a - b) / 1.14827528 < t :=
    div_lt_div_of_pos_left hab (lt_trans (by norm_num) hslo) hshi
  have hthi : t < (a - b) / 1.14827527 :=
    div_lt_div_of_pos_left hab (by norm_num) hslo
  have hr0 : (0 : ℝ) < Real.sqrt 2 := lt_trans (by norm_num) hrlo
  have e1 : (1.4016 : ℝ) < c + (a - b) / 1.14827528 := by norm_num [a, b, c]
  have e2 : (0.9911021 : ℝ) * 1.41421357 < c + (a - b) / 1.14827528 := by norm_num [a, b, c]
  have e3 : c + (a - b) / 1.14827527 < (0.991103 : ℝ) * 1.41421356 := by norm_num [a, b, c]
  have h14 : (1.4016 : ℝ) < c + t := by linarith
  refine ⟨h14, ?_, ?_⟩
  · rw [lt_div_iff₀ hr0]; nlinarith
  · rw [div_lt_iff₀ hr0]; nlinarith
