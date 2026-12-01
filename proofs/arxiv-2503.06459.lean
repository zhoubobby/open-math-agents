import OMAStatements.S_arxiv_2503_06459
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_06459.main := by
  intro z hz
  have hexp : Real.exp (-z) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  have hpos : 0 < 1 - Real.exp (-z) := by linarith
  have hlog : Real.log (1 - Real.exp (-z)) < 0 :=
    Real.log_neg hpos (by linarith [Real.exp_pos (-z)])
  rw [abs_of_neg hlog]
  have h1 : Real.exp (-z) ≤ 1 / (1 + z) := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le (by linarith)
    linarith [Real.add_one_le_exp z]
  have hb : z / (1 + z) ≤ 1 - Real.exp (-z) := by
    have : z / (1 + z) = 1 - 1 / (1 + z) := by field_simp; ring
    rw [this]; linarith
  have hzp : 0 < z / (1 + z) := by positivity
  have hl1 : Real.log (z / (1 + z)) ≤ Real.log (1 - Real.exp (-z)) := Real.log_le_log hzp hb
  have hl2 : -Real.log (z / (1 + z)) = Real.log ((1 + z) / z) := by
    rw [← Real.log_inv, inv_div]
  have hmain : -Real.log (1 - Real.exp (-z)) ≤ Real.log ((1 + z) / z) := by linarith
  rcases le_or_gt z 1 with hz1 | hz1
  · apply le_trans hmain (le_trans _ (le_max_right _ _))
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff_of_pos_right hz]; linarith
  · apply le_trans hmain (le_trans _ (le_max_left _ _))
    have := Real.log_le_sub_one_of_pos (show 0 < (1 + z) / z by positivity)
    have h2 : (1 + z) / z - 1 = 1 / z := by field_simp; ring
    have h3 : 1 / z ≤ 1 := by rw [div_le_one hz]; linarith
    linarith
