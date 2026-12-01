import OMAStatements.S_arxiv_1905_11390
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_11390.main := by
  intro q t γ hq ht hγ
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  set a : ℝ := (q : ℝ) ^ t with ha
  set B : ℝ := (q : ℝ) ^ (γ * t) with hB
  have hq1 : (1 : ℝ) ≤ q := by linarith
  have haq : (q : ℝ) ^ 2 ≤ a := pow_le_pow_right₀ hq1 ht
  have ha4 : 4 ≤ a := by nlinarith
  have hBa : a ^ 3 ≤ B := by
    rw [ha, hB, ← pow_mul]
    exact pow_le_pow_right₀ hq1 (by nlinarith)
  have hsplit : (q : ℝ) ^ (γ * t + t) = B * a := by rw [pow_add]
  rw [hsplit]
  have hD1 : 1 ≤ a - q - 1 := by nlinarith
  have hDa : a - q - 1 ≤ a := by linarith
  set D := a - q - 1 with hD
  have hBpos : 0 < B := by nlinarith [pow_pos (show (0:ℝ) < a by linarith) 3]
  have hB4 : 4 ≤ B := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) ha4 3]
  rw [show B + a - q - 1 = B + D by rw [hD]; ring]
  push_neg
  have key : 0 < B * (8 * a ^ 3 - 9 * a ^ 2 - 9 * a) + 16 * B * D - D ^ 2 := by
    have h1 : 8 * a ^ 3 - 9 * a ^ 2 - 9 * a ≥ a := by nlinarith
    have h2 : B * (8 * a ^ 3 - 9 * a ^ 2 - 9 * a) ≥ B * a := mul_le_mul_of_nonneg_left h1 hBpos.le
    have h3 : B * a ≥ D * D := by nlinarith
    nlinarith
  have hB2 : B * a ^ 3 ≤ B * B := mul_le_mul_of_nonneg_left hBa hBpos.le
  nlinarith
