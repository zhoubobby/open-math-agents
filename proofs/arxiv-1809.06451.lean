import OMAStatements.S_arxiv_1809_06451
import Mathlib

open OMA.S_arxiv_1809_06451 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1809_06451.main := by
  intro q hq
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hform : ∀ k : ℝ, (q : ℝ) ≤ k →
      target q k = (1 - 1 / (q : ℝ)) * k ^ 2 / (k ^ 2 - 2 * k + (q - 1)) := by
    intro k hk
    have hk0 : 0 < k := by linarith
    have hden : 0 < k ^ 2 - 2 * k + (q - 1) := by nlinarith
    unfold target
    rw [show k - (k - q + 1) / k - 1 = (k ^ 2 - 2 * k + (q - 1)) / k by field_simp; ring,
      div_div_eq_mul_div]
    congr 1
    ring
  constructor
  · intro a ha b hb hab
    simp only [Set.mem_Ici] at ha hb
    rw [hform a ha, hform b hb]
    have hqa : (0 : ℝ) < 1 - 1 / q := by
      rw [sub_pos, div_lt_one (by linarith)]; linarith
    have hda : 0 < a ^ 2 - 2 * a + (q - 1) := by nlinarith
    have hdb : 0 < b ^ 2 - 2 * b + (q - 1) := by nlinarith
    rw [mul_div_assoc, mul_div_assoc]
    apply mul_lt_mul_of_pos_left _ hqa
    rw [div_lt_div_iff₀ hdb hda]
    have h1 : 0 < b - a := by linarith
    have h2 : (q - 1) * (a + b) < 2 * a * b := by nlinarith
    nlinarith
  · rw [hform q le_rfl]
    have hq1 : (q : ℝ) ^ 2 - q - 1 ≠ 0 := by nlinarith
    have hq0 : (q : ℝ) ≠ 0 := by linarith
    rw [show (q : ℝ) ^ 2 - 2 * q + (q - 1) = q ^ 2 - q - 1 by ring, div_eq_iff hq1,
      add_mul, one_div_mul_cancel hq1]
    field_simp
    ring
