import OMAStatements.S_arxiv_2209_06667
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_06667.main := by
  intro V κ K s q hV hκ hK hs hq hVk heq
  by_contra hcon
  push_neg at hcon
  have hk1 : (0 : ℝ) < 1 + 2 * κ := by linarith
  have h4 : 4 ≤ V * (1 + 2 * κ) := (div_le_iff₀ hk1).mp hVk
  have ht : s / (K + s) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hB : s / (K + s) / V ≤ (1 + 2 * κ) / 4 := by
    rw [div_le_iff₀ hV]
    nlinarith [h4, ht]
  have hD : 1 / 3 < q / (1 + q) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have hE : κ / 2 ≤ 2 * κ * q ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg hκ (by linarith : (0 : ℝ) ≤ q - 1 / 2))
      (by linarith : (0 : ℝ) ≤ q + 1 / 2)]
  linarith
