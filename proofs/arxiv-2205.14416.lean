import OMAStatements.S_arxiv_2205_14416
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_14416.main := by
  intro q z w hq hz hw hzw
  have key : ∀ a : ℂ, (1 / a).re = a.re / ‖a‖ ^ 2 := by
    intro a
    rw [one_div, Complex.inv_re, Complex.normSq_eq_norm_sq]
  rw [key, key]
  set A := ‖(q : ℂ) + z‖
  set B := ‖(q : ℂ) + w‖
  have hra : ((q : ℂ) + z).re = q + z.re := by simp
  have hrb : ((q : ℂ) + w).re = q + w.re := by simp
  rw [hra, hrb]
  have hAre : q + z.re ≤ A := by
    rw [← hra]; exact Complex.re_le_norm _
  have hBre : q + w.re ≤ B := by
    rw [← hrb]; exact Complex.re_le_norm _
  have hApos : 0 < A := by linarith
  have hBpos : 0 < B := by linarith
  have hBA : B ≤ 2 * A := by
    have : B ≤ A + ‖w - z‖ := by
      have := norm_add_le ((q : ℂ) + z) (w - z)
      simpa [add_sub_cancel] using this
    have : ‖w - z‖ ≤ q := by rw [norm_sub_rev]; exact hzw
    linarith
  have hxu : z.re ≤ w.re + q := by
    have := Complex.re_le_norm (z - w)
    simp at this
    linarith
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : q + z.re ≤ 2 * (q + w.re) := by linarith
  have h2 : B ^ 2 ≤ 4 * A ^ 2 := by nlinarith
  nlinarith [mul_le_mul h1 h2 (by positivity) (by linarith)]
