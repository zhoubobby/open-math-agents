import OMAStatements.S_arxiv_2611_02025
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_02025.main := by
  intro ε hε a
  have ha : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hs : 0 < Real.sqrt 2 := by positivity
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set r := a / Real.sqrt 2 with hr
  have hrpos : 0 < r := div_pos ha hs
  have hr2 : r ^ 2 = a ^ 2 / 2 := by rw [hr, div_pow, hs2]
  have hsa : Real.sqrt 2 * a = 2 * r := by
    rw [hr]; field_simp; exact hs2
  have hra : a / 2 ≤ r := by nlinarith
  have hrle : r ≤ a := by nlinarith
  have hFr : OMA.S_arxiv_2611_02025.F a r r = Real.sqrt 2 * a := by
    unfold OMA.S_arxiv_2611_02025.F
    rw [show a ^ 2 - r ^ 2 - r ^ 2 = 0 by rw [hr2]; ring, max_self, zero_div, hsa]
    ring
  have hΦr : OMA.S_arxiv_2611_02025.Φ₁ a r = Real.sqrt 2 * a := by
    unfold OMA.S_arxiv_2611_02025.Φ₁
    rw [show a ^ 2 - r ^ 2 = r ^ 2 by rw [hr2]; ring, Real.sqrt_sq hrpos.le, hsa]
    ring
  refine ⟨⟨⟨r, Set.mem_Ici.mpr hrpos.le, hFr⟩, ?_⟩, hFr, ⟨⟨r, ⟨hrpos.le, hrle⟩, hΦr⟩, ?_⟩, hΦr⟩
  · rintro y ⟨z, hz, rfl⟩
    have hz0 : 0 ≤ z := hz
    unfold OMA.S_arxiv_2611_02025.F
    show Real.sqrt 2 * a ≤ r + z + max (a ^ 2 - r ^ 2 - z ^ 2) 0 / max z (a / 2)
    rw [hsa, show a ^ 2 - r ^ 2 - z ^ 2 = r ^ 2 - z ^ 2 by rw [hr2]; ring]
    rcases le_or_gt r z with h1 | h1
    · have : 0 ≤ max (r ^ 2 - z ^ 2) 0 / max z (a / 2) :=
        div_nonneg (le_max_right _ _) (le_trans (by linarith) (le_max_right _ _))
      linarith
    · rw [max_eq_left (by nlinarith)]
      rcases le_or_gt (a / 2) z with h2 | h2
      · rw [max_eq_left h2]
        have hzpos : 0 < z := by linarith
        have : r ≤ z + (r ^ 2 - z ^ 2) / z := by
          rw [show z + (r ^ 2 - z ^ 2) / z = r ^ 2 / z by field_simp; ring]
          rw [le_div_iff₀ hzpos]; nlinarith
        linarith
      · rw [max_eq_right h2.le]
        have : r ≤ z + (r ^ 2 - z ^ 2) / (a / 2) := by
          rw [show z + (r ^ 2 - z ^ 2) / (a / 2) = z + 2 * (r ^ 2 - z ^ 2) / a by field_simp; try ring]
          have h3 : r ≤ a := hrle
          have h4 : 2 * (r ^ 2 - z ^ 2) / a = a - 2 * z ^ 2 / a := by
            rw [hr2]; field_simp; try ring
          rw [h4]
          have h5 : 2 * z ^ 2 / a ≤ z := by
            rw [div_le_iff₀ ha]; nlinarith
          linarith
        linarith
  · rintro y ⟨z, ⟨hz0, hza⟩, rfl⟩
    unfold OMA.S_arxiv_2611_02025.Φ₁
    show z + Real.sqrt (a ^ 2 - z ^ 2) ≤ Real.sqrt 2 * a
    rw [hsa]
    set w := Real.sqrt (a ^ 2 - z ^ 2) with hw
    have hw0 : 0 ≤ w := Real.sqrt_nonneg _
    have hw2 : w ^ 2 = a ^ 2 - z ^ 2 := Real.sq_sqrt (by nlinarith)
    nlinarith [sq_nonneg (z - w), sq_nonneg (z + w - 2 * r)]
