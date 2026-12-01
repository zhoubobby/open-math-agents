import OMAStatements.S_arxiv_2401_10507
import Mathlib

open OMA.S_arxiv_2401_10507 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2401_10507.main := by
  intro n
  have hns : ∀ (c : ℝ) (v : EuclideanSpace ℝ (Fin n)), ‖c • v‖ ^ 2 = c ^ 2 * ‖v‖ ^ 2 := by
    intro c v; rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  refine ⟨?_, ?_, ?_⟩
  · intro x
    set a := ‖x‖ ^ 2 with ha
    have ha0 : 0 ≤ a := by positivity
    have hD : 0 < 4 + a := by linarith
    have hP1 : (P n x).1 = (4 - a) / (4 + a) := rfl
    have hP2 : (P n x).2 = (4 / (4 + a)) • x := rfl
    refine ⟨?_, ⟨4 / (4 + a), by positivity, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [hP1, hP2, hns, ← ha]
      field_simp
      ring
    · rw [div_le_one hD]; linarith
    · apply Prod.ext
      · show (4 - a) / (4 + a) = 4 / (4 + a) * 1 + (1 - 4 / (4 + a)) * (-1)
        field_simp; ring
      · show (4 / (4 + a)) • x = (4 / (4 + a)) • x + (1 - 4 / (4 + a)) • (0 : EuclideanSpace ℝ (Fin n))
        rw [smul_zero, add_zero]
    · intro h
      have := congrArg Prod.fst h
      rw [hP1] at this
      have h2 : (4 - a) = -(4 + a) := by field_simp at this; linarith
      linarith
    · intro s hs hne
      rw [smul_zero, add_zero, hns, ← ha] at hs
      have hs' : s * (4 * s - 4 + s * a) = 0 := by linear_combination hs
      rcases mul_eq_zero.mp hs' with h0 | h1
      · exfalso; apply hne; rw [h0]; simp
      · have hsval : s = 4 / (4 + a) := by
          field_simp; linarith
        apply Prod.ext
        · show s * 1 + (1 - s) * (-1) = (4 - a) / (4 + a)
          rw [hsval]; field_simp; ring
        · show s • x + (1 - s) • (0 : EuclideanSpace ℝ (Fin n)) = (4 / (4 + a)) • x
          rw [smul_zero, add_zero, hsval]
    · show (2 / (1 + (4 - a) / (4 + a))) • ((4 / (4 + a)) • x) = x
      rw [smul_smul]
      have : 2 / (1 + (4 - a) / (4 + a)) * (4 / (4 + a)) = 1 := by
        field_simp; ring
      rw [this, one_smul]
  · rintro ⟨y1, y2⟩ hy hne
    simp only at hy
    have hy1 : y1 ≠ -1 := by
      intro h
      apply hne
      have : ‖y2‖ ^ 2 = 0 := by rw [h] at hy; linarith
      have : y2 = 0 := by simpa using this
      rw [h, this]
    have hy1' : 0 < 1 + y1 := by
      have : y1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖y2‖]
      have : -1 ≤ y1 := by nlinarith
      rcases this.lt_or_eq with h | h
      · linarith
      · exact absurd h.symm hy1
    have hσ : sigma n (y1, y2) = (2 / (1 + y1)) • y2 := rfl
    refine ⟨⟨2 / (1 + y1), ?_⟩, ?_⟩
    · apply Prod.ext
      · show (1 : ℝ) = 2 / (1 + y1) * y1 + (1 - 2 / (1 + y1)) * (-1)
        field_simp; ring
      · show sigma n (y1, y2) = (2 / (1 + y1)) • y2 + (1 - 2 / (1 + y1)) • (0 : EuclideanSpace ℝ (Fin n))
        rw [smul_zero, add_zero, hσ]
    · rw [hσ]
      have hz : ‖(2 / (1 + y1)) • y2‖ ^ 2 = 4 * (1 - y1) / (1 + y1) := by
        rw [hns]
        have : ‖y2‖ ^ 2 = 1 - y1 ^ 2 := by linarith
        rw [this]; field_simp; ring
      apply Prod.ext
      · show (4 - ‖(2 / (1 + y1)) • y2‖ ^ 2) / (4 + ‖(2 / (1 + y1)) • y2‖ ^ 2) = y1
        rw [hz]; field_simp; ring
      · show (4 / (4 + ‖(2 / (1 + y1)) • y2‖ ^ 2)) • ((2 / (1 + y1)) • y2) = y2
        rw [hz, smul_smul]
        have : 4 / (4 + 4 * (1 - y1) / (1 + y1)) * (2 / (1 + y1)) = 1 := by
          field_simp; ring
        rw [this, one_smul]
  · intro x t ht1 ht2
    have ha0 : 0 ≤ ‖x‖ ^ 2 := by positivity
    show (4 - ‖x‖ ^ 2) / (4 + ‖x‖ ^ 2) ≤ t ↔ 4 * (1 - t) / (1 + t) ≤ ‖x‖ ^ 2
    rw [div_le_iff₀ (by linarith), div_le_iff₀ (by linarith)]
    constructor <;> intro h <;> nlinarith
