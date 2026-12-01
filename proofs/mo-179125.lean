import OMAStatements.S_mo_179125
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_179125.main := by
  intro a c b
  have hchar : ∀ x y : ℝ, (!![a, x, 0; x, c, y; 0, y, b] : Matrix (Fin 3) (Fin 3) ℝ).charpoly =
      X ^ 3 - C (a + c + b) * X ^ 2 + C (a * c + c * b + a * b - x ^ 2 - y ^ 2) * X -
        C (a * c * b - a * y ^ 2 - b * x ^ 2) := by
    intro x y
    rw [Matrix.charpoly, Matrix.det_fin_three]
    simp [Matrix.diagonal]
    try simp only [map_add, map_sub, map_mul, map_pow]
    ring
  have pneg : ∀ t : ℝ, (t - 1) * (t - 2) * (t + 3) ≤ 0 → t ≤ -3 ∨ (1 ≤ t ∧ t ≤ 2) := by
    intro t ht
    by_contra hc
    push Not at hc
    obtain ⟨h1, h2⟩ := hc
    rcases lt_or_ge t 1 with h3 | h3
    · have : 0 < (t - 1) * (t - 2) * (t + 3) :=
        mul_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by linarith)
      linarith
    · have h4 := h2 h3
      have : 0 < (t - 1) * (t - 2) * (t + 3) :=
        mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
      linarith
  have ppos : ∀ t : ℝ, 0 ≤ (t - 1) * (t - 2) * (t + 3) → (-3 ≤ t ∧ t ≤ 1) ∨ 2 ≤ t := by
    intro t ht
    by_contra hc
    push Not at hc
    obtain ⟨h1, h2⟩ := hc
    rcases lt_or_ge t (-3) with h3 | h3
    · have : (t - 1) * (t - 2) * (t + 3) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by linarith)
      linarith
    · have h4 := h1 h3
      have : (t - 1) * (t - 2) * (t + 3) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by linarith)
      linarith
  constructor
  · rintro ⟨x, y, hx, hy, h⟩
    rw [hchar] at h
    have e0 := congrArg (Polynomial.eval 0) h
    have e1 := congrArg (Polynomial.eval 1) h
    have e2 := congrArg (Polynomial.eval (-1)) h
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_neg, eval_one,
      eval_ofNat] at e0 e1 e2
    norm_num at e0 e1 e2
    have hT : a + c + b = 0 := by linarith
    have hc : c = -a - b := by linarith
    have hs : a * c + c * b + a * b - x ^ 2 - y ^ 2 = -7 := by linarith
    have hd : a * c * b - a * y ^ 2 - b * x ^ 2 = -6 := by linarith
    subst hc
    have hX : x ^ 2 * (b - a) = (a - 1) * (a - 2) * (a + 3) := by linear_combination a * hs - hd
    have hY : y ^ 2 * (a - b) = (b - 1) * (b - 2) * (b + 3) := by linear_combination b * hs - hd
    refine ⟨by ring, ?_⟩
    have hx2 := sq_nonneg x
    have hy2 := sq_nonneg y
    rcases lt_trichotomy a b with hab | hab | hab
    · have pa : 0 ≤ (a - 1) * (a - 2) * (a + 3) := by rw [← hX]; exact mul_nonneg hx2 (by linarith)
      have pb : (b - 1) * (b - 2) * (b + 3) ≤ 0 := by
        rw [← hY]; exact mul_nonpos_of_nonneg_of_nonpos hy2 (by linarith)
      left
      rcases ppos a pa with h1 | h1 <;> rcases pneg b pb with h2 | h2
      · exfalso; linarith [h1.1]
      · exact ⟨h1.1, h1.2, h2.1, h2.2⟩
      · exfalso; linarith
      · exfalso; linarith [h2.2]
    · subst hab
      have hp : (a - 1) * (a - 2) * (a + 3) = 0 := by rw [← hX]; ring
      have hsum : x ^ 2 + y ^ 2 = 7 - 3 * a ^ 2 := by linarith
      have ha1 : a = 1 := by
        rcases mul_eq_zero.mp hp with h | h
        · rcases mul_eq_zero.mp h with h' | h'
          · linarith
          · exfalso; nlinarith
        · exfalso; nlinarith
      left; subst ha1; norm_num
    · have pa : (a - 1) * (a - 2) * (a + 3) ≤ 0 := by
        rw [← hX]; exact mul_nonpos_of_nonneg_of_nonpos hx2 (by linarith)
      have pb : 0 ≤ (b - 1) * (b - 2) * (b + 3) := by rw [← hY]; exact mul_nonneg hy2 (by linarith)
      right
      rcases pneg a pa with h1 | h1 <;> rcases ppos b pb with h2 | h2
      · exfalso; linarith [h2.1]
      · exfalso; linarith
      · exact ⟨h1.1, h1.2, h2.1, h2.2⟩
      · exfalso; linarith [h1.2]
  · rintro ⟨hT, hreg⟩
    have hc : c = -a - b := by linarith
    subst hc
    have L1 : ∀ t : ℝ, -3 ≤ t → t ≤ 1 → 0 ≤ (t - 1) * (t - 2) * (t + 3) := by
      intro t h1 h2
      have e : (t - 1) * (t - 2) * (t + 3) = (1 - t) * (2 - t) * (t + 3) := by ring
      rw [e]; exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have L2 : ∀ t : ℝ, 1 ≤ t → t ≤ 2 → (t - 1) * (t - 2) * (t + 3) ≤ 0 := by
      intro t h1 h2
      have e : (t - 1) * (t - 2) * (t + 3) = -((t - 1) * (2 - t) * (t + 3)) := by ring
      rw [e, neg_nonpos]; exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have key : ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ a * (-a - b) + (-a - b) * b + a * b - x ^ 2 - y ^ 2 = -7 ∧
        a * (-a - b) * b - a * y ^ 2 - b * x ^ 2 = -6 := by
      by_cases hab : a = b
      · subst hab
        have ha : a = 1 := by
          rcases hreg with h | h
          · linarith [h.2.1, h.2.2.1]
          · linarith [h.1, h.2.2.2]
        subst ha
        exact ⟨2, 0, by norm_num, le_refl _, by norm_num, by norm_num⟩
      · have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
        have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
        have hXY : 0 ≤ (a - 1) * (a - 2) * (a + 3) / (b - a) ∧
            0 ≤ (b - 1) * (b - 2) * (b + 3) / (a - b) := by
          rcases hreg with h | h
          · have hlt : a < b := lt_of_le_of_ne (by linarith [h.2.1, h.2.2.1]) hab
            exact ⟨div_nonneg (L1 a h.1 h.2.1) (by linarith),
              div_nonneg_of_nonpos (L2 b h.2.2.1 h.2.2.2) (by linarith)⟩
          · have hlt : b < a := lt_of_le_of_ne (by linarith [h.1, h.2.2.2]) (Ne.symm hab)
            exact ⟨div_nonneg_of_nonpos (L2 a h.1 h.2.1) (by linarith),
              div_nonneg (L1 b h.2.2.1 h.2.2.2) (by linarith)⟩
        refine ⟨Real.sqrt ((a - 1) * (a - 2) * (a + 3) / (b - a)),
          Real.sqrt ((b - 1) * (b - 2) * (b + 3) / (a - b)), Real.sqrt_nonneg _, Real.sqrt_nonneg _,
          ?_, ?_⟩
        · rw [Real.sq_sqrt hXY.1, Real.sq_sqrt hXY.2]
          field_simp
          ring
        · rw [Real.sq_sqrt hXY.1, Real.sq_sqrt hXY.2]
          field_simp
          ring
    obtain ⟨x, y, hx, hy, hs, hd⟩ := key
    refine ⟨x, y, hx, hy, ?_⟩
    rw [hchar, hs, hd, show a + (-a - b) + b = 0 by ring]
    simp only [map_zero, map_neg, zero_mul, sub_zero]
    rw [show C (7 : ℝ) = 7 from map_ofNat C 7, show C (6 : ℝ) = 6 from map_ofNat C 6]
    ring
