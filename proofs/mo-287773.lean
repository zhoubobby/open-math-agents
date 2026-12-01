import OMAStatements.S_mo_287773
import Mathlib

open OMA.S_mo_287773 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_287773.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : (C (√2 : ℝ)) ^ 2 = (2 : ℝ[X]) := by
      rw [← C_pow, Real.sq_sqrt (by norm_num)]
      rfl
    simp only [Fin.prod_univ_four, rts, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, C_neg]
    have h2 : ((2 : ℤ[X])).map (Int.castRingHom ℝ) = 2 := by simp
    rw [h2]
    linear_combination (-(2 * X ^ 2 - (C (√2 : ℝ)) ^ 2 - 2)) * h
  · intro i
    fin_cases i <;> simp [rts, irrational_sqrt_two, irrational_sqrt_two.neg]
  · refine Finset.prod_eq_zero (i := 0) (Finset.mem_univ _) ?_
    refine Finset.prod_eq_zero (i := 1) (by decide) ?_
    simp [rts]
  · rintro ⟨c, hc, h⟩
    set m : ℕ := ⌈4 / c⌉₊ + 1 with hmdef
    have hm : 4 / c < m := by
      have := Nat.le_ceil (4 / c)
      rw [hmdef]
      push_cast
      linarith
    have hm1 : (1 : ℝ) ≤ m := by
      rw [hmdef]
      push_cast
      have := Nat.cast_nonneg (α := ℝ) ⌈4 / c⌉₊
      linarith
    have hcm : 4 < c * m := by
      rw [div_lt_iff₀ hc] at hm
      linarith
    have hn : 0 < m ^ 3 := by
      have : 0 < m := by omega
      positivity
    obtain ⟨j, k, hk0, hkn, hjk⟩ := Real.exists_int_int_abs_mul_sub_le (√2) hn
    lift k to ℕ using hk0.le
    have hk : 0 < k := by exact_mod_cast hk0
    have hh := h k hk
    have hs : ∑ i, |rts i * k - round (rts i * k)| ≤ 4 * |(k : ℝ) * √2 - j| := by
      simp only [Fin.sum_univ_four, rts, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      have a1 := round_le (√2 * k) j
      have a2 := round_le (-√2 * k) (-j)
      push_cast at a1 a2
      rw [show -√2 * (k : ℝ) - -(j : ℝ) = -((k : ℝ) * √2 - j) by ring, abs_neg] at a2
      rw [show √2 * (k : ℝ) - j = (k : ℝ) * √2 - j by ring] at a1
      push_cast at hjk
      linarith
    have hkr : ((m ^ 3 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) ≤ (k : ℝ) ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hk) (by exact_mod_cast hkn) (by norm_num)
    have hnm : ((m ^ 3 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) = 1 / m := by
      push_cast
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
      exact Real.rpow_neg_one _
    rw [hnm] at hkr
    push_cast at hjk
    have hfin : c * (1 / m) ≤ 4 / ((m : ℝ) ^ 3 + 1) := by
      have := mul_le_mul_of_nonneg_left hkr hc.le
      have h4 : 4 * |(k : ℝ) * √2 - j| ≤ 4 * (1 / ((m : ℝ) ^ 3 + 1)) := by linarith
      linarith [h4, hs, hh, this, show 4 * (1 / ((m : ℝ) ^ 3 + 1)) = 4 / ((m : ℝ) ^ 3 + 1) by ring]
    rw [mul_one_div, div_le_div_iff₀ (by linarith) (by positivity)] at hfin
    nlinarith [mul_le_mul_of_nonneg_left hm1 (by linarith : (0:ℝ) ≤ c * m), sq_nonneg (m : ℝ)]
