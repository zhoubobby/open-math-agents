import OMAStatements.S_mo_310754
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_310754.main := by
  intro α X hα0 hα1 hX0 hX1 hrec ⟨k, hk⟩
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · rw [hX0] at hk; norm_num at hk
    · exact h
  have hsq : ∀ j, X (k + j + 1) ^ 2 = α * X (k + j) ^ 2 := by
    intro j
    induction j with
    | zero =>
      have h := hrec (k - 1)
      rw [show k - 1 + 2 = k + 0 + 1 by omega, show k - 1 + 1 = k by omega, hk] at h
      rw [h, add_zero, hk]
      rw [show (2 : ℝ) - 2 = 0 by norm_num, show ((0 : ℝ)) ^ 2 = 0 by norm_num, mul_zero,
        zero_div, add_zero, Real.sq_sqrt (by positivity)]
    | succ j ih =>
      have h := hrec (k + j)
      rw [show k + j + 2 = k + (j + 1) + 1 by omega, show k + j + 1 = k + (j + 1) by omega] at h
      rw [show k + j + 1 = k + (j + 1) by omega] at ih
      rw [h, ih, sub_self, zero_mul, zero_div, add_zero]
      rw [Real.sq_sqrt (by positivity)]
  have hpow : ∀ j, X (k + j) ^ 2 = α ^ j * 4 := by
    intro j
    induction j with
    | zero => rw [add_zero, hk]; norm_num
    | succ j ih => rw [← add_assoc, hsq, ih]; ring
  have habs : ∀ j, |X (j + k)| = 2 * Real.sqrt α ^ j := by
    intro j
    have hsp : Real.sqrt (α ^ j) = Real.sqrt α ^ j := by
      rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg α) j), ← pow_mul, mul_comm, pow_mul,
        Real.sq_sqrt hα0.le]
    rw [← Real.sqrt_sq_eq_abs, add_comm, hpow, Real.sqrt_mul (pow_nonneg hα0.le j), hsp]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    ring
  rw [← tendsto_add_atTop_iff_nat k]
  have hlim : Tendsto (fun j : ℕ => 2 * Real.sqrt α ^ j) atTop (𝓝 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg α)
      (by rw [Real.sqrt_lt' one_pos]; simpa using hα1)
    simpa using this.const_mul 2
  exact squeeze_zero_norm (fun j => le_of_eq (habs j)) hlim
