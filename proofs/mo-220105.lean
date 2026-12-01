import OMAStatements.S_mo_220105
import Mathlib

open OMA.S_mo_220105 in
theorem OMA.solution : type_of% @OMA.S_mo_220105.main := by
  have hgen : ∀ n : ℕ, 2 ≤ n →
      meanPrimeFactor n = ⌊(n : ℝ) ^ ((1 : ℝ) / (ArithmeticFunction.cardFactors n : ℝ))⌋₊ := by
    intro n hn
    unfold meanPrimeFactor
    rw [Nat.prod_primeFactorsList (by omega), ArithmeticFunction.cardFactors_apply]
  have hpk : ∀ p k : ℕ, p.Prime → 1 ≤ k → meanPrimeFactor (p ^ k) = p := by
    intro p k hp hk
    have h2 : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
    rw [hgen _ h2, ArithmeticFunction.cardFactors_apply_prime_pow hp]
    push_cast
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel (by exact_mod_cast
      (show k ≠ 0 by omega)), Real.rpow_one]
    exact Nat.floor_natCast p
  refine ⟨?_, fun p hp => ?_, hpk, hgen⟩
  · rw [hgen 6500 (by norm_num)]
    have hc : ArithmeticFunction.cardFactors 6500 = 6 := by
      rw [show (6500 : ℕ) = 2 ^ 2 * 5 ^ 3 * 13 by norm_num]
      rw [ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num),
        ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num),
        ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num),
        ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num),
        ArithmeticFunction.cardFactors_apply_prime (by norm_num)]
    rw [hc, Nat.floor_eq_iff (by positivity)]
    push_cast
    constructor
    · rw [show (4 : ℝ) = (4 ^ (6 : ℝ)) ^ ((1 : ℝ) / 6) by
        rw [← Real.rpow_mul (by norm_num)]; norm_num]
      exact Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num)
    · rw [show (4 : ℝ) + 1 = (5 ^ (6 : ℝ)) ^ ((1 : ℝ) / 6) by
        rw [← Real.rpow_mul (by norm_num)]; norm_num]
      exact Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  · have := hpk p 1 hp le_rfl
    simpa using this
