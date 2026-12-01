import OMAStatements.S_arxiv_2012_15653
import Mathlib

open Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2012_15653.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    rw [sum_bernoulli, if_neg (by omega)]
  · intro n hn
    have ht : ∀ k ∈ range (n + 1), (n.choose k : ℚ) * bernoulli k / ((n : ℚ) + 1 - k) =
        ((n + 1).choose k : ℚ) * bernoulli k / ((n : ℚ) + 1) := by
      intro k hk
      rw [mem_range] at hk
      have hc := Nat.choose_mul_succ_eq n k
      have hc' : (n.choose k : ℚ) * ((n : ℚ) + 1) = ((n + 1).choose k : ℚ) * ((n : ℚ) + 1 - k) := by
        have := congrArg (fun t : ℕ => (t : ℚ)) hc
        push_cast [Nat.cast_sub (show k ≤ n + 1 by omega)] at this
        linarith
      have h1 : ((n : ℚ) + 1 - k) ≠ 0 := by
        have : (k : ℚ) ≤ n := by exact_mod_cast (show k ≤ n by omega)
        linarith
      have h2 : ((n : ℚ) + 1) ≠ 0 := by positivity
      rw [div_eq_div_iff h1 h2]
      linear_combination (bernoulli k : ℚ) * hc'
    rw [sum_congr rfl ht, ← sum_div]
    have := sum_bernoulli (n + 1)
    rw [if_neg (by omega)] at this
    rw [show (∑ i ∈ range (n + 1), ((n + 1).choose i : ℚ) * bernoulli i) = 0 from this, zero_div]
  · intro n hn
    have hr := sum_range_reflect (fun j => bernoulli j / ((j.factorial : ℚ) * (n - j + 2).factorial)) (n + 1)
    have hl : ∑ k ∈ range (n + 1), bernoulli (n - k) / (((n - k).factorial : ℚ) * (k + 2).factorial) =
        ∑ k ∈ range (n + 1), bernoulli (n + 1 - 1 - k) /
          (((n + 1 - 1 - k).factorial : ℚ) * (n - (n + 1 - 1 - k) + 2).factorial) := by
      apply sum_congr rfl
      intro k hk
      rw [mem_range] at hk
      rw [show n + 1 - 1 - k = n - k by omega, show n - (n - k) + 2 = k + 2 by omega]
    rw [hl, hr]
    have ht : ∀ j ∈ range (n + 1), bernoulli j / ((j.factorial : ℚ) * (n - j + 2).factorial) =
        ((n + 2).choose j : ℚ) * bernoulli j / ((n + 2).factorial : ℚ) := by
      intro j hj
      rw [mem_range] at hj
      have hc := Nat.choose_mul_factorial_mul_factorial (show j ≤ n + 2 by omega)
      rw [show n + 2 - j = n - j + 2 by omega] at hc
      have hc' : ((n + 2).choose j : ℚ) * (j.factorial : ℚ) * ((n - j + 2).factorial : ℚ) =
          ((n + 2).factorial : ℚ) := by exact_mod_cast hc
      rw [div_eq_div_iff (by positivity) (by positivity)]
      linear_combination (bernoulli j : ℚ) * hc'.symm
    rw [sum_congr rfl ht, ← sum_div]
    have hs := sum_bernoulli (n + 2)
    rw [if_neg (by omega), sum_range_succ] at hs
    have hc : ((n + 2).choose (n + 1) : ℚ) = n + 2 := by
      rw [show n + 2 = (n + 1) + 1 by ring, Nat.choose_succ_self_right]; push_cast; ring
    rw [hc] at hs
    have hsum : ∑ x ∈ range (n + 1), ((n + 2).choose x : ℚ) * bernoulli x =
        -((n + 2) * bernoulli (n + 1)) := by linear_combination hs
    rw [hsum, show n + 2 = (n + 1) + 1 by ring, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · intro n hodd hne
    exact bernoulli_eq_zero_of_odd hodd (by obtain ⟨k, rfl⟩ := hodd; omega)
  · intro n hn
    rw [riemannZeta_two_mul_nat (by omega)]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
    have hs : ((-1 : ℂ) ^ (m + 1 + 1)) * ((-1) ^ (m + 1 + 1)) = 1 := by
      rw [← mul_pow]; norm_num
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hf : ((2 * (m + 1)).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2pi : ((2 : ℂ) * (Real.pi : ℂ)) ^ (2 * (m + 1)) ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero two_ne_zero hpi)
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero h2pi hf)]
    linear_combination (-(2 * 2 ^ (2 * m + 1) * (Real.pi : ℂ) ^ (2 * (m + 1)) *
      ((2 * (m + 1)).factorial : ℂ) * (bernoulli (2 * (m + 1)) : ℂ))) * hs
