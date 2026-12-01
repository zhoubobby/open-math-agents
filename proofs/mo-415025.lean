import OMAStatements.S_mo_415025
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_415025.main := by
  intro p hp
  have hp1 : 1 < p := hp.out.one_lt
  have hpk : ∀ k : ℕ, p ^ k ∣ (p * k).factorial := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : p * (k + 1) = (p * k + p - 1) + 1 := by
        have : 1 ≤ p := hp1.le
        rw [Nat.mul_succ]; omega
      rw [e, Nat.factorial_succ, pow_succ, mul_comm (p ^ k) p]
      apply mul_dvd_mul
      · rw [← e]; exact dvd_mul_right p (k + 1)
      · exact ih.trans (Nat.factorial_dvd_factorial (by omega))
  have hfact : Tendsto (fun N : ℕ => ((N.factorial : ℕ) : ℚ_[p])) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlt : (1 / (p : ℝ)) < 1 := by
      rw [div_lt_one (by positivity)]; exact_mod_cast hp1
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hlt
    refine ⟨p * k, fun N hN => ?_⟩
    rw [dist_zero_right]
    have hdvd : ((p : ℤ) ^ k) ∣ ((N.factorial : ℕ) : ℤ) := by
      exact_mod_cast (hpk k).trans (Nat.factorial_dvd_factorial hN)
    have := (Padic.norm_int_le_pow_iff_dvd ((N.factorial : ℕ) : ℤ) k).mpr hdvd
    rw [Int.cast_natCast] at this
    refine lt_of_le_of_lt this ?_
    rw [zpow_neg, zpow_natCast, ← inv_pow, ← one_div]
    exact hk
  have hs1 : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((n * n.factorial : ℕ) : ℚ_[p])
      = ((N.factorial : ℕ) : ℚ_[p]) - 1 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Nat.factorial_succ]
      push_cast; ring
  have hs2 : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((n.factorial * (n ^ 2 + 1) : ℕ) : ℚ_[p])
      = ((N.factorial : ℕ) : ℚ_[p]) * ((N : ℚ_[p]) - 1) + 1 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Nat.factorial_succ]
      push_cast; ring
  refine ⟨?_, ?_⟩
  · simp only [hs1]
    simpa using hfact.sub_const 1
  · simp only [hs2]
    have h0 : Tendsto (fun N : ℕ => ((N.factorial : ℕ) : ℚ_[p]) * ((N : ℚ_[p]) - 1)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_)
        (tendsto_zero_iff_norm_tendsto_zero.mp hfact)
      rw [norm_mul]
      have : ‖((N : ℚ_[p]) - 1)‖ ≤ 1 := by
        have := Padic.norm_int_le_one (p := p) ((N : ℤ) - 1)
        push_cast at this; exact this
      calc ‖((N.factorial : ℕ) : ℚ_[p])‖ * ‖((N : ℚ_[p]) - 1)‖
          ≤ ‖((N.factorial : ℕ) : ℚ_[p])‖ * 1 :=
            mul_le_mul_of_nonneg_left this (norm_nonneg _)
        _ = _ := mul_one _
    simpa using h0.add_const 1
