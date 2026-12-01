import OMAStatements.S_mo_284976
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_284976.main := by
  intro x
  set s := Real.sin x ^ 2 with hs
  set m := ⌊(x + Real.pi / 2) / Real.pi⌋ with hm
  have hs0 : 0 ≤ s := sq_nonneg _
  have hs1 : s ≤ 1 := by rw [hs]; exact Real.sin_sq_le_one x
  have hcos2 : Real.cos x ^ 2 = 1 - s := by rw [hs]; linarith [Real.sin_sq_add_cos_sq x]
  -- sign identity
  have hsign : (-1 : ℝ) ^ m * |Real.cos x| = Real.cos x := by
    have hpi := Real.pi_pos
    have h1 : (m : ℝ) ≤ (x + Real.pi / 2) / Real.pi := Int.floor_le _
    have h2 : (x + Real.pi / 2) / Real.pi < m + 1 := Int.lt_floor_add_one _
    rw [le_div_iff₀ hpi] at h1
    rw [div_lt_iff₀ hpi] at h2
    have hsq : ((-1 : ℝ) ^ m) * ((-1 : ℝ) ^ m) = 1 := by rw [← mul_zpow]; norm_num
    have hcm : Real.cos (x - m * Real.pi) = (-1 : ℝ) ^ m * Real.cos x := Real.cos_sub_int_mul_pi x m
    have hnn : 0 ≤ Real.cos (x - m * Real.pi) := by
      apply Real.cos_nonneg_of_mem_Icc
      constructor <;> nlinarith
    have habs : |Real.cos x| = Real.cos (x - m * Real.pi) := by
      rw [← abs_of_nonneg hnn, hcm, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    rw [habs, hcm, ← mul_assoc, hsq, one_mul]
  -- product of square roots
  have hprod : ∀ n, ∏ k ∈ Finset.range n, (Real.sqrt (1 + s ^ (2 ^ k : ℕ)))⁻¹ =
      (Real.sqrt (∏ k ∈ Finset.range n, (1 + s ^ (2 ^ k : ℕ))))⁻¹ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, ih, Finset.prod_range_succ, Real.sqrt_mul, mul_inv]
      exact Finset.prod_nonneg (fun k _ => by positivity)
  have htel : ∀ n, (1 - s) * ∏ k ∈ Finset.range n, (1 + s ^ (2 ^ k : ℕ)) = 1 - s ^ (2 ^ n : ℕ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, ← mul_assoc, ih, pow_succ, pow_mul]
      ring
  simp_rw [hprod]
  rcases hs1.lt_or_eq with hlt | heq
  · -- cos x ≠ 0
    have hpos : 0 < 1 - s := by linarith
    have hlim : Tendsto (fun n : ℕ => s ^ (2 ^ n : ℕ)) atTop (𝓝 0) := by
      have h := tendsto_pow_atTop_nhds_zero_of_lt_one hs0 hlt
      exact h.comp (tendsto_atTop_mono (fun n => (Nat.lt_two_pow_self).le) tendsto_id)
    have hP : ∀ n, ∏ k ∈ Finset.range n, (1 + s ^ (2 ^ k : ℕ)) = (1 - s ^ (2 ^ n : ℕ)) / (1 - s) := by
      intro n; rw [eq_div_iff hpos.ne', mul_comm, htel]
    simp_rw [hP]
    have hcont : Tendsto (fun n : ℕ => (Real.sqrt ((1 - s ^ (2 ^ n : ℕ)) / (1 - s)))⁻¹) atTop
        (𝓝 ((Real.sqrt ((1 - 0) / (1 - s)))⁻¹)) := by
      apply Tendsto.inv₀
      · exact (((tendsto_const_nhds.sub hlim).div_const _).sqrt)
      · rw [sub_zero]; positivity
    have hval : (Real.sqrt ((1 - 0) / (1 - s)))⁻¹ = |Real.cos x| := by
      rw [sub_zero, Real.sqrt_div' _ hpos.le, Real.sqrt_one, one_div, inv_inv, ← hcos2,
        Real.sqrt_sq_eq_abs]
    rw [hval] at hcont
    rw [← hsign]
    exact tendsto_const_nhds.mul hcont
  · -- cos x = 0
    have hc : Real.cos x = 0 := by
      have : Real.cos x ^ 2 = 0 := by rw [hcos2, heq]; ring
      exact pow_eq_zero_iff (by norm_num) |>.mp this
    rw [hc]
    have hP : ∀ n, ∏ k ∈ Finset.range n, (1 + s ^ (2 ^ k : ℕ)) = 2 ^ n := by
      intro n; rw [heq]; simp; norm_num
    simp_rw [hP]
    have h1 : Tendsto (fun n : ℕ => (Real.sqrt ((2 : ℝ) ^ n))⁻¹) atTop (𝓝 0) := by
      have : (fun n : ℕ => (Real.sqrt ((2 : ℝ) ^ n))⁻¹) = fun n => ((Real.sqrt 2)⁻¹) ^ n := by
        funext n
        rw [inv_pow]
        congr 1
        rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg 2) n), ← pow_mul, mul_comm, pow_mul,
          Real.sq_sqrt (by norm_num)]
      rw [this]
      apply tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      rw [inv_lt_one₀ (by positivity)]
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hb : ∀ n : ℕ, |(-1 : ℝ) ^ m * (Real.sqrt ((2 : ℝ) ^ n))⁻¹| ≤ (Real.sqrt ((2 : ℝ) ^ n))⁻¹ := by
      intro n
      rw [abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul, abs_of_nonneg (by positivity)]
    exact squeeze_zero_norm hb h1
