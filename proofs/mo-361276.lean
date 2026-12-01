import OMAStatements.S_mo_361276
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_361276.main := by
  intro n hn
  -- root of the polynomial in [1, 2]
  have hcont : ContinuousOn (fun b : ℝ => b ^ (n + 1) - b ^ n - 1) (Set.Icc 1 2) := by
    fun_prop
  have hmem : (0 : ℝ) ∈ Set.Icc ((fun b : ℝ => b ^ (n + 1) - b ^ n - 1) 1)
      ((fun b : ℝ => b ^ (n + 1) - b ^ n - 1) 2) := by
    constructor
    · simp
    · simp only [pow_succ]
      have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      nlinarith
  obtain ⟨b, ⟨hb1, _⟩, hbroot⟩ := intermediate_value_Icc (by norm_num) hcont hmem
  simp only at hbroot
  have hb : 0 < b := by linarith
  have hbm1 : b - 1 = (1 / b) ^ n := by
    have hbn : 0 < b ^ n := pow_pos hb n
    rw [div_pow, one_pow, eq_div_iff hbn.ne']
    rw [pow_succ] at hbroot
    linarith
  let t : ℕ → ℝ := fun k => Nat.rec 0 (fun _ s => (s - 1) / b) k
  have ht0 : t 0 = 0 := rfl
  have htsucc : ∀ k, t (k + 1) = (t k - 1) / b := fun k => rfl
  have htle : ∀ k, t k ≤ 0 := by
    intro k
    induction k with
    | zero => simp [ht0]
    | succ k ih =>
      rw [htsucc]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le
  have hpos : 0 < 1 - t n := by linarith [htle n]
  set a : ℝ := b ^ (-1 / (1 - t n)) with ha
  have hapos : 0 < a := Real.rpow_pos_of_pos hb _
  refine ⟨a, b, hapos, hb, by linarith, ?_, ?_, ?_⟩
  · intro x hx
    rw [mul_div_cancel_left₀ _ hapos.ne', ← Real.rpow_mul hx.le, mul_one_div_cancel hb.ne',
      Real.rpow_one]
  · intro y hy
    rw [← Real.rpow_mul (div_pos hy hapos).le, one_div_mul_cancel hb.ne', Real.rpow_one,
      mul_div_cancel₀ _ hapos.ne']
  · intro x hx
    have hiter : ∀ k, ∀ x : ℝ, 0 < x →
        (fun y : ℝ => (y / a) ^ (1 / b))^[k] x = a ^ (t k) * x ^ ((1 / b) ^ k) := by
      intro k
      induction k with
      | zero => intro x hx; simp [ht0]
      | succ k ih =>
        intro x hx
        rw [Function.iterate_succ_apply', ih x hx, htsucc]
        have h1 : 0 < a ^ t k := Real.rpow_pos_of_pos hapos _
        have h2 : 0 < x ^ ((1 / b) ^ k) := Real.rpow_pos_of_pos hx _
        rw [mul_div_right_comm, ← Real.rpow_sub_one hapos.ne',
          Real.mul_rpow (Real.rpow_pos_of_pos hapos _).le h2.le,
          ← Real.rpow_mul hapos.le, ← Real.rpow_mul hx.le, pow_succ]
        congr 2 <;> ring
    rw [hiter n x hx]
    have hd := (Real.hasDerivAt_rpow_const (p := b) (Or.inl hx.ne')).const_mul a
    suffices hval : a ^ t n * x ^ ((1 / b) ^ n) = a * (b * x ^ (b - 1)) by
      rw [hval]; exact hd
    rw [← hbm1, ← mul_assoc]
    congr 1
    have hat : a ^ (1 - t n) = b ^ (-1 : ℝ) := by
      rw [ha, ← Real.rpow_mul hb.le]
      congr 1
      field_simp
    have : a ^ t n = a / a ^ (1 - t n) := by
      rw [Real.rpow_sub hapos, Real.rpow_one]
      field_simp
    rw [this, hat, Real.rpow_neg_one]
    field_simp
