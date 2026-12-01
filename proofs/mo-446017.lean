import OMAStatements.S_mo_446017
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_446017.main := by
  intro K t hK ht
  let p : ℕ → ℝ × ℝ := fun n => Nat.rec ((1:ℝ), t)
    (fun n q => (q.2, (K * q.1 + 2 * q.2) / (((n:ℝ)+2)*((n:ℝ)+3)))) n
  let b : ℕ → ℝ := fun n => (p n).1
  have hb0 : b 0 = 1 := rfl
  have hb1 : b 1 = t := rfl
  have hb2 : ∀ n : ℕ, b (n+2) = (K * b n + 2 * b (n+1)) / (((n:ℝ)+2)*((n:ℝ)+3)) :=
    fun n => rfl
  clear_value b
  have hpos : ∀ n, 0 < b n ∧ 0 < b (n+1) := by
    intro n
    induction n with
    | zero => exact ⟨by rw [hb0]; norm_num, by rw [hb1]; exact ht⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      show 0 < b (n+2)
      rw [hb2]
      have := mul_nonneg hK ih.1.le
      apply div_pos (by linarith [ih.2]) (by positivity)
  set M : ℝ := K + 2 * t + 2 with hM
  have hM2 : 2 ≤ M := by rw [hM]; linarith
  have hbd : ∀ n : ℕ, b n ≤ M ^ n / ((n+1).factorial : ℝ) ∧
      b (n+1) ≤ M ^ (n+1) / ((n+2).factorial : ℝ) := by
    intro n
    induction n with
    | zero =>
      refine ⟨by rw [hb0]; norm_num, ?_⟩
      rw [hb1]; norm_num [Nat.factorial]; rw [hM]; linarith
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      show b (n+2) ≤ M ^ (n+2) / ((n+1+2).factorial : ℝ)
      rw [hb2]
      have hF : (0:ℝ) < ((n+1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
      have e1 : ((n+2).factorial : ℝ) = ((n:ℝ)+2) * ((n+1).factorial : ℝ) := by
        rw [show n + 2 = (n+1) + 1 from rfl, Nat.factorial_succ]; push_cast; ring
      have e2 : ((n+1+2).factorial : ℝ) = ((n:ℝ)+3) * (((n:ℝ)+2) * ((n+1).factorial : ℝ)) := by
        rw [show n + 1 + 2 = (n+2) + 1 from rfl, Nat.factorial_succ, Nat.cast_mul, e1]; push_cast; ring
      rw [e1] at ih
      rw [e2]
      have hX : 0 < M ^ n := by positivity
      have hn2 : (0:ℝ) < (n:ℝ) + 2 := by positivity
      have hn3 : (0:ℝ) < (n:ℝ) + 3 := by positivity
      have hK2 : K * b n ≤ K * (M ^ n / ((n+1).factorial : ℝ)) := mul_le_mul_of_nonneg_left ih.1 hK
      have h3 : K * b n + 2 * b (n+1) ≤ K * (M ^ n / ((n+1).factorial : ℝ)) +
          2 * (M ^ (n+1) / (((n:ℝ)+2) * ((n+1).factorial : ℝ))) := by linarith [ih.2]
      refine le_trans (div_le_div_of_nonneg_right h3 (by positivity)) ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have key : K * (((n:ℝ)+2)) + 2 * M ≤ M ^ 2 * ((n:ℝ)+2) := by
        have hMK : K ≤ M := by rw [hM]; linarith
        have hsq : M + K ≤ M ^ 2 := by nlinarith
        have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith [mul_le_mul_of_nonneg_right hsq hn2.le, mul_nonneg (by linarith : (0:ℝ) ≤ M) hn0]
      have : K * (M ^ n / ((n+1).factorial : ℝ)) +
          2 * (M ^ (n+1) / (((n:ℝ)+2) * ((n+1).factorial : ℝ))) =
          M ^ n * (K * ((n:ℝ)+2) + 2 * M) / (((n:ℝ)+2) * ((n+1).factorial : ℝ)) := by
        field_simp
        ring
      rw [this, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have : M ^ (n+2) = M ^ n * M ^ 2 := by ring
      rw [this]
      have := mul_le_mul_of_nonneg_left key hX.le
      have hFp : 0 < ((n:ℝ)+3) * (((n:ℝ)+2) * ((n+1).factorial : ℝ)) := by positivity
      field_simp
      nlinarith [this, mul_pos hX hF, mul_pos hn2 hn3]
  refine ⟨fun n => (-1) ^ n * b n, by simp [hb0], by simp [hb1], ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    have h := hb2 n
    have hn : (((n:ℝ)+2)*((n:ℝ)+3)) ≠ 0 := by positivity
    have h' : ((n:ℝ)+3) * ((n:ℝ)+2) * b (n+2) = K * b n + 2 * b (n+1) := by
      rw [h]; field_simp
    simp only [pow_succ]
    push_cast
    linear_combination ((-1:ℝ)^n) * h'
  · intro n
    have := (hpos n).1
    calc (0:ℝ) < b n := this
      _ = _ := by rw [← mul_assoc, ← mul_pow]; simp
  · intro n
    have : |(-1 : ℝ) ^ n * b n| = b n := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (hpos n).1]
    simp only [this]
    exact (hbd n).1
  · have habs : ∀ n, |(-1 : ℝ) ^ n * b n| = b n := fun n => by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (hpos n).1]
    simp only [habs]
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlim := FloorSemiring.tendsto_pow_div_factorial_atTop (M / (ε/2))
    have hev := (hlim.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    refine ⟨N + 1, fun n hn => ?_⟩
    have hn1 : n ≠ 0 := by omega
    have h1 := hN n (by omega)
    have hF : (0:ℝ) < ((n+1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hFn : (0:ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hε2 : 0 < ε / 2 := by positivity
    have h1' : (M / (ε/2)) ^ n < (n.factorial : ℝ) := (div_lt_one hFn).mp h1
    have hle : (n.factorial : ℝ) ≤ ((n+1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ n)
    have h3 : M ^ n / (ε/2) ^ n ≤ ((n+1).factorial : ℝ) := by
      rw [← div_pow]; linarith
    rw [div_le_iff₀ (by positivity)] at h3
    have h2 : M ^ n / ((n+1).factorial : ℝ) ≤ (ε/2) ^ n := by
      rw [div_le_iff₀ hF]; linarith
    have hbn : 0 ≤ b n := (hpos n).1.le
    have h4 : b n ^ ((n:ℝ)⁻¹) ≤ ((ε/2) ^ n) ^ ((n:ℝ)⁻¹) :=
      Real.rpow_le_rpow hbn (le_trans (hbd n).1 h2) (by positivity)
    rw [Real.pow_rpow_inv_natCast hε2.le hn1] at h4
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg hbn _)]
    linarith
  · show |(-1:ℝ) ^ 2 * b 2| / |(-1:ℝ) ^ 1 * b 1| = (K + 2 * t) / (6 * t)
    have e := hb2 0
    rw [hb0, hb1] at e
    have hp2 := (hpos 1).2
    have hp1 := (hpos 0).2
    rw [hb1] at hp1
    simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [abs_of_pos (by simpa using hp2), hb1, abs_of_pos hp1]
    have e' : b 2 = (K * 1 + 2 * t) / ((((0:ℕ):ℝ)+2)*(((0:ℕ):ℝ)+3)) := e
    rw [e']
    field_simp
    ring
