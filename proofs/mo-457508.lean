import OMAStatements.S_mo_457508
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_457508.main := by
  intro s hs
  set ε := (s - 1) / 2 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  have hsum : Summable (fun n : ℕ => (1 + 1 / ε) * ((n : ℝ) ^ (s - ε))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by rw [hε]; linarith)).mul_left _
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hsum
  · have h0 : (0 : ℚ) ≤ harmonic n := by
      unfold harmonic; exact Finset.sum_nonneg (fun i _ => by positivity)
    have h0' : (0 : ℝ) ≤ (harmonic n : ℝ) := by exact_mod_cast h0
    exact div_nonneg h0' (Real.rpow_nonneg (Nat.cast_nonneg n) s)
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [harmonic_zero, Rat.cast_zero, zero_div]
      positivity
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hnpos : (0 : ℝ) < n := by linarith
    have hH : (harmonic n : ℝ) ≤ 1 + Real.log n := harmonic_le_one_add_log n
    have hlog : Real.log n ≤ (n : ℝ) ^ ε / ε := Real.log_le_rpow_div hnpos.le hεpos
    have hpe : (1 : ℝ) ≤ (n : ℝ) ^ ε := Real.one_le_rpow hn1 hεpos.le
    have hH2 : (harmonic n : ℝ) ≤ (1 + 1 / ε) * (n : ℝ) ^ ε := by
      have : (n : ℝ) ^ ε / ε = 1 / ε * (n : ℝ) ^ ε := by ring
      nlinarith
    have hns : (0 : ℝ) < (n : ℝ) ^ s := Real.rpow_pos_of_pos hnpos s
    rw [div_le_iff₀ hns]
    calc (harmonic n : ℝ) ≤ (1 + 1 / ε) * (n : ℝ) ^ ε := hH2
      _ = (1 + 1 / ε) * ((n : ℝ) ^ (s - ε))⁻¹ * (n : ℝ) ^ s := by
        rw [Real.rpow_sub hnpos, inv_div]
        field_simp
