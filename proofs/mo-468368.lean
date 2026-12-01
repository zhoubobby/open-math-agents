import OMAStatements.S_mo_468368
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_468368.main := by
  intro H _ _ _ A
  set ρ := spectralRadius ℂ A with hρ
  have h1 : ‖(1 : H →L[ℂ] H)‖₊ ≤ 1 := by
    have := ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := H)
    exact_mod_cast this
  have F1 : ∀ n : ℕ, 0 < n → ρ ≤ (‖A ^ n‖₊ : ENNReal) ^ (1 / (n : ℝ)) := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
    have := spectrum.spectralRadius_le_pow_nnnorm_pow_one_div ℂ A m
    have hle : ((‖(1 : H →L[ℂ] H)‖₊ : ENNReal)) ^ (1 / ((m : ℝ) + 1)) ≤ 1 :=
      ENNReal.rpow_le_one (by exact_mod_cast h1) (by positivity)
    calc ρ ≤ _ := this
      _ ≤ (‖A ^ (m + 1)‖₊ : ENNReal) ^ (1 / ((m : ℝ) + 1)) * 1 := by gcongr
      _ = (‖A ^ (0 + m + 1)‖₊ : ENNReal) ^ (1 / ((0 + m + 1 : ℕ) : ℝ)) := by
        rw [mul_one]; push_cast; ring_nf
  have hρtop : ρ ≠ ⊤ := by
    have := F1 1 one_pos
    exact ne_top_of_le_ne_top (by simp) this
  have hroot : ∀ (x : NNReal) (n : ℕ), 0 < n → ((x ^ (1 / (n : ℝ))) ^ n) = x := by
    intro x n hn
    rw [← NNReal.rpow_natCast, ← NNReal.rpow_mul, one_div_mul_cancel (by exact_mod_cast hn.ne'),
      NNReal.rpow_one]
  have F2 : ∀ n : ℕ, 0 < n → ρ ≤ ((‖A ^ n‖₊ ^ (1 / (n : ℝ)) : NNReal) : ENNReal) := by
    intro n hn
    rw [ENNReal.coe_rpow_of_nonneg _ (by positivity)]
    exact F1 n hn
  constructor
  · intro hgap
    have hlt : ρ < (‖A‖₊ : ENNReal) := by
      have h2 : ρ.toReal < ‖A‖ := by linarith
      have h3 : (0 : ℝ) < ‖A‖ := lt_of_le_of_lt ENNReal.toReal_nonneg h2
      have e : (‖A‖₊ : ENNReal) = ENNReal.ofReal ‖A‖ := by
        rw [← coe_nnnorm, ENNReal.ofReal_coe_nnreal]
      rw [← ENNReal.ofReal_toReal hρtop, e]
      exact (ENNReal.ofReal_lt_ofReal_iff h3).mpr h2
    have hG := spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius A
    obtain ⟨n, hn, hn1⟩ := ((hG.eventually (gt_mem_nhds hlt)).and (eventually_ge_atTop 1)).exists
    have hnpos : 0 < n := hn1
    rw [← ENNReal.coe_rpow_of_nonneg _ (by positivity), ENNReal.coe_lt_coe] at hn
    have hpow : ‖A ^ n‖₊ < ‖A‖₊ ^ n := by
      rw [← hroot ‖A ^ n‖₊ n hnpos]
      exact pow_lt_pow_left₀ hn (zero_le') hnpos.ne'
    refine ⟨n, hnpos, ?_⟩
    have := NNReal.coe_lt_coe.mpr hpow
    push_cast at this
    exact this
  · rintro ⟨n, hn, hlt⟩
    by_contra hle
    push Not at hle
    have h4 := F2 n hn
    have h5 : ρ.toReal ≤ ((‖A ^ n‖₊ ^ (1 / (n : ℝ)) : NNReal) : ℝ) :=
      ENNReal.toReal_le_coe_of_le_coe h4
    have h6 : ‖A‖₊ ≤ ‖A ^ n‖₊ ^ (1 / (n : ℝ)) := by
      rw [← NNReal.coe_le_coe, coe_nnnorm]; linarith
    have h7 : ‖A‖₊ ^ n ≤ ‖A ^ n‖₊ := by
      rw [← hroot ‖A ^ n‖₊ n hn]
      exact pow_le_pow_left₀ (zero_le') h6 n
    have := NNReal.coe_le_coe.mpr h7
    push_cast at this
    linarith
