import OMAStatements.S_mo_258694
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_258694.main := by
  rintro ⟨p, hp, h1, h2⟩
  have hx : (126 : ℝ) ^ (0.525 : ℝ) < 13 := by
    by_contra hge
    push_neg at hge
    have hpow : ((126 : ℝ) ^ (0.525 : ℝ)) ^ (40 : ℕ) = (126 : ℝ) ^ (21 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have : (13 : ℝ) ^ (40 : ℕ) ≤ ((126 : ℝ) ^ (0.525 : ℝ)) ^ (40 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) hge 40
    rw [hpow] at this
    norm_num at this
  have hlo : (113 : ℝ) < p := by linarith
  have hlo' : 114 ≤ p := by
    have : (113 : ℝ) < (p : ℝ) := hlo
    exact_mod_cast this
  have hhi : p ≤ 126 := by exact_mod_cast h2
  interval_cases p <;> norm_num at hp
